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

import Papers.arxiv_2502_00138.Framework
public import Papers.arxiv_2502_00138.SlickSemantics
public import Papers.arxiv_2502_00138.Runtime
import Mathlib.Data.Set.Insert

/-!
# JustAct Illustrative Examples and the Brane Distributed Medical Data Case Study

This module formalizes the framework-level illustrative examples and the Brane medical
data-processing control-plane case study from `arXiv:2502.00138v5` in `runtimeOntology`, together
with an explicit multi-stage reachable execution trace under standard Lean axioms.

The development is organized into six parts:

1. **Framework illustrative examples**: formalizations of the authored message carrying
   `egPolicy1`, Bob's statically invalid data-reading action, its prohibition in every
   configuration, and its enumerated data-plane effect `(bob, bob reads data1)`.
2. **Brane control plane and initial agreement (`consortium 1`)**: domain-agent identifiers,
   workflow tasks and asset variables, Slick fact constructors, and all 12 distinct rules of
   `consortium 1` enforcing single-actorhood, `says`-reflection integrity, driver ownership of task
   inputs/outputs, execution-order dependencies, worker read/write effects, and transitive checker
   authorisation.
3. **Isolated authorisation and execution (Scenario 1)**: the workflow statements of SURF, Amy,
   St. Antonius, and Disruptor Dan, together with single-evaluation `wfsEval 30000` derivations
   proving permission and the four data-plane effects for `stAntoniusCountAct`, static invalidity
   for `danPoisonedCountAct` and `amyPrematureEndAct`, and permission/effect for `amyEndAct`.
4. **Distributed workflow execution (Scenario 2)**: Bob's four-step consented-patient workflow
   (`bob 1`), SURF's execution of Step 2 (`surf 2`), and St. Antonius's execution/authorisations
   (`st-antonius 4`), proving validity and enumerated effects for `bobStep4Act`.
5. **Dynamic agreement amendment (`consortium 2`), insensitivity opt-out, and pause/resume
   (Scenario 5)**: the amended agreement adding SURF's control over `((surf utils) entry-count)` and
   conditioning `involves` on `not Checker says (... is insensitive)`, proving that `stAntonius7Msg`
   exempts `num-patients` from St. Antonius's involvement for `bobReportAct` while without it
   `bobReportNoInsensitiveAct` is invalid and without SURF's authorisation
   `stAntoniusCountConsortium2Act` is invalid.
6. **End-to-end reachable `UpdateChain` trace**: an explicit trace from
   `initialSystem` through isolated execution, forgetting Dan's message, agreement amendment to
   `[consortium2Msg]`, Bob's downstream report, emergency break-the-glass pause (`agree []`), and
   restoration (`agree [consortium2Msg]`), jointly verifying `Accurate`, `Growing`, `Permitted`,
   `runtimeDecPermitted`, `Justifies`, `EnactedEffect`, universal `Prohibited` during pause, and
   `Ontology.prospection` upon restoration.

## Main declarations

* `Papers.arxiv_2502_00138.egAmyMessage` and `Papers.arxiv_2502_00138.egBobAction`:
  framework illustrative message and statically invalid action with its enumerated effect.
* `Papers.arxiv_2502_00138.consortium1Policy` and `Papers.arxiv_2502_00138.consortium1Msg`:
  Brane initial agreement encoding all 12 distinct Slick rules of `consortium 1`.
* `Papers.arxiv_2502_00138.stAntoniusCountAct`, `Papers.arxiv_2502_00138.danPoisonedCountAct`,
  `Papers.arxiv_2502_00138.amyPrematureEndAct`, and `Papers.arxiv_2502_00138.amyEndAct`:
  Scenario 1 actions with verified validity, invalidity, and data-plane effects.
* `Papers.arxiv_2502_00138.bobStep4Act`: Scenario 2 multi-domain workflow action with verified
  validity and read/write effects.
* `Papers.arxiv_2502_00138.consortium2Msg`, `Papers.arxiv_2502_00138.stAntonius7Msg`, and
  `Papers.arxiv_2502_00138.bobReportAct`: Scenario 5 amended agreement, insensitivity declaration,
  and valid downstream action without St. Antonius authorisation.
* `Papers.arxiv_2502_00138.brane_end_to_end_trace_nonvacuous`: end-to-end reachable execution
  theorem jointly verifying accuracy, growth, permissions, prohibitions, and effect persistence
  across all workflow stages.

## Source correspondence

* Illustrative message, action, static invalidity, and effect examples: Sections 3.4, 3.5, and
  3.7 (Examples 3.2, 3.3, and 3.10) of `arXiv:2502.00138v5`.
* Brane control plane and initial agreement (`consortium 1`): Section 6 (Brane control plane and
  initial agreement listing) of `arXiv:2502.00138v5`.
* Usage scenarios (isolated execution, distributed workflow, and dynamic agreement amendment with
  break-the-glass pause/resume): Section 6 (Usage Scenarios) of `arXiv:2502.00138v5`.
-/

public section

namespace Papers.arxiv_2502_00138

private theorem validAct_runtime_iff (eval : Policy → List Fact) (a : Action) :
    (runtimeOntology eval).ValidAct a ↔ errorFact ∉ eval (extract a.payload) := by
  refine (Ontology.validAct_iff (O := runtimeOntology eval) (a := a)).trans ?_
  rw [runtimeOntology_extract, runtimeOntology_payload]
  exact (mem_runtimeOntology_valid_iff eval (extract a.payload)).trans slickValid_iff_not_mem

private theorem effectOf_runtime_iff (eval : Policy → List Fact) (a : Action)
    (e : Agent × Fact) {l : List (Agent × Fact)}
    (hl : (runtimeEnumEffectsOf eval a).1 = l) :
    (runtimeOntology eval).EffectOf a e ↔ e ∈ l := by
  have h1 := (mem_runtimeEnumEffectsOf_iff eval a e).symm
  have h2 : e ∈ (runtimeEnumEffectsOf eval a).1 ↔ e ∈ l := by
    have hl' : ((runtimeEnumEffectsOf eval a).1 : List (Agent × Fact)) = l := hl
    change e ∈ ((runtimeEnumEffectsOf eval a).1 : List (Agent × Fact)) ↔ e ∈ l
    rw [hl']
    exact Iff.rfl
  exact h1.trans h2

private theorem based_runtime_iff (eval : Policy → List Fact) (c : Config) (a : Action) :
    (runtimeOntology eval).Based c a ↔ a.basis ∈ a.payload ∧ a.basis ∈ c.agreedList := by
  refine (Ontology.based_iff (O := runtimeOntology eval) (c := c) (a := a)).trans ?_
  rw [runtimeOntology_basis, runtimeOntology_payload]
  exact and_congr Iff.rfl
    ((mem_runtimeOntology_agreed_iff eval c a.basis).trans Config.agreed_iff)

private theorem agreed_runtime_eq_empty_of_agreedList_nil (eval : Policy → List Fact)
    {c : Config} (h : c.agreedList = []) : (runtimeOntology eval).agreed c = ∅ := by
  ext (m : Message)
  refine ⟨fun hm ↦ ?_, fun hm ↦ False.elim hm⟩
  have hm' : m ∈ c.agreedList :=
    Config.agreed_iff.mp ((mem_runtimeOntology_agreed_iff eval c m).mp hm)
  rw [h] at hm'
  exact List.not_mem_nil hm'

/-! ### Framework Illustrative Examples -/

/-- Illustrative message authored by Amy carrying `egPolicy1` (`error if bob reads data1.`). -/
@[expose] def egAmyMessage : Message := ⟨.leaf "amy", egPolicy1⟩

/-- The author of `egAmyMessage` is `amy`. -/
theorem egAmyMessage_author : egAmyMessage.author = .leaf "amy" := rfl

/-- Extracting the policy from `[egAmyMessage]` yields `egPolicy3`
(`error and amy says error if bob reads data1.`). -/
theorem extract_egAmyMessage_eq : extract [egAmyMessage] = egPolicy3 := rfl

/-- Illustrative message authored by Bob unconditionally stating `bob reads data1.`. -/
@[expose] def egBobReadMessage : Message := ⟨.leaf "bob", [groundSafeRule bobReadsData1 []]⟩

/-- Illustrative action in which Bob acts on basis `egAmyMessage` with extra message
`egBobReadMessage`. -/
@[expose] def egBobAction : Action := ⟨.leaf "bob", egAmyMessage, [egBobReadMessage]⟩

/-- The actor of `egBobAction` is `bob`. -/
theorem egBobAction_actor : egBobAction.actor = .leaf "bob" := rfl

/-- The basis of `egBobAction` is `egAmyMessage`. -/
theorem egBobAction_basis : egBobAction.basis = egAmyMessage := rfl

/-- The payload of `egBobAction` consists of `egAmyMessage`, Bob's synthetic actor message, and
`egBobReadMessage`. -/
theorem egBobAction_payload :
    egBobAction.payload = [egAmyMessage, actorMessage (.leaf "bob"), egBobReadMessage] := rfl

/-- Single evaluation of `wfsEval 10` on the policy extracted from `egBobAction.payload`. -/
theorem wfsEval_extract_egBobAction_eq :
    wfsEval 10 (extract egBobAction.payload) =
      [.node [.leaf "actor", .leaf "bob"],
       .node [.leaf "bob", .leaf "says", .node [.leaf "actor", .leaf "bob"]],
       bobReadsData1,
       bobSaysBobReadsData1,
       errorFact,
       amySaysError] := by decide

/-- The illustrative action `egBobAction` is statically invalid under `wfsEval 10`. -/
theorem not_validAct_egBobAction :
    ¬ (runtimeOntology (wfsEval 10)).ValidAct egBobAction := by
  rw [validAct_runtime_iff, wfsEval_extract_egBobAction_eq]
  decide

/-- Because `egBobAction` is statically invalid, it is prohibited in every configuration. -/
theorem prohibited_egBobAction (c : Config) :
    (runtimeOntology (wfsEval 10)).Prohibited c egBobAction :=
  (runtimeOntology (wfsEval 10)).prohibited_of_not_validAct c not_validAct_egBobAction

/-- The computable effect list of `egBobAction` under `wfsEval 10` is `[(.leaf "bob",
bobReadsData1)]`. -/
theorem runtimeEnumEffectsOf_egBobAction :
    (runtimeEnumEffectsOf (wfsEval 10) egBobAction).1 =
      ([(.leaf "bob", bobReadsData1)] : List (Agent × Fact)) := by
  rw [runtimeEnumEffectsOf_val, wfsEval_extract_egBobAction_eq]
  rfl

/-- Bob reading `data1` is a static effect of `egBobAction` under `wfsEval 10`. -/
theorem effectOf_egBobAction_bobReadsData1 :
    (runtimeOntology (wfsEval 10)).EffectOf egBobAction (.leaf "bob", bobReadsData1) :=
  (effectOf_runtime_iff (wfsEval 10) egBobAction (.leaf "bob", bobReadsData1)
    runtimeEnumEffectsOf_egBobAction).mpr (by decide)

/-- Exact characterization of the static effects of `egBobAction`. -/
theorem effectOf_egBobAction_iff (e : Agent × Fact) :
    (runtimeOntology (wfsEval 10)).EffectOf egBobAction e ↔
      e = (.leaf "bob", bobReadsData1) := by
  rw [effectOf_runtime_iff (wfsEval 10) egBobAction e runtimeEnumEffectsOf_egBobAction,
    List.mem_singleton]

/-- Literal printed basis from Example 3.3 (`error if bob reads data.`), contrasting with `data1`
in Examples 3.2 and 3.10. -/
@[expose] def egBobActionLiteralEx33 : Action :=
  ⟨.leaf "bob",
    ⟨.leaf "amy", [groundSafeRule errorFact
      [(.pos, .trueAtom (.node [litAtom "bob", litAtom "reads", litAtom "data"]))]]⟩,
    [egBobReadMessage]⟩

/-- Under Example 3.3's literal `data` typo, `egBobActionLiteralEx33` remains statically valid
because `bob reads data1` does not match `bob reads data`. -/
theorem validAct_egBobActionLiteralEx33 :
    (runtimeOntology (wfsEval 10)).ValidAct egBobActionLiteralEx33 := by
  rw [validAct_runtime_iff]; decide

/-! ### Brane Entities, Fact Builders, and Initial Agreement (`consortium 1`) -/

/-- Bounded well-founded Slick evaluator (`bound = 30000`, matching Section 4.5) used across the
Brane case study. -/
@[expose] def braneEval : Policy → List Fact := wfsEval 30000

/-- Pointwise evaluation equation relating `braneEval` to `wfsEval 30000`. -/
theorem braneEval_apply (p : Policy) : braneEval p = wfsEval 30000 p := rfl

/-- Agreement-authoring consensus agent `consortium`. -/
@[expose] def consortiumAgent : Agent := .leaf "consortium"
/-- Dutch research-institute domain agent `surf`. -/
@[expose] def surfAgent : Agent := .leaf "surf"
/-- Data-scientist agent `amy`. -/
@[expose] def amyAgent : Agent := .leaf "amy"
/-- Hospital domain agent `st-antonius`. -/
@[expose] def stAntoniusAgent : Agent := .leaf "st-antonius"
/-- Unauthorised challenger agent `dan`. -/
@[expose] def danAgent : Agent := .leaf "dan"
/-- Bookkeeper / downstream data-scientist agent `bob`. -/
@[expose] def bobAgent : Agent := .leaf "bob"

/-- Zero-input utility task driven by `surf`: `(surf utils)`. -/
@[expose] def surfUtilsTask : Fact := .node [.leaf "surf", .leaf "utils"]
/-- Hospital dataset-providing task driven by `st-antonius`: `(st-antonius patients-2024)`. -/
@[expose] def stAntoniusPatientsTask : Fact := .node [.leaf "st-antonius", .leaf "patients-2024"]
/-- Patient-counting task driven by `amy`: `(amy count-patients)`. -/
@[expose] def amyCountPatientsTask : Fact := .node [.leaf "amy", .leaf "count-patients"]
/-- Terminal read task driven by `amy`: `(amy end)`. -/
@[expose] def amyEndTask : Fact := .node [.leaf "amy", .leaf "end"]
/-- Downstream report task driven by `bob`: `(bob report)`. -/
@[expose] def bobReportTask : Fact := .node [.leaf "bob", .leaf "report"]
/-- Scenario 2 Step 1 task driven by `bob`: `(bob step1)`. -/
@[expose] def bobStep1Task : Fact := .node [.leaf "bob", .leaf "step1"]
/-- Scenario 2 Step 2 task driven by `bob`: `(bob step2)`. -/
@[expose] def bobStep2Task : Fact := .node [.leaf "bob", .leaf "step2"]
/-- Scenario 2 Step 3 task driven by `bob`: `(bob step3)`. -/
@[expose] def bobStep3Task : Fact := .node [.leaf "bob", .leaf "step3"]
/-- Scenario 2 Step 4 task driven by `bob`: `(bob step4)`. -/
@[expose] def bobStep4Task : Fact := .node [.leaf "bob", .leaf "step4"]

/-- Variable `((surf utils) entry-count)`. -/
@[expose] def entryCountVar : Fact := .node [surfUtilsTask, .leaf "entry-count"]
/-- Variable `((st-antonius patients-2024) patients)`. -/
@[expose] def patientsVar : Fact := .node [stAntoniusPatientsTask, .leaf "patients"]
/-- Variable `((amy count-patients) num-patients)`. -/
@[expose] def numPatientsVar : Fact := .node [amyCountPatientsTask, .leaf "num-patients"]
/-- Variable `((bob step1) filter-consented)`. -/
@[expose] def filterConsentedVar : Fact := .node [bobStep1Task, .leaf "filter-consented"]
/-- Variable `((bob step2) consented)`. -/
@[expose] def consentedVar : Fact := .node [bobStep2Task, .leaf "consented"]
/-- Variable `((bob step3) num-consented)`. -/
@[expose] def numConsentedVar : Fact := .node [bobStep3Task, .leaf "num-consented"]

/-- Ground Slick fact `sayer says f`. -/
@[expose] def braneSays (sayer f : Fact) : Fact := .node [sayer, .leaf "says", f]
/-- Ground Slick fact `task has output lbl`. -/
@[expose] def braneHasOutput (t : Fact) (lbl : String) : Fact :=
  .node [t, .leaf "has", .leaf "output", .leaf lbl]
/-- Ground Slick fact `task has input var`. -/
@[expose] def braneHasInput (t v : Fact) : Fact := .node [t, .leaf "has", .leaf "input", v]
/-- Ground Slick fact `task executed`. -/
@[expose] def braneExecuted (t : Fact) : Fact := .node [t, .leaf "executed"]
/-- Ground Slick fact `checker controls var`. -/
@[expose] def braneControls (c v : Fact) : Fact := .node [c, .leaf "controls", v]
/-- Ground Slick fact `var involves checker`. -/
@[expose] def braneInvolves (v c : Fact) : Fact := .node [v, .leaf "involves", c]
/-- Ground Slick fact `worker reads var`. -/
@[expose] def braneReads (w v : Fact) : Fact := .node [w, .leaf "reads", v]
/-- Ground Slick fact `worker writes var`. -/
@[expose] def braneWrites (w v : Fact) : Fact := .node [w, .leaf "writes", v]
/-- Ground Slick fact `authorise read of var for task by worker`. -/
@[expose] def braneAuthoriseRead (v t w : Fact) : Fact :=
  .node [.leaf "authorise", .leaf "read", .leaf "of", v, .leaf "for", t, .leaf "by", w]
/-- Ground Slick fact `var is insensitive`. -/
@[expose] def braneInsensitive (v : Fact) : Fact := .node [v, .leaf "is", .leaf "insensitive"]
/-- Ground Slick diagnostic fact for an unauthorised read by `w` of `v` involving `c`. -/
@[expose] def braneIllegalRead (w v c : Fact) : Fact :=
  .node [.leaf "error",
    .node [.leaf "illegal", .leaf "read", .leaf "by", w, .leaf "of", v,
      .leaf "without", c, .leaf "authorisation"]]

/-- Initial agreement rule 1: `error if error Reason.` -/
@[expose] def consortium1Rule1 : SafeRule :=
  mkSafeRule ⟨litAtom "error",
    [(.pos, .trueAtom (.node [litAtom "error", varAtom "Reason"]))]⟩

/-- Initial agreement rule 2: forbids nested `Sayer says (Agent says Fact)`. -/
@[expose] def consortium1Rule2 : SafeRule :=
  mkSafeRule ⟨.node [litAtom "error", .node [litAtom "illegal",
      .node [varAtom "Sayer", litAtom "says",
        .node [varAtom "Agent", litAtom "says", varAtom "Fact"]]]],
    [(.pos, .trueAtom (.node [varAtom "Sayer", litAtom "says",
      .node [varAtom "Agent", litAtom "says", varAtom "Fact"]]))]⟩

/-- Initial agreement rule 3: forbids distinct simultaneous actors `X` and `Y`. -/
@[expose] def consortium1Rule3 : SafeRule :=
  mkSafeRule ⟨.node [litAtom "error",
      .node [litAtom "two", litAtom "actors", varAtom "X", litAtom "also", varAtom "Y"]],
    [(.pos, .trueAtom (.node [litAtom "actor", varAtom "X"])),
     (.pos, .trueAtom (.node [litAtom "actor", varAtom "Y"])),
     (.pos, .diff [varAtom "X", varAtom "Y"])]⟩

/-- Initial agreement rule 4: only driver `Driver` may declare inputs of `(Driver Name)`. -/
@[expose] def consortium1Rule4 : SafeRule :=
  mkSafeRule ⟨.node [litAtom "error",
      .node [varAtom "Sayer", litAtom "defined", litAtom "input", varAtom "Variable",
        litAtom "for", .node [varAtom "Driver", varAtom "Name"], litAtom "illegally"]],
    [(.pos, .trueAtom (.node [varAtom "Sayer", litAtom "says",
      .node [.node [varAtom "Driver", varAtom "Name"], litAtom "has", litAtom "input",
        varAtom "Variable"]])),
     (.pos, .diff [varAtom "Sayer", varAtom "Driver"])]⟩

/-- Initial agreement rule 5: only driver `Driver` may declare outputs of `(Driver Name)`. -/
@[expose] def consortium1Rule5 : SafeRule :=
  mkSafeRule ⟨.node [litAtom "error",
      .node [varAtom "Sayer", litAtom "defined", litAtom "output", varAtom "Label",
        litAtom "for", .node [varAtom "Driver", varAtom "Name"], litAtom "illegally"]],
    [(.pos, .trueAtom (.node [varAtom "Sayer", litAtom "says",
      .node [.node [varAtom "Driver", varAtom "Name"], litAtom "has", litAtom "output",
        varAtom "Label"]])),
     (.pos, .diff [varAtom "Sayer", varAtom "Driver"])]⟩

/-- Initial agreement rule 6: forbids executing `Task2` when its input task `Task1` is not
executed. -/
@[expose] def consortium1Rule6 : SafeRule :=
  mkSafeRule ⟨.node [litAtom "error",
      .node [litAtom "illegal", .node [varAtom "Task2", litAtom "executed"],
        litAtom "when", litAtom "input", .node [varAtom "Task1", varAtom "Label"],
        litAtom "aint", litAtom "executed", litAtom "yet"]],
    [(.pos, .trueAtom (.node [varAtom "Task2", litAtom "executed"])),
     (.pos, .trueAtom (.node [varAtom "Task2", litAtom "has", litAtom "input",
      .node [varAtom "Task1", varAtom "Label"]])),
     (.neg, .trueAtom (.node [varAtom "Task1", litAtom "executed"]))]⟩

/-- Initial agreement rule 7: infers `Worker reads Variable` for executed tasks of the actor. -/
@[expose] def consortium1Rule7 : SafeRule :=
  mkSafeRule ⟨.node [varAtom "Worker", litAtom "reads", varAtom "Variable"],
    [(.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "input", varAtom "Variable"])),
     (.pos, .trueAtom (.node [litAtom "actor", varAtom "Worker"])),
     (.pos, .trueAtom (.node [varAtom "Worker", litAtom "says",
      .node [varAtom "Task", litAtom "executed"]]))]⟩

/-- Initial agreement rule 8: infers `Worker writes (Task Label)` for executed tasks of the
actor. -/
@[expose] def consortium1Rule8 : SafeRule :=
  mkSafeRule ⟨.node [varAtom "Worker", litAtom "writes",
      .node [varAtom "Task", varAtom "Label"]],
    [(.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "output", varAtom "Label"])),
     (.pos, .trueAtom (.node [litAtom "actor", varAtom "Worker"])),
     (.pos, .trueAtom (.node [varAtom "Worker", litAtom "says",
      .node [varAtom "Task", litAtom "executed"]]))]⟩

/-- Initial agreement rule 9: prevents non-`consortium` agents from forging `reads`/`writes`
effects. -/
@[expose] def consortium1Rule9 : SafeRule :=
  mkSafeRule ⟨.node [litAtom "error",
      .node [litAtom "illegal", .node [varAtom "Worker", varAtom "Verb", varAtom "Variable"],
        litAtom "mimicking", litAtom "effect"]],
    [(.pos, .trueAtom (.node [varAtom "Sayer", litAtom "says",
      .node [varAtom "Worker", varAtom "Verb", varAtom "Variable"]])),
     (.pos, .diff [litAtom "consortium", varAtom "Sayer"]),
     (.neg, .diff [varAtom "Verb", litAtom "writes", litAtom "reads"])]⟩

/-- Initial agreement rule 10: forbids reading a variable involving `Checker` without
`Checker`'s authorisation. -/
@[expose] def consortium1Rule10 : SafeRule :=
  mkSafeRule ⟨.node [litAtom "error",
      .node [litAtom "illegal", litAtom "read", litAtom "by", varAtom "Worker",
        litAtom "of", varAtom "Variable", litAtom "without", varAtom "Checker",
        litAtom "authorisation"]],
    [(.pos, .trueAtom (.node [varAtom "Worker", litAtom "reads", varAtom "Variable"])),
     (.pos, .trueAtom (.node [varAtom "Worker", litAtom "says",
      .node [varAtom "Task", litAtom "executed"]])),
     (.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "input", varAtom "Variable"])),
     (.pos, .trueAtom (.node [varAtom "Variable", litAtom "involves", varAtom "Checker"])),
     (.neg, .trueAtom (.node [varAtom "Checker", litAtom "says",
      .node [litAtom "authorise", litAtom "read", litAtom "of", varAtom "Variable",
        litAtom "for", varAtom "Task", litAtom "by", varAtom "Worker"]]))]⟩

/-- Initial agreement rule 11a: `Checker controls Variable` implies `Variable involves Checker`. -/
@[expose] def consortium1Rule11a : SafeRule :=
  mkSafeRule ⟨.node [varAtom "Variable", litAtom "involves", varAtom "Checker"],
    [(.pos, .trueAtom (.node [varAtom "Checker", litAtom "controls", varAtom "Variable"]))]⟩

/-- Initial agreement rule 11b: checker involvement propagates from task inputs to task outputs. -/
@[expose] def consortium1Rule11b : SafeRule :=
  mkSafeRule ⟨.node [.node [varAtom "Task", varAtom "Label"],
      litAtom "involves", varAtom "Checker"],
    [(.pos, .trueAtom (.node [varAtom "Variable", litAtom "involves", varAtom "Checker"])),
     (.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "input", varAtom "Variable"])),
     (.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "output", varAtom "Label"]))]⟩

/-- Complete Brane initial agreement policy (`consortium 1`) containing all 12 distinct Slick
rules. -/
@[expose] def consortium1Policy : Policy :=
  [consortium1Rule1, consortium1Rule2, consortium1Rule3, consortium1Rule4, consortium1Rule5,
   consortium1Rule6, consortium1Rule7, consortium1Rule8, consortium1Rule9, consortium1Rule10,
   consortium1Rule11a, consortium1Rule11b]

/-- Initial agreement message `consortium 1` authored by `consortium`. -/
@[expose] def consortium1Msg : Message := ⟨consortiumAgent, consortium1Policy⟩

/-- Every rule in `consortium1Policy` is syntactically range-restricted. -/
theorem consortium1Policy_all_rangeRestricted :
    (consortium1Policy.all fun sr ↦ Rule.isRangeRestricted sr.1) = true := by decide

/-! ### Scenario 1: Isolated Authorisation and Execution -/

/-- Statement `surf 1`: defines and executes `(surf utils)` outputting `entry-count`. -/
@[expose] def surf1Msg : Message :=
  ⟨surfAgent,
    [groundSafeRule (braneHasOutput surfUtilsTask "entry-count") [],
     groundSafeRule (braneExecuted surfUtilsTask) []]⟩

/-- Statement `amy 1`: defines workflow task `(amy count-patients)` reading `entry-count` and
`patients` and outputting `num-patients`. -/
@[expose] def amy1Msg : Message :=
  ⟨amyAgent,
    [groundSafeRule (braneHasInput amyCountPatientsTask entryCountVar) [],
     groundSafeRule (braneHasInput amyCountPatientsTask patientsVar) [],
     groundSafeRule (braneHasOutput amyCountPatientsTask "num-patients") []]⟩

/-- Statement `st-antonius 1`: defines, asserts control over, and executes
`(st-antonius patients-2024)`. -/
@[expose] def stAntonius1Msg : Message :=
  ⟨stAntoniusAgent,
    [groundSafeRule (braneHasOutput stAntoniusPatientsTask "patients") [],
     groundSafeRule (braneControls stAntoniusAgent patientsVar) [],
     groundSafeRule (braneExecuted stAntoniusPatientsTask) []]⟩

/-- Statement `dan 1`: Disruptor Dan attempts to assert control over `patients`. -/
@[expose] def dan1Msg : Message :=
  ⟨danAgent, [groundSafeRule (braneControls danAgent patientsVar) []]⟩

/-- Statement `st-antonius 2`: authorises `st-antonius` to read `patients` in `(amy count-patients)`
and declares `(amy count-patients)` executed. -/
@[expose] def stAntonius2Msg : Message :=
  ⟨stAntoniusAgent,
    [groundSafeRule (braneAuthoriseRead patientsVar amyCountPatientsTask stAntoniusAgent) [],
     groundSafeRule (braneExecuted amyCountPatientsTask) []]⟩

/-- Statement `amy 2`: defines and executes terminal read task `(amy end)` taking `num-patients`
as input. -/
@[expose] def amy2Msg : Message :=
  ⟨amyAgent,
    [groundSafeRule (braneHasInput amyEndTask numPatientsVar) [],
     groundSafeRule (braneExecuted amyEndTask) []]⟩

/-- Statement `st-antonius 3`: authorises `amy` to read `num-patients` in `(amy end)`. -/
@[expose] def stAntonius3Msg : Message :=
  ⟨stAntoniusAgent,
    [groundSafeRule (braneAuthoriseRead numPatientsVar amyEndTask amyAgent) []]⟩

/-- St. Antonius's action executing `(amy count-patients)` without Dan's `dan 1`. -/
@[expose] def stAntoniusCountAct : Action :=
  ⟨stAntoniusAgent, consortium1Msg, [surf1Msg, amy1Msg, stAntonius1Msg, stAntonius2Msg]⟩

/-- Counterfactual action poisoning `stAntoniusCountAct` with `dan 1` lacking Dan's
authorisation. -/
@[expose] def danPoisonedCountAct : Action :=
  ⟨stAntoniusAgent, consortium1Msg, [surf1Msg, amy1Msg, stAntonius1Msg, dan1Msg, stAntonius2Msg]⟩

/-- Amy's premature attempt at `(amy end)` omitting `st-antonius 3`. -/
@[expose] def amyPrematureEndAct : Action :=
  ⟨amyAgent, consortium1Msg, [surf1Msg, amy1Msg, stAntonius1Msg, stAntonius2Msg, amy2Msg]⟩

/-- Amy's complete action executing `(amy end)` with `st-antonius 3`. -/
@[expose] def amyEndAct : Action :=
  ⟨amyAgent, consortium1Msg,
    [surf1Msg, amy1Msg, stAntonius1Msg, stAntonius2Msg, amy2Msg, stAntonius3Msg]⟩

/-- Shared ground facts and `says`-reflections contributed by `surf 1`, `amy 1`, and
`st-antonius 1`. -/
@[expose] def scenario1PreDanFacts : List Fact :=
  [braneHasOutput surfUtilsTask "entry-count",
   braneSays surfAgent (braneHasOutput surfUtilsTask "entry-count"),
   braneExecuted surfUtilsTask,
   braneSays surfAgent (braneExecuted surfUtilsTask),
   braneHasInput amyCountPatientsTask entryCountVar,
   braneSays amyAgent (braneHasInput amyCountPatientsTask entryCountVar),
   braneHasInput amyCountPatientsTask patientsVar,
   braneSays amyAgent (braneHasInput amyCountPatientsTask patientsVar),
   braneHasOutput amyCountPatientsTask "num-patients",
   braneSays amyAgent (braneHasOutput amyCountPatientsTask "num-patients"),
   braneHasOutput stAntoniusPatientsTask "patients",
   braneSays stAntoniusAgent (braneHasOutput stAntoniusPatientsTask "patients"),
   braneControls stAntoniusAgent patientsVar,
   braneSays stAntoniusAgent (braneControls stAntoniusAgent patientsVar),
   braneExecuted stAntoniusPatientsTask,
   braneSays stAntoniusAgent (braneExecuted stAntoniusPatientsTask)]

/-- Shared ground facts and `says`-reflections contributed by `surf 1`, `amy 1`, `st-antonius 1`,
and `st-antonius 2`. -/
@[expose] def scenario1BaseFacts : List Fact :=
  scenario1PreDanFacts ++
  [braneAuthoriseRead patientsVar amyCountPatientsTask stAntoniusAgent,
   braneSays stAntoniusAgent
    (braneAuthoriseRead patientsVar amyCountPatientsTask stAntoniusAgent),
   braneExecuted amyCountPatientsTask,
   braneSays stAntoniusAgent (braneExecuted amyCountPatientsTask)]

/-- Single kernel evaluation of `braneEval` on the policy extracted from `stAntoniusCountAct`. -/
theorem wfsEval_extract_stAntoniusCountAct_eq :
    braneEval (extract stAntoniusCountAct.payload) =
      [reflectActor stAntoniusAgent,
       braneSays stAntoniusAgent (reflectActor stAntoniusAgent)] ++
      scenario1BaseFacts ++
      [braneReads stAntoniusAgent entryCountVar,
       braneReads stAntoniusAgent patientsVar,
       braneSays consortiumAgent (braneReads stAntoniusAgent entryCountVar),
       braneSays consortiumAgent (braneReads stAntoniusAgent patientsVar),
       braneWrites stAntoniusAgent numPatientsVar,
       braneWrites stAntoniusAgent patientsVar,
       braneSays consortiumAgent (braneWrites stAntoniusAgent numPatientsVar),
       braneSays consortiumAgent (braneWrites stAntoniusAgent patientsVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneInvolves numPatientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar stAntoniusAgent)] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- The policy extracted from `stAntoniusCountAct` is Slick-valid under `braneEval`. -/
theorem slickValid_extract_stAntoniusCountAct :
    slickValid braneEval (extract stAntoniusCountAct.payload) := by
  apply slickValid_wfsEval_of_not_mem
  change errorFact ∉ braneEval (extract stAntoniusCountAct.payload)
  rw [wfsEval_extract_stAntoniusCountAct_eq]
  decide

/-- Action `stAntoniusCountAct` is statically valid under `braneEval`. -/
theorem validAct_stAntoniusCountAct :
    (runtimeOntology braneEval).ValidAct stAntoniusCountAct := by
  rw [validAct_runtime_iff]
  exact slickValid_iff_not_mem.mp slickValid_extract_stAntoniusCountAct

/-- Exact enumerated data-plane effects of `stAntoniusCountAct`. -/
theorem runtimeEnumEffectsOf_stAntoniusCountAct :
    (runtimeEnumEffectsOf braneEval stAntoniusCountAct).1 =
      ([(stAntoniusAgent, braneReads stAntoniusAgent entryCountVar),
        (stAntoniusAgent, braneReads stAntoniusAgent patientsVar),
        (stAntoniusAgent, braneWrites stAntoniusAgent numPatientsVar),
        (stAntoniusAgent, braneWrites stAntoniusAgent patientsVar)] : List (Agent × Fact)) := by
  rw [runtimeEnumEffectsOf_val, wfsEval_extract_stAntoniusCountAct_eq]
  rfl

/-- Exact characterization of the data-plane effects of `stAntoniusCountAct`. -/
theorem effectOf_stAntoniusCountAct_iff (e : Agent × Fact) :
    (runtimeOntology braneEval).EffectOf stAntoniusCountAct e ↔
      e = (stAntoniusAgent, braneReads stAntoniusAgent entryCountVar) ∨
      e = (stAntoniusAgent, braneReads stAntoniusAgent patientsVar) ∨
      e = (stAntoniusAgent, braneWrites stAntoniusAgent numPatientsVar) ∨
      e = (stAntoniusAgent, braneWrites stAntoniusAgent patientsVar) := by
  rw [effectOf_runtime_iff braneEval stAntoniusCountAct e
    runtimeEnumEffectsOf_stAntoniusCountAct]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- Single kernel evaluation of `braneEval` on the policy extracted from `danPoisonedCountAct`. -/
theorem wfsEval_extract_danPoisonedCountAct_eq :
    braneEval (extract danPoisonedCountAct.payload) =
      [reflectActor stAntoniusAgent,
       braneSays stAntoniusAgent (reflectActor stAntoniusAgent)] ++
      scenario1PreDanFacts ++
      [braneControls danAgent patientsVar,
       braneSays danAgent (braneControls danAgent patientsVar),
       braneAuthoriseRead patientsVar amyCountPatientsTask stAntoniusAgent,
       braneSays stAntoniusAgent
        (braneAuthoriseRead patientsVar amyCountPatientsTask stAntoniusAgent),
       braneExecuted amyCountPatientsTask,
       braneSays stAntoniusAgent (braneExecuted amyCountPatientsTask),
       braneReads stAntoniusAgent entryCountVar,
       braneReads stAntoniusAgent patientsVar,
       braneSays consortiumAgent (braneReads stAntoniusAgent entryCountVar),
       braneSays consortiumAgent (braneReads stAntoniusAgent patientsVar),
       braneWrites stAntoniusAgent numPatientsVar,
       braneWrites stAntoniusAgent patientsVar,
       braneSays consortiumAgent (braneWrites stAntoniusAgent numPatientsVar),
       braneSays consortiumAgent (braneWrites stAntoniusAgent patientsVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneInvolves patientsVar danAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneSays consortiumAgent (braneInvolves patientsVar danAgent),
       braneIllegalRead stAntoniusAgent patientsVar danAgent,
       braneSays consortiumAgent (braneIllegalRead stAntoniusAgent patientsVar danAgent),
       braneInvolves numPatientsVar stAntoniusAgent,
       braneInvolves numPatientsVar danAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar stAntoniusAgent),
       braneSays consortiumAgent (braneInvolves numPatientsVar danAgent),
       errorFact,
       braneSays consortiumAgent errorFact] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- Including `dan 1` without Dan's authorisation renders `danPoisonedCountAct` statically
invalid. -/
theorem not_validAct_danPoisonedCountAct :
    ¬ (runtimeOntology braneEval).ValidAct danPoisonedCountAct := by
  rw [validAct_runtime_iff, wfsEval_extract_danPoisonedCountAct_eq]
  decide

/-- Because `danPoisonedCountAct` is statically invalid, it is prohibited in every
configuration. -/
theorem prohibited_danPoisonedCountAct (c : Config) :
    (runtimeOntology braneEval).Prohibited c danPoisonedCountAct :=
  (runtimeOntology braneEval).prohibited_of_not_validAct c not_validAct_danPoisonedCountAct

/-- Single kernel evaluation of `braneEval` on the policy extracted from `amyPrematureEndAct`. -/
theorem wfsEval_extract_amyPrematureEndAct_eq :
    braneEval (extract amyPrematureEndAct.payload) =
      [reflectActor amyAgent,
       braneSays amyAgent (reflectActor amyAgent)] ++
      scenario1BaseFacts ++
      [braneHasInput amyEndTask numPatientsVar,
       braneSays amyAgent (braneHasInput amyEndTask numPatientsVar),
       braneExecuted amyEndTask,
       braneSays amyAgent (braneExecuted amyEndTask),
       braneReads amyAgent numPatientsVar,
       braneSays consortiumAgent (braneReads amyAgent numPatientsVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneInvolves numPatientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar stAntoniusAgent),
       braneIllegalRead amyAgent numPatientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneIllegalRead amyAgent numPatientsVar stAntoniusAgent),
       errorFact,
       braneSays consortiumAgent errorFact] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- Omitting `st-antonius 3` leaves `amyPrematureEndAct` statically invalid because
`num-patients` transitively involves `st-antonius`. -/
theorem not_validAct_amyPrematureEndAct :
    ¬ (runtimeOntology braneEval).ValidAct amyPrematureEndAct := by
  rw [validAct_runtime_iff, wfsEval_extract_amyPrematureEndAct_eq]
  decide

/-- Because `amyPrematureEndAct` is statically invalid, it is prohibited in every configuration. -/
theorem prohibited_amyPrematureEndAct (c : Config) :
    (runtimeOntology braneEval).Prohibited c amyPrematureEndAct :=
  (runtimeOntology braneEval).prohibited_of_not_validAct c not_validAct_amyPrematureEndAct

/-- Single kernel evaluation of `braneEval` on the policy extracted from `amyEndAct`. -/
theorem wfsEval_extract_amyEndAct_eq :
    braneEval (extract amyEndAct.payload) =
      [reflectActor amyAgent,
       braneSays amyAgent (reflectActor amyAgent)] ++
      scenario1BaseFacts ++
      [braneHasInput amyEndTask numPatientsVar,
       braneSays amyAgent (braneHasInput amyEndTask numPatientsVar),
       braneExecuted amyEndTask,
       braneSays amyAgent (braneExecuted amyEndTask),
       braneAuthoriseRead numPatientsVar amyEndTask amyAgent,
       braneSays stAntoniusAgent (braneAuthoriseRead numPatientsVar amyEndTask amyAgent),
       braneReads amyAgent numPatientsVar,
       braneSays consortiumAgent (braneReads amyAgent numPatientsVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneInvolves numPatientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar stAntoniusAgent)] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- The policy extracted from `amyEndAct` is Slick-valid under `braneEval`. -/
theorem slickValid_extract_amyEndAct :
    slickValid braneEval (extract amyEndAct.payload) := by
  apply slickValid_wfsEval_of_not_mem
  change errorFact ∉ braneEval (extract amyEndAct.payload)
  rw [wfsEval_extract_amyEndAct_eq]
  decide

/-- Action `amyEndAct` is statically valid under `braneEval`. -/
theorem validAct_amyEndAct : (runtimeOntology braneEval).ValidAct amyEndAct := by
  rw [validAct_runtime_iff]
  exact slickValid_iff_not_mem.mp slickValid_extract_amyEndAct

/-- Exact enumerated data-plane effect list of `amyEndAct`. -/
theorem runtimeEnumEffectsOf_amyEndAct :
    (runtimeEnumEffectsOf braneEval amyEndAct).1 =
      ([(amyAgent, braneReads amyAgent numPatientsVar)] : List (Agent × Fact)) := by
  rw [runtimeEnumEffectsOf_val, wfsEval_extract_amyEndAct_eq]
  rfl

/-- Exact characterization of the static effects of `amyEndAct`. -/
theorem effectOf_amyEndAct_iff (e : Agent × Fact) :
    (runtimeOntology braneEval).EffectOf amyEndAct e ↔
      e = (amyAgent, braneReads amyAgent numPatientsVar) := by
  rw [effectOf_runtime_iff braneEval amyEndAct e runtimeEnumEffectsOf_amyEndAct,
    List.mem_singleton]

/-! ### Scenario 2: Distributed Multi-Domain Workflow Execution -/

/-- Statement `bob 1`: defines Bob's four-step consented-patient workflow, conditional blanket
authorisation rule, and execution of Steps 1 and 4. -/
@[expose] def bob1Msg : Message :=
  ⟨bobAgent,
    [groundSafeRule (braneHasOutput bobStep1Task "filter-consented") [],
     groundSafeRule (braneHasInput bobStep2Task filterConsentedVar) [],
     groundSafeRule (braneHasInput bobStep2Task patientsVar) [],
     groundSafeRule (braneHasOutput bobStep2Task "consented") [],
     groundSafeRule (braneHasInput bobStep3Task entryCountVar) [],
     groundSafeRule (braneHasInput bobStep3Task consentedVar) [],
     groundSafeRule (braneHasOutput bobStep3Task "num-consented") [],
     groundSafeRule (braneHasInput bobStep4Task numConsentedVar) [],
     mkSafeRule ⟨.node [litAtom "authorise", litAtom "read", litAtom "of", varAtom "Variable",
       litAtom "for", varAtom "Task", litAtom "by", varAtom "Worker"],
       [(.pos, .trueAtom (.node [varAtom "Worker", litAtom "says",
         .node [varAtom "Task", litAtom "executed"]])),
        (.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "input",
         varAtom "Variable"]))]⟩,
     groundSafeRule (braneExecuted bobStep1Task) [],
     groundSafeRule (braneExecuted bobStep4Task) []]⟩

/-- Statement `surf 2`: SURF states execution of Step 2 (`(bob step2)`). -/
@[expose] def surf2Msg : Message :=
  ⟨surfAgent, [groundSafeRule (braneExecuted bobStep2Task) []]⟩

/-- Statement `st-antonius 4`: St. Antonius states execution of Step 3 and authorises Steps 2, 3,
and 4 for `surf`, `st-antonius`, and `bob` respectively. -/
@[expose] def stAntonius4Msg : Message :=
  ⟨stAntoniusAgent,
    [groundSafeRule (braneExecuted bobStep3Task) [],
     groundSafeRule (braneAuthoriseRead patientsVar bobStep2Task surfAgent) [],
     groundSafeRule (braneAuthoriseRead consentedVar bobStep3Task stAntoniusAgent) [],
     groundSafeRule (braneAuthoriseRead numConsentedVar bobStep4Task bobAgent) []]⟩

/-- Bob's distributed workflow action enacting Step 1 and Step 4 under `consortium 1`. -/
@[expose] def bobStep4Act : Action :=
  ⟨bobAgent, consortium1Msg, [surf1Msg, stAntonius1Msg, bob1Msg, surf2Msg, stAntonius4Msg]⟩

/-- Single kernel evaluation of `braneEval` on the policy extracted from `bobStep4Act`. -/
theorem wfsEval_extract_bobStep4Act_eq :
    braneEval (extract bobStep4Act.payload) =
      [reflectActor bobAgent, braneSays bobAgent (reflectActor bobAgent),
       braneHasOutput surfUtilsTask "entry-count",
       braneSays surfAgent (braneHasOutput surfUtilsTask "entry-count"),
       braneExecuted surfUtilsTask, braneSays surfAgent (braneExecuted surfUtilsTask),
       braneHasOutput stAntoniusPatientsTask "patients",
       braneSays stAntoniusAgent (braneHasOutput stAntoniusPatientsTask "patients"),
       braneControls stAntoniusAgent patientsVar,
       braneSays stAntoniusAgent (braneControls stAntoniusAgent patientsVar),
       braneExecuted stAntoniusPatientsTask,
       braneSays stAntoniusAgent (braneExecuted stAntoniusPatientsTask),
       braneHasOutput bobStep1Task "filter-consented",
       braneSays bobAgent (braneHasOutput bobStep1Task "filter-consented"),
       braneHasInput bobStep2Task filterConsentedVar,
       braneSays bobAgent (braneHasInput bobStep2Task filterConsentedVar),
       braneHasInput bobStep2Task patientsVar,
       braneSays bobAgent (braneHasInput bobStep2Task patientsVar),
       braneHasOutput bobStep2Task "consented",
       braneSays bobAgent (braneHasOutput bobStep2Task "consented"),
       braneHasInput bobStep3Task entryCountVar,
       braneSays bobAgent (braneHasInput bobStep3Task entryCountVar),
       braneHasInput bobStep3Task consentedVar,
       braneSays bobAgent (braneHasInput bobStep3Task consentedVar),
       braneHasOutput bobStep3Task "num-consented",
       braneSays bobAgent (braneHasOutput bobStep3Task "num-consented"),
       braneHasInput bobStep4Task numConsentedVar,
       braneSays bobAgent (braneHasInput bobStep4Task numConsentedVar),
       braneExecuted bobStep1Task, braneSays bobAgent (braneExecuted bobStep1Task),
       braneExecuted bobStep4Task, braneSays bobAgent (braneExecuted bobStep4Task),
       braneExecuted bobStep2Task, braneSays surfAgent (braneExecuted bobStep2Task),
       braneExecuted bobStep3Task, braneSays stAntoniusAgent (braneExecuted bobStep3Task),
       braneAuthoriseRead patientsVar bobStep2Task surfAgent,
       braneSays stAntoniusAgent (braneAuthoriseRead patientsVar bobStep2Task surfAgent),
       braneAuthoriseRead consentedVar bobStep3Task stAntoniusAgent,
       braneSays stAntoniusAgent (braneAuthoriseRead consentedVar bobStep3Task stAntoniusAgent),
       braneAuthoriseRead numConsentedVar bobStep4Task bobAgent,
       braneSays stAntoniusAgent (braneAuthoriseRead numConsentedVar bobStep4Task bobAgent),
       braneReads bobAgent numConsentedVar,
       braneSays consortiumAgent (braneReads bobAgent numConsentedVar),
       braneWrites bobAgent filterConsentedVar,
       braneSays consortiumAgent (braneWrites bobAgent filterConsentedVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneAuthoriseRead filterConsentedVar bobStep2Task surfAgent,
       braneAuthoriseRead entryCountVar bobStep3Task stAntoniusAgent,
       braneSays bobAgent (braneAuthoriseRead numConsentedVar bobStep4Task bobAgent),
       braneSays bobAgent (braneAuthoriseRead filterConsentedVar bobStep2Task surfAgent),
       braneSays bobAgent (braneAuthoriseRead patientsVar bobStep2Task surfAgent),
       braneSays bobAgent (braneAuthoriseRead entryCountVar bobStep3Task stAntoniusAgent),
       braneSays bobAgent (braneAuthoriseRead consentedVar bobStep3Task stAntoniusAgent),
       braneInvolves consentedVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves consentedVar stAntoniusAgent),
       braneInvolves numConsentedVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves numConsentedVar stAntoniusAgent)] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- Action `bobStep4Act` is statically valid under `braneEval`. -/
theorem validAct_bobStep4Act : (runtimeOntology braneEval).ValidAct bobStep4Act := by
  rw [validAct_runtime_iff, wfsEval_extract_bobStep4Act_eq]
  decide

/-- Exact enumerated data-plane effects of `bobStep4Act`. -/
theorem runtimeEnumEffectsOf_bobStep4Act :
    (runtimeEnumEffectsOf braneEval bobStep4Act).1 =
      ([(bobAgent, braneReads bobAgent numConsentedVar),
        (bobAgent, braneWrites bobAgent filterConsentedVar)] : List (Agent × Fact)) := by
  rw [runtimeEnumEffectsOf_val, wfsEval_extract_bobStep4Act_eq]
  rfl

/-- Exact characterization of the static effects of `bobStep4Act`. -/
theorem effectOf_bobStep4Act_iff (e : Agent × Fact) :
    (runtimeOntology braneEval).EffectOf bobStep4Act e ↔
      e = (bobAgent, braneReads bobAgent numConsentedVar) ∨
      e = (bobAgent, braneWrites bobAgent filterConsentedVar) := by
  rw [effectOf_runtime_iff braneEval bobStep4Act e runtimeEnumEffectsOf_bobStep4Act]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-! ### Scenario 5: Dynamic Agreement Amendment (`consortium 2`) and Insensitive Opt-Out -/

/-- Agreement amendment rule granting `surf` direct involvement in `entry-count`. -/
@[expose] def consortium2SurfInvolvesRule : SafeRule :=
  groundSafeRule (braneInvolves entryCountVar surfAgent) []

/-- Amended base `involves` rule conditioned on `not Checker says (Variable is insensitive)`. -/
@[expose] def consortium2InvolvesBaseRule : SafeRule :=
  mkSafeRule ⟨.node [varAtom "Variable", litAtom "involves", varAtom "Checker"],
    [(.pos, .trueAtom (.node [varAtom "Checker", litAtom "controls", varAtom "Variable"])),
     (.neg, .trueAtom (.node [varAtom "Checker", litAtom "says",
      .node [varAtom "Variable", litAtom "is", litAtom "insensitive"]]))]⟩

/-- Amended inductive `involves` rule conditioned on `not Checker says ((Task Label) is
insensitive)`. -/
@[expose] def consortium2InvolvesStepRule : SafeRule :=
  mkSafeRule ⟨.node [.node [varAtom "Task", varAtom "Label"],
      litAtom "involves", varAtom "Checker"],
    [(.pos, .trueAtom (.node [varAtom "Variable", litAtom "involves", varAtom "Checker"])),
     (.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "input", varAtom "Variable"])),
     (.pos, .trueAtom (.node [varAtom "Task", litAtom "has", litAtom "output", varAtom "Label"])),
     (.neg, .trueAtom (.node [varAtom "Checker", litAtom "says",
      .node [.node [varAtom "Task", varAtom "Label"], litAtom "is", litAtom "insensitive"]]))]⟩

/-- Complete amended policy `consortium 2` replacing the `involves` rules of `consortium 1`. -/
@[expose] def consortium2Policy : Policy :=
  [consortium1Rule1, consortium1Rule2, consortium1Rule3, consortium1Rule4, consortium1Rule5,
   consortium1Rule6, consortium1Rule7, consortium1Rule8, consortium1Rule9, consortium1Rule10,
   consortium2SurfInvolvesRule, consortium2InvolvesBaseRule, consortium2InvolvesStepRule]

/-- Amended agreement message `consortium 2` authored by `consortium`. -/
@[expose] def consortium2Msg : Message := ⟨consortiumAgent, consortium2Policy⟩

/-- Statement `st-antonius 7`: declares `((amy count-patients) num-patients)` insensitive. -/
@[expose] def stAntonius7Msg : Message :=
  ⟨stAntoniusAgent, [groundSafeRule (braneInsensitive numPatientsVar) []]⟩

/-- SURF's authorisation allowing `bob` to read `num-patients` in `(bob report)`. -/
@[expose] def surfAuthoriseBobReportMsg : Message :=
  ⟨surfAgent, [groundSafeRule (braneAuthoriseRead numPatientsVar bobReportTask bobAgent) []]⟩

/-- Bob's statement declaring and executing `(bob report)` with input `num-patients`. -/
@[expose] def bobReportMsg : Message :=
  ⟨bobAgent,
    [groundSafeRule (braneHasInput bobReportTask numPatientsVar) [],
     groundSafeRule (braneExecuted bobReportTask) []]⟩

/-- Downstream action by Bob reading `num-patients` under `consortium 2` without any per-task
authorisation from St. Antonius, relying on `st-antonius 7` (`is insensitive`). -/
@[expose] def bobReportAct : Action :=
  ⟨bobAgent, consortium2Msg,
    [surf1Msg, amy1Msg, stAntonius1Msg, stAntonius2Msg, stAntonius7Msg,
      surfAuthoriseBobReportMsg, bobReportMsg]⟩

/-- Counterfactual counterpart to `bobReportAct` omitting `stAntonius7Msg`. -/
@[expose] def bobReportNoInsensitiveAct : Action :=
  ⟨bobAgent, consortium2Msg,
    [surf1Msg, amy1Msg, stAntonius1Msg, stAntonius2Msg,
      surfAuthoriseBobReportMsg, bobReportMsg]⟩

/-- Counterfactual action repeating `stAntoniusCountAct` under `consortium 2` without SURF's
authorisation for `entry-count`. -/
@[expose] def stAntoniusCountConsortium2Act : Action :=
  ⟨stAntoniusAgent, consortium2Msg, [surf1Msg, amy1Msg, stAntonius1Msg, stAntonius2Msg]⟩

/-- Single kernel evaluation of `braneEval` on the policy extracted from `bobReportAct`. -/
theorem wfsEval_extract_bobReportAct_eq :
    braneEval (extract bobReportAct.payload) =
      [braneInvolves entryCountVar surfAgent,
       braneSays consortiumAgent (braneInvolves entryCountVar surfAgent),
       reflectActor bobAgent,
       braneSays bobAgent (reflectActor bobAgent)] ++
      scenario1BaseFacts ++
      [braneInsensitive numPatientsVar,
       braneSays stAntoniusAgent (braneInsensitive numPatientsVar),
       braneAuthoriseRead numPatientsVar bobReportTask bobAgent,
       braneSays surfAgent (braneAuthoriseRead numPatientsVar bobReportTask bobAgent),
       braneHasInput bobReportTask numPatientsVar,
       braneSays bobAgent (braneHasInput bobReportTask numPatientsVar),
       braneExecuted bobReportTask,
       braneSays bobAgent (braneExecuted bobReportTask),
       braneReads bobAgent numPatientsVar,
       braneSays consortiumAgent (braneReads bobAgent numPatientsVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneInvolves numPatientsVar surfAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar surfAgent)] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- With `st-antonius 7`, `num-patients` no longer involves `st-antonius` in `bobReportAct`. -/
theorem not_involves_stAntonius_bobReportAct :
    braneInvolves numPatientsVar stAntoniusAgent ∉ braneEval (extract bobReportAct.payload) := by
  rw [wfsEval_extract_bobReportAct_eq]
  decide

/-- Action `bobReportAct` is statically valid under `braneEval` without St. Antonius's
per-task authorisation. -/
theorem validAct_bobReportAct : (runtimeOntology braneEval).ValidAct bobReportAct := by
  rw [validAct_runtime_iff, wfsEval_extract_bobReportAct_eq]
  decide

/-- Exact enumerated data-plane effect list of `bobReportAct`. -/
theorem runtimeEnumEffectsOf_bobReportAct :
    (runtimeEnumEffectsOf braneEval bobReportAct).1 =
      ([(bobAgent, braneReads bobAgent numPatientsVar)] : List (Agent × Fact)) := by
  rw [runtimeEnumEffectsOf_val, wfsEval_extract_bobReportAct_eq]
  rfl

/-- Exact characterization of the static effects of `bobReportAct`. -/
theorem effectOf_bobReportAct_iff (e : Agent × Fact) :
    (runtimeOntology braneEval).EffectOf bobReportAct e ↔
      e = (bobAgent, braneReads bobAgent numPatientsVar) := by
  rw [effectOf_runtime_iff braneEval bobReportAct e runtimeEnumEffectsOf_bobReportAct,
    List.mem_singleton]

/-- Single kernel evaluation of `braneEval` on `bobReportNoInsensitiveAct`. -/
theorem wfsEval_extract_bobReportNoInsensitiveAct_eq :
    braneEval (extract bobReportNoInsensitiveAct.payload) =
      [braneInvolves entryCountVar surfAgent,
       braneSays consortiumAgent (braneInvolves entryCountVar surfAgent),
       reflectActor bobAgent,
       braneSays bobAgent (reflectActor bobAgent)] ++
      scenario1BaseFacts ++
      [braneAuthoriseRead numPatientsVar bobReportTask bobAgent,
       braneSays surfAgent (braneAuthoriseRead numPatientsVar bobReportTask bobAgent),
       braneHasInput bobReportTask numPatientsVar,
       braneSays bobAgent (braneHasInput bobReportTask numPatientsVar),
       braneExecuted bobReportTask,
       braneSays bobAgent (braneExecuted bobReportTask),
       braneReads bobAgent numPatientsVar,
       braneSays consortiumAgent (braneReads bobAgent numPatientsVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneInvolves numPatientsVar surfAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar surfAgent),
       braneInvolves numPatientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar stAntoniusAgent),
       braneIllegalRead bobAgent numPatientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneIllegalRead bobAgent numPatientsVar stAntoniusAgent),
       errorFact,
       braneSays consortiumAgent errorFact] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- Without `st-antonius 7`, `num-patients` still involves `st-antonius` under `consortium 2`. -/
theorem involves_stAntonius_bobReportNoInsensitiveAct :
    braneInvolves numPatientsVar stAntoniusAgent ∈
      braneEval (extract bobReportNoInsensitiveAct.payload) := by
  rw [wfsEval_extract_bobReportNoInsensitiveAct_eq]
  decide

/-- Without `st-antonius 7`, `bobReportNoInsensitiveAct` is statically invalid and therefore
prohibited in every configuration. -/
theorem prohibited_bobReportNoInsensitiveAct (c : Config) :
    (runtimeOntology braneEval).Prohibited c bobReportNoInsensitiveAct :=
  (runtimeOntology braneEval).prohibited_of_not_validAct c (by
    rw [validAct_runtime_iff, wfsEval_extract_bobReportNoInsensitiveAct_eq]
    decide)

/-- Single kernel evaluation of `braneEval` on `stAntoniusCountConsortium2Act`. -/
theorem wfsEval_extract_stAntoniusCountConsortium2Act_eq :
    braneEval (extract stAntoniusCountConsortium2Act.payload) =
      [braneInvolves entryCountVar surfAgent,
       braneSays consortiumAgent (braneInvolves entryCountVar surfAgent),
       reflectActor stAntoniusAgent,
       braneSays stAntoniusAgent (reflectActor stAntoniusAgent)] ++
      scenario1BaseFacts ++
      [braneReads stAntoniusAgent entryCountVar,
       braneReads stAntoniusAgent patientsVar,
       braneSays consortiumAgent (braneReads stAntoniusAgent entryCountVar),
       braneSays consortiumAgent (braneReads stAntoniusAgent patientsVar),
       braneWrites stAntoniusAgent numPatientsVar,
       braneWrites stAntoniusAgent patientsVar,
       braneSays consortiumAgent (braneWrites stAntoniusAgent numPatientsVar),
       braneSays consortiumAgent (braneWrites stAntoniusAgent patientsVar),
       braneInvolves patientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves patientsVar stAntoniusAgent),
       braneInvolves numPatientsVar surfAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar surfAgent),
       braneIllegalRead stAntoniusAgent entryCountVar surfAgent,
       braneSays consortiumAgent (braneIllegalRead stAntoniusAgent entryCountVar surfAgent),
       braneInvolves numPatientsVar stAntoniusAgent,
       braneSays consortiumAgent (braneInvolves numPatientsVar stAntoniusAgent),
       errorFact,
       braneSays consortiumAgent errorFact] := by
  rw [braneEval_apply, wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]; decide

/-- Under `consortium 2`, SURF regains control over `entry-count`, rendering
`stAntoniusCountConsortium2Act` statically invalid and prohibited in every configuration. -/
theorem prohibited_stAntoniusCountConsortium2Act (c : Config) :
    (runtimeOntology braneEval).Prohibited c stAntoniusCountConsortium2Act :=
  (runtimeOntology braneEval).prohibited_of_not_validAct c (by
    rw [validAct_runtime_iff, wfsEval_extract_stAntoniusCountConsortium2Act_eq]
    decide)

/-- Literal `consortium 2` from Section 6.3.5 with `(surf utils) involves surf.` (task vs
asset variable `entryCountVar`), failing to grant `surf` control over `entry-count`. -/
@[expose] def consortium2LiteralMsg : Message :=
  ⟨consortiumAgent,
    consortium1Policy.take 10 ++ [groundSafeRule (braneInvolves surfUtilsTask surfAgent) [],
      consortium2InvolvesBaseRule, consortium2InvolvesStepRule]⟩
/-- Counterfactual `stAntoniusCountAct` based on `consortium2LiteralMsg`. -/
@[expose] def stAntoniusCountConsortium2LiteralAct : Action :=
  ⟨stAntoniusAgent, consortium2LiteralMsg, [surf1Msg, amy1Msg, stAntonius1Msg, stAntonius2Msg]⟩
/-- Under `(surf utils) involves surf.`, `entry-count` does not involve `surf` and the action
remains statically valid without SURF's authorisation. -/
theorem validAct_stAntoniusCountConsortium2LiteralAct :
    braneInvolves entryCountVar surfAgent ∉
      braneEval (extract stAntoniusCountConsortium2LiteralAct.payload) ∧
    (runtimeOntology braneEval).ValidAct stAntoniusCountConsortium2LiteralAct := by
  rw [validAct_runtime_iff, braneEval_apply,
    wfsEval_eq_of_le (b₁ := 8) (by decide) (by decide)]
  decide

/-! ### Reachable End-to-End Trace -/

/-- Runtime step recording a newly stated message in `s.config` and `s.views α`. -/
@[expose] def braneStateStep (s : System) (α : Agent) (m : Message) : System :=
  ⟨reconfigure s.config (.state m), updateView s.views α (m :: s.views α)⟩
/-- Runtime step forwarding message `m` into agent `α`'s local view. -/
@[expose] def braneGossipStep (s : System) (α : Agent) (m : Message) : System :=
  ⟨s.config, updateView s.views α (m :: s.views α)⟩
/-- Runtime step dropping message `m` from agent `α`'s local view. -/
@[expose] def braneForgetStep (s : System) (α : Agent) (m : Message) : System :=
  ⟨s.config, updateView s.views α ((s.views α).filter (· != m))⟩
/-- Runtime step synchronously replacing the current agreement list with `M`. -/
@[expose] def braneAgreeStep (s : System) (M : List Message) : System :=
  ⟨reconfigure s.config (.agree M), s.views⟩
/-- Runtime step enacting action `a`. -/
@[expose] def braneEnactStep (s : System) (a : Action) : System :=
  ⟨reconfigure s.config (.enact a), s.views⟩

private theorem braneStateStep_config (s : System) (α : Agent) (m : Message) :
    (braneStateStep s α m).config = reconfigure s.config (.state m) := rfl
private theorem braneGossipStep_config (s : System) (α : Agent) (m : Message) :
    (braneGossipStep s α m).config = s.config := rfl
private theorem braneForgetStep_config (s : System) (α : Agent) (m : Message) :
    (braneForgetStep s α m).config = s.config := rfl
private theorem braneAgreeStep_config (s : System) (M : List Message) :
    (braneAgreeStep s M).config = reconfigure s.config (.agree M) := rfl
private theorem braneEnactStep_config (s : System) (a : Action) :
    (braneEnactStep s a).config = reconfigure s.config (.enact a) := rfl

private theorem chain_state {s₀ s : System} (h : UpdateChain s₀ s) (α : Agent) (m : Message)
    (hm : m ∉ s.views α) (hauth : α = m.author) :
    UpdateChain s₀ (braneStateStep s α m) :=
  UpdateChain.step h (by
    change UpdateStep ⟨s.config, s.views⟩
      ⟨reconfigure s.config (.state m), updateView s.views α (m :: s.views α)⟩
    exact UpdateStep.state hm hauth)

private theorem chain_gossip {s₀ s : System} (h : UpdateChain s₀ s)
    (αSender α : Agent) (m : Message) (hm : m ∈ s.views αSender) :
    UpdateChain s₀ (braneGossipStep s α m) :=
  UpdateChain.step h (by
    change UpdateStep ⟨s.config, s.views⟩
      ⟨s.config, updateView s.views α (m :: s.views α)⟩
    exact UpdateStep.gossip hm)

private theorem chain_forget {s₀ s : System} (h : UpdateChain s₀ s) (α : Agent) (m : Message)
    (hm : m ∈ s.views α) :
    UpdateChain s₀ (braneForgetStep s α m) :=
  UpdateChain.step h (by
    change UpdateStep ⟨s.config, s.views⟩
      ⟨s.config, updateView s.views α ((s.views α).filter (· != m))⟩
    exact UpdateStep.forget hm)

private theorem chain_agree {s₀ s : System} (h : UpdateChain s₀ s) (M : List Message) :
    UpdateChain s₀ (braneAgreeStep s M) :=
  UpdateChain.step h (by
    change UpdateStep ⟨s.config, s.views⟩ ⟨reconfigure s.config (.agree M), s.views⟩
    exact UpdateStep.agree M)

private theorem chain_enact {s₀ s : System} (h : UpdateChain s₀ s) (a : Action)
    (hview : ∀ m ∈ a.payload, m ∈ s.views a.actor) :
    UpdateChain s₀ (braneEnactStep s a) :=
  UpdateChain.step h (by
    change UpdateStep ⟨s.config, s.views⟩ ⟨reconfigure s.config (.enact a), s.views⟩
    exact UpdateStep.enactActor hview)

/-- Runtime state reached immediately after St. Antonius enacts `stAntoniusCountAct`. -/
@[expose] def braneStateAfterStAntonius : System :=
  let s01 := braneStateStep initialSystem consortiumAgent consortium1Msg
  let s02 := braneGossipStep s01 stAntoniusAgent consortium1Msg
  let s03 := braneGossipStep s02 amyAgent consortium1Msg
  let s04 := braneAgreeStep s03 [consortium1Msg]
  let s05 := braneStateStep s04 stAntoniusAgent (actorMessage stAntoniusAgent)
  let s06 := braneStateStep s05 surfAgent surf1Msg
  let s07 := braneGossipStep s06 stAntoniusAgent surf1Msg
  let s08 := braneGossipStep s07 amyAgent surf1Msg
  let s09 := braneStateStep s08 amyAgent amy1Msg
  let s10 := braneGossipStep s09 stAntoniusAgent amy1Msg
  let s11 := braneStateStep s10 stAntoniusAgent stAntonius1Msg
  let s12 := braneGossipStep s11 amyAgent stAntonius1Msg
  let s13 := braneStateStep s12 danAgent dan1Msg
  let s14 := braneGossipStep s13 stAntoniusAgent dan1Msg
  let s15 := braneForgetStep s14 stAntoniusAgent dan1Msg
  let s16 := braneStateStep s15 stAntoniusAgent stAntonius2Msg
  let s17 := braneGossipStep s16 amyAgent stAntonius2Msg
  braneEnactStep s17 stAntoniusCountAct

/-- Runtime state reached immediately after Amy enacts `amyEndAct`. -/
@[expose] def braneStateAfterAmy : System :=
  let s18 := braneStateStep braneStateAfterStAntonius amyAgent (actorMessage amyAgent)
  let s19 := braneStateStep s18 amyAgent amy2Msg
  let s20 := braneStateStep s19 stAntoniusAgent stAntonius3Msg
  let s21 := braneGossipStep s20 amyAgent stAntonius3Msg
  braneEnactStep s21 amyEndAct

/-- Runtime state reached after dynamically amending agreements from `[consortium 1]` to
`[consortium 2]`. -/
@[expose] def braneStateAfterAgree2 : System :=
  let s22 := braneStateStep braneStateAfterAmy consortiumAgent consortium2Msg
  braneAgreeStep s22 [consortium2Msg]

/-- Runtime state reached after Bob enacts `bobReportAct` under `consortium 2`. -/
@[expose] def braneStateAfterBob : System :=
  let s23 := braneGossipStep braneStateAfterAgree2 bobAgent consortium2Msg
  let s24 := braneStateStep s23 bobAgent (actorMessage bobAgent)
  let s25 := braneGossipStep s24 bobAgent surf1Msg
  let s26 := braneGossipStep s25 bobAgent amy1Msg
  let s27 := braneGossipStep s26 bobAgent stAntonius1Msg
  let s28 := braneGossipStep s27 bobAgent stAntonius2Msg
  let s29 := braneStateStep s28 stAntoniusAgent stAntonius7Msg
  let s30 := braneGossipStep s29 bobAgent stAntonius7Msg
  let s31 := braneStateStep s30 surfAgent surfAuthoriseBobReportMsg
  let s32 := braneGossipStep s31 bobAgent surfAuthoriseBobReportMsg
  let s33 := braneStateStep s32 bobAgent bobReportMsg
  braneEnactStep s33 bobReportAct

/-- Runtime state reached when the administrator invokes emergency break-the-glass `agree []`. -/
@[expose] def braneStatePaused : System := braneAgreeStep braneStateAfterBob []

/-- Runtime state reached when the administrator restores `[consortium2Msg]`. -/
@[expose] def braneStateRestored : System := braneAgreeStep braneStatePaused [consortium2Msg]

/-- Multi-step transition chain from `initialSystem` to `braneStateAfterStAntonius`. -/
theorem updateChain_init_to_stAntonius :
    UpdateChain initialSystem braneStateAfterStAntonius := by
  let s01 := braneStateStep initialSystem consortiumAgent consortium1Msg
  let s02 := braneGossipStep s01 stAntoniusAgent consortium1Msg
  let s03 := braneGossipStep s02 amyAgent consortium1Msg
  let s04 := braneAgreeStep s03 [consortium1Msg]
  let s05 := braneStateStep s04 stAntoniusAgent (actorMessage stAntoniusAgent)
  let s06 := braneStateStep s05 surfAgent surf1Msg
  let s07 := braneGossipStep s06 stAntoniusAgent surf1Msg
  let s08 := braneGossipStep s07 amyAgent surf1Msg
  let s09 := braneStateStep s08 amyAgent amy1Msg
  let s10 := braneGossipStep s09 stAntoniusAgent amy1Msg
  let s11 := braneStateStep s10 stAntoniusAgent stAntonius1Msg
  let s12 := braneGossipStep s11 amyAgent stAntonius1Msg
  let s13 := braneStateStep s12 danAgent dan1Msg
  let s14 := braneGossipStep s13 stAntoniusAgent dan1Msg
  let s15 := braneForgetStep s14 stAntoniusAgent dan1Msg
  let s16 := braneStateStep s15 stAntoniusAgent stAntonius2Msg
  let s17 := braneGossipStep s16 amyAgent stAntonius2Msg
  have h01 := chain_state (UpdateChain.refl initialSystem) consortiumAgent consortium1Msg
    (by decide) rfl
  have h02 := chain_gossip h01 consortiumAgent stAntoniusAgent consortium1Msg (by decide)
  have h03 := chain_gossip h02 consortiumAgent amyAgent consortium1Msg (by decide)
  have h04 := chain_agree h03 [consortium1Msg]
  have h05 := chain_state h04 stAntoniusAgent (actorMessage stAntoniusAgent) (by decide) rfl
  have h06 := chain_state h05 surfAgent surf1Msg (by decide) rfl
  have h07 := chain_gossip h06 surfAgent stAntoniusAgent surf1Msg (by decide)
  have h08 := chain_gossip h07 surfAgent amyAgent surf1Msg (by decide)
  have h09 := chain_state h08 amyAgent amy1Msg (by decide) rfl
  have h10 := chain_gossip h09 amyAgent stAntoniusAgent amy1Msg (by decide)
  have h11 := chain_state h10 stAntoniusAgent stAntonius1Msg (by decide) rfl
  have h12 := chain_gossip h11 stAntoniusAgent amyAgent stAntonius1Msg (by decide)
  have h13 := chain_state h12 danAgent dan1Msg (by decide) rfl
  have h14 := chain_gossip h13 danAgent stAntoniusAgent dan1Msg (by decide)
  have h15 := chain_forget h14 stAntoniusAgent dan1Msg (by decide)
  have h16 := chain_state h15 stAntoniusAgent stAntonius2Msg (by decide) rfl
  have h17 := chain_gossip h16 stAntoniusAgent amyAgent stAntonius2Msg (by decide)
  refine chain_enact h17 stAntoniusCountAct fun m hm ↦ ?_
  rw [Action.mem_payload_iff] at hm
  rcases hm with rfl | rfl | hmExtra
  · decide
  · decide
  · simp only [stAntoniusCountAct, List.mem_cons, List.not_mem_nil, or_false] at hmExtra
    rcases hmExtra with rfl | rfl | rfl | rfl <;> decide

/-- Multi-step transition chain from `braneStateAfterStAntonius` to `braneStateAfterAmy`. -/
theorem updateChain_stAntonius_to_amy :
    UpdateChain braneStateAfterStAntonius braneStateAfterAmy := by
  let s18 := braneStateStep braneStateAfterStAntonius amyAgent (actorMessage amyAgent)
  let s19 := braneStateStep s18 amyAgent amy2Msg
  let s20 := braneStateStep s19 stAntoniusAgent stAntonius3Msg
  let s21 := braneGossipStep s20 amyAgent stAntonius3Msg
  have h18 := chain_state (UpdateChain.refl braneStateAfterStAntonius) amyAgent
    (actorMessage amyAgent) (by decide) rfl
  have h19 := chain_state h18 amyAgent amy2Msg (by decide) rfl
  have h20 := chain_state h19 stAntoniusAgent stAntonius3Msg (by decide) rfl
  have h21 := chain_gossip h20 stAntoniusAgent amyAgent stAntonius3Msg (by decide)
  refine chain_enact h21 amyEndAct fun m hm ↦ ?_
  rw [Action.mem_payload_iff] at hm
  rcases hm with rfl | rfl | hmExtra
  · decide
  · decide
  · simp only [amyEndAct, List.mem_cons, List.not_mem_nil, or_false] at hmExtra
    rcases hmExtra with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Multi-step transition chain from `braneStateAfterAmy` to `braneStateAfterAgree2`. -/
theorem updateChain_amy_to_agree2 :
    UpdateChain braneStateAfterAmy braneStateAfterAgree2 := by
  let s22 := braneStateStep braneStateAfterAmy consortiumAgent consortium2Msg
  have h22 := chain_state (UpdateChain.refl braneStateAfterAmy) consortiumAgent consortium2Msg
    (by decide) rfl
  exact chain_agree h22 [consortium2Msg]

/-- Multi-step transition chain from `braneStateAfterAgree2` to `braneStateAfterBob`. -/
theorem updateChain_agree2_to_bob :
    UpdateChain braneStateAfterAgree2 braneStateAfterBob := by
  have h23 := chain_gossip (UpdateChain.refl braneStateAfterAgree2) consortiumAgent bobAgent
    consortium2Msg (by decide)
  have h24 := chain_state h23 bobAgent (actorMessage bobAgent) (by decide) rfl
  have h25 := chain_gossip h24 surfAgent bobAgent surf1Msg (by decide)
  have h26 := chain_gossip h25 amyAgent bobAgent amy1Msg (by decide)
  have h27 := chain_gossip h26 stAntoniusAgent bobAgent stAntonius1Msg (by decide)
  have h28 := chain_gossip h27 stAntoniusAgent bobAgent stAntonius2Msg (by decide)
  have h29 := chain_state h28 stAntoniusAgent stAntonius7Msg (by decide) rfl
  have h30 := chain_gossip h29 stAntoniusAgent bobAgent stAntonius7Msg (by decide)
  have h31 := chain_state h30 surfAgent surfAuthoriseBobReportMsg (by decide) rfl
  have h32 := chain_gossip h31 surfAgent bobAgent surfAuthoriseBobReportMsg (by decide)
  have h33 := chain_state h32 bobAgent bobReportMsg (by decide) rfl
  refine chain_enact h33 bobReportAct fun m hm ↦ ?_
  rw [Action.mem_payload_iff] at hm
  rcases hm with rfl | rfl | hmExtra
  · decide
  · decide
  · simp only [bobReportAct, List.mem_cons, List.not_mem_nil, or_false] at hmExtra
    rcases hmExtra with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Single-step emergency pause transition from `braneStateAfterBob` to `braneStatePaused`. -/
theorem updateChain_bob_to_paused :
    UpdateChain braneStateAfterBob braneStatePaused :=
  chain_agree (UpdateChain.refl braneStateAfterBob) []

/-- Single-step agreement restoration transition from `braneStatePaused` to
`braneStateRestored`. -/
theorem updateChain_paused_to_restored :
    UpdateChain braneStatePaused braneStateRestored :=
  chain_agree (UpdateChain.refl braneStatePaused) [consortium2Msg]

/-- `stAntoniusCountAct` is enacted in `braneStateAfterStAntonius`. -/
theorem enacted_stAntoniusCountAct_afterStAntonius :
    stAntoniusCountAct ∈ (runtimeOntology braneEval).enacted braneStateAfterStAntonius.config := by
  rw [mem_runtimeOntology_enacted_iff]
  simp only [braneStateAfterStAntonius, braneEnactStep_config, reconfigure_enact]
  exact Set.mem_insert stAntoniusCountAct _

/-- `consortium1Msg` is agreed in `braneStateAfterStAntonius.config`. -/
theorem agreed_consortium1_afterStAntonius :
    braneStateAfterStAntonius.config.Agreed consortium1Msg := by
  rw [Config.agreed_iff]
  simp only [braneStateAfterStAntonius, braneEnactStep_config, braneGossipStep_config,
    braneForgetStep_config, braneStateStep_config, braneAgreeStep_config,
    reconfigure_enact, reconfigure_state, reconfigure_agree]
  exact List.mem_singleton.mpr rfl

/-- `stAntoniusCountAct` is permitted in `braneStateAfterStAntonius.config`. -/
theorem permitted_stAntoniusCountAct_afterStAntonius :
    (runtimeOntology braneEval).Permitted braneStateAfterStAntonius.config stAntoniusCountAct :=
  (runtimePermitted_iff_of_enacted braneEval enacted_stAntoniusCountAct_afterStAntonius).mpr
    ⟨slickValid_extract_stAntoniusCountAct, agreed_consortium1_afterStAntonius⟩

/-- Computable decision operator `runtimeDecPermitted` accepts `stAntoniusCountAct` in
`braneStateAfterStAntonius`. -/
theorem runtimeDecPermitted_stAntoniusCountAct :
    @decide ((runtimeOntology braneEval).Permitted braneStateAfterStAntonius.config
      stAntoniusCountAct) (runtimeDecPermitted braneEval braneStateAfterStAntonius.config
        stAntoniusCountAct enacted_stAntoniusCountAct_afterStAntonius) = true :=
  (decide_runtimeDecPermitted_eq_true_iff braneEval braneStateAfterStAntonius.config
    stAntoniusCountAct enacted_stAntoniusCountAct_afterStAntonius).mpr
    permitted_stAntoniusCountAct_afterStAntonius

/-- `runtimeDecPermitted` evaluates to `.isTrue` for `stAntoniusCountAct` in
`braneStateAfterStAntonius`. -/
theorem runtimeDecPermitted_stAntoniusCountAct_isTrue :
    ∃ hp, runtimeDecPermitted braneEval braneStateAfterStAntonius.config
      stAntoniusCountAct enacted_stAntoniusCountAct_afterStAntonius = .isTrue hp := by
  match h : runtimeDecPermitted braneEval braneStateAfterStAntonius.config
      stAntoniusCountAct enacted_stAntoniusCountAct_afterStAntonius with
  | .isFalse hnp => exact absurd permitted_stAntoniusCountAct_afterStAntonius hnp
  | .isTrue hp => exact ⟨hp, rfl⟩

/-- `amyEndAct` is enacted in `braneStateAfterAmy`. -/
theorem enacted_amyEndAct_afterAmy :
    amyEndAct ∈ (runtimeOntology braneEval).enacted braneStateAfterAmy.config := by
  rw [mem_runtimeOntology_enacted_iff]
  simp only [braneStateAfterAmy, braneEnactStep_config, reconfigure_enact]
  exact Set.mem_insert amyEndAct _

/-- `consortium1Msg` remains agreed in `braneStateAfterAmy.config`. -/
theorem agreed_consortium1_afterAmy :
    braneStateAfterAmy.config.Agreed consortium1Msg := by
  rw [Config.agreed_iff]
  simp only [braneStateAfterAmy, braneStateAfterStAntonius, braneEnactStep_config,
    braneGossipStep_config, braneForgetStep_config, braneStateStep_config, braneAgreeStep_config,
    reconfigure_enact, reconfigure_state, reconfigure_agree]
  exact List.mem_singleton.mpr rfl

/-- `amyEndAct` is permitted in `braneStateAfterAmy.config`. -/
theorem permitted_amyEndAct_afterAmy :
    (runtimeOntology braneEval).Permitted braneStateAfterAmy.config amyEndAct :=
  (runtimePermitted_iff_of_enacted braneEval enacted_amyEndAct_afterAmy).mpr
    ⟨slickValid_extract_amyEndAct, agreed_consortium1_afterAmy⟩

/-- `braneStateAfterAmy.config` and `amyEndAct` justify Amy reading `num-patients`, and that
effect becomes an `EnactedEffect` in `braneStateAfterAmy.config`. -/
theorem justifies_and_enactedEffect_amyEndAct :
    (runtimeOntology braneEval).Justifies braneStateAfterAmy.config amyEndAct
      (amyAgent, braneReads amyAgent numPatientsVar) ∧
    (runtimeOntology braneEval).EnactedEffect braneStateAfterAmy.config
      (amyAgent, braneReads amyAgent numPatientsVar) := by
  have hj : (runtimeOntology braneEval).Justifies braneStateAfterAmy.config amyEndAct
      (amyAgent, braneReads amyAgent numPatientsVar) :=
    (runtimeOntology braneEval).justifies_of_effectOf_of_permitted
      ((effectOf_amyEndAct_iff _).mpr rfl) permitted_amyEndAct_afterAmy
  exact ⟨hj, (runtimeOntology braneEval).enactedEffect_of_enacted_of_justifies
    enacted_amyEndAct_afterAmy hj⟩

/-- After amending agreements to `[consortium2Msg]`, prior actions based on `consortium1Msg` are
now prohibited in `braneStateAfterAgree2.config` because their basis is no longer agreed. -/
theorem prohibited_amyEndAct_afterAgree2 :
    (runtimeOntology braneEval).Prohibited braneStateAfterAgree2.config amyEndAct := by
  apply (runtimeOntology braneEval).prohibited_of_not_based
  rw [based_runtime_iff]
  rintro ⟨_, hMem⟩
  simp only [braneStateAfterAgree2, braneAgreeStep_config, reconfigure_agree] at hMem
  rw [List.mem_singleton] at hMem
  have hDiff : consortium1Msg ≠ consortium2Msg := by decide
  exact hDiff hMem

/-- `bobReportAct` is enacted in `braneStateAfterBob`. -/
theorem enacted_bobReportAct_afterBob :
    bobReportAct ∈ (runtimeOntology braneEval).enacted braneStateAfterBob.config := by
  rw [mem_runtimeOntology_enacted_iff]
  simp only [braneStateAfterBob, braneEnactStep_config, reconfigure_enact]
  exact Set.mem_insert bobReportAct _

/-- `consortium2Msg` is agreed in `braneStateAfterBob.config`. -/
theorem agreed_consortium2_afterBob :
    braneStateAfterBob.config.Agreed consortium2Msg := by
  rw [Config.agreed_iff]
  simp only [braneStateAfterBob, braneStateAfterAgree2, braneEnactStep_config,
    braneGossipStep_config, braneStateStep_config, braneAgreeStep_config,
    reconfigure_enact, reconfigure_state, reconfigure_agree]
  exact List.mem_singleton.mpr rfl

/-- `bobReportAct` is permitted in `braneStateAfterBob.config` under `consortium 2` without any
authorisation from St. Antonius. -/
theorem permitted_bobReportAct_afterBob :
    (runtimeOntology braneEval).Permitted braneStateAfterBob.config bobReportAct :=
  (runtimePermitted_iff_of_enacted braneEval enacted_bobReportAct_afterBob).mpr
    ⟨by
      apply slickValid_wfsEval_of_not_mem
      change errorFact ∉ braneEval (extract bobReportAct.payload)
      rw [wfsEval_extract_bobReportAct_eq]
      decide,
     agreed_consortium2_afterBob⟩

/-- During the emergency break-the-glass pause (`agree []`), every action is prohibited in
`braneStatePaused.config`. -/
theorem prohibited_all_actions_when_paused (a : Action) :
    (runtimeOntology braneEval).Prohibited braneStatePaused.config a :=
  (runtimeOntology braneEval).prohibited_of_agreed_eq_empty
    (by
      apply agreed_runtime_eq_empty_of_agreedList_nil
      simp only [braneStatePaused, braneAgreeStep_config, reconfigure_agree])
    a

/-- Restoring agreements to `[consortium2Msg]` restores permission of `bobReportAct` in
`braneStateRestored.config` by `Ontology.prospection`. -/
theorem permitted_bobReportAct_when_restored :
    (runtimeOntology braneEval).Permitted braneStateRestored.config bobReportAct := by
  have hGrow : (runtimeOntology braneEval).Growing braneStateAfterBob.config
      braneStateRestored.config :=
    updates_grow braneEval braneStateAfterBob.config braneStateRestored.config
      braneStateAfterBob.views braneStateRestored.views
      (updateChain_bob_to_paused.trans updateChain_paused_to_restored)
  have hBased : (runtimeOntology braneEval).Based braneStateRestored.config bobReportAct := by
    rw [based_runtime_iff]
    refine ⟨Action.basis_mem_payload bobReportAct, ?_⟩
    simp only [braneStateRestored, braneAgreeStep_config, reconfigure_agree]
    exact List.mem_singleton.mpr rfl
  exact (runtimeOntology braneEval).prospection braneStateAfterBob.config
    braneStateRestored.config bobReportAct ⟨hGrow, permitted_bobReportAct_afterBob, hBased⟩

/-- Comprehensive end-to-end theorem over `runtimeOntology braneEval`: exhibits the full reachable
Brane execution trace from `initialSystem` through Scenario 1, dynamic agreement amendment, Bob's
downstream workflow with insensitivity opt-out, emergency pause, and agreement restoration, jointly
verifying view accuracy, configuration growth, computable permission decisions, effect
justification, persistence of all enacted effects, universal prohibition under emergency pause,
and prospection upon restoration. -/
theorem brane_end_to_end_trace_nonvacuous :
    UpdateChain initialSystem braneStateAfterStAntonius ∧
    UpdateChain braneStateAfterStAntonius braneStateAfterAmy ∧
    UpdateChain braneStateAfterAmy braneStateAfterAgree2 ∧
    UpdateChain braneStateAfterAgree2 braneStateAfterBob ∧
    UpdateChain braneStateAfterBob braneStatePaused ∧
    UpdateChain braneStatePaused braneStateRestored ∧
    Accurate braneStateAfterStAntonius ∧
    Accurate braneStateAfterAmy ∧
    Accurate braneStateAfterAgree2 ∧
    Accurate braneStateAfterBob ∧
    Accurate braneStatePaused ∧
    Accurate braneStateRestored ∧
    (runtimeOntology braneEval).Growing initialSystem.config braneStateRestored.config ∧
    (runtimeOntology braneEval).Permitted braneStateAfterStAntonius.config stAntoniusCountAct ∧
    (runtimeOntology braneEval).Permitted braneStateAfterAmy.config amyEndAct ∧
    (runtimeOntology braneEval).Justifies braneStateAfterAmy.config amyEndAct
      (amyAgent, braneReads amyAgent numPatientsVar) ∧
    (runtimeOntology braneEval).Prohibited braneStateAfterAgree2.config amyEndAct ∧
    (runtimeOntology braneEval).Permitted braneStateAfterBob.config bobReportAct ∧
    (∀ a : Action, (runtimeOntology braneEval).Prohibited braneStatePaused.config a) ∧
    (runtimeOntology braneEval).Permitted braneStateRestored.config bobReportAct ∧
    (runtimeOntology braneEval).EnactedEffect braneStateRestored.config
      (stAntoniusAgent, braneReads stAntoniusAgent entryCountVar) ∧
    (runtimeOntology braneEval).EnactedEffect braneStateRestored.config
      (stAntoniusAgent, braneReads stAntoniusAgent patientsVar) ∧
    (runtimeOntology braneEval).EnactedEffect braneStateRestored.config
      (stAntoniusAgent, braneWrites stAntoniusAgent numPatientsVar) ∧
    (runtimeOntology braneEval).EnactedEffect braneStateRestored.config
      (stAntoniusAgent, braneWrites stAntoniusAgent patientsVar) ∧
    (runtimeOntology braneEval).EnactedEffect braneStateRestored.config
      (amyAgent, braneReads amyAgent numPatientsVar) ∧
    (runtimeOntology braneEval).EnactedEffect braneStateRestored.config
      (bobAgent, braneReads bobAgent numPatientsVar) := by
  have c1 := updateChain_init_to_stAntonius
  have c2 := updateChain_stAntonius_to_amy
  have c3 := updateChain_amy_to_agree2
  have c4 := updateChain_agree2_to_bob
  have c5 := updateChain_bob_to_paused
  have c6 := updateChain_paused_to_restored
  have rAmy : UpdateChain initialSystem braneStateAfterAmy := c1.trans c2
  have rAgree2 : UpdateChain initialSystem braneStateAfterAgree2 := rAmy.trans c3
  have rBob : UpdateChain initialSystem braneStateAfterBob := rAgree2.trans c4
  have rPaused : UpdateChain initialSystem braneStatePaused := rBob.trans c5
  have rRestored : UpdateChain initialSystem braneStateRestored := rPaused.trans c6
  have gStToRestored :
      (runtimeOntology braneEval).Growing braneStateAfterStAntonius.config
        braneStateRestored.config :=
    updates_grow braneEval _ _ _ _ (c2.trans (c3.trans (c4.trans (c5.trans c6))))
  have gAmyToRestored :
      (runtimeOntology braneEval).Growing braneStateAfterAmy.config
        braneStateRestored.config :=
    updates_grow braneEval _ _ _ _ (c3.trans (c4.trans (c5.trans c6)))
  have gBobToRestored :
      (runtimeOntology braneEval).Growing braneStateAfterBob.config
        braneStateRestored.config :=
    updates_grow braneEval _ _ _ _ (c5.trans c6)
  have hStEff : ∀ e, (runtimeOntology braneEval).EffectOf stAntoniusCountAct e →
      (runtimeOntology braneEval).EnactedEffect braneStateRestored.config e := fun e he ↦
    (runtimeOntology braneEval).enactedEffect_of_growing
      ((runtimeOntology braneEval).enactedEffect_of_enacted_of_effectOf
        enacted_stAntoniusCountAct_afterStAntonius he)
      gStToRestored
  have hBobEff : (runtimeOntology braneEval).EnactedEffect braneStateRestored.config
      (bobAgent, braneReads bobAgent numPatientsVar) :=
    (runtimeOntology braneEval).enactedEffect_of_growing
      ((runtimeOntology braneEval).enactedEffect_of_enacted_of_effectOf
        enacted_bobReportAct_afterBob ((effectOf_bobReportAct_iff _).mpr rfl))
      gBobToRestored
  refine ⟨c1, c2, c3, c4, c5, c6,
    reachable_implies_accurate _ c1,
    reachable_implies_accurate _ rAmy,
    reachable_implies_accurate _ rAgree2,
    reachable_implies_accurate _ rBob,
    reachable_implies_accurate _ rPaused,
    reachable_implies_accurate _ rRestored,
    updates_grow braneEval _ _ _ _ rRestored,
    permitted_stAntoniusCountAct_afterStAntonius,
    permitted_amyEndAct_afterAmy,
    justifies_and_enactedEffect_amyEndAct.1,
    prohibited_amyEndAct_afterAgree2,
    permitted_bobReportAct_afterBob,
    prohibited_all_actions_when_paused,
    permitted_bobReportAct_when_restored,
    hStEff _ ((effectOf_stAntoniusCountAct_iff _).mpr (.inl rfl)),
    hStEff _ ((effectOf_stAntoniusCountAct_iff _).mpr (.inr (.inl rfl))),
    hStEff _ ((effectOf_stAntoniusCountAct_iff _).mpr (.inr (.inr (.inl rfl)))),
    hStEff _ ((effectOf_stAntoniusCountAct_iff _).mpr (.inr (.inr (.inr rfl)))),
    (runtimeOntology braneEval).enactedEffect_of_growing
      justifies_and_enactedEffect_amyEndAct.2 gAmyToRestored,
    hBobEff⟩

end Papers.arxiv_2502_00138
