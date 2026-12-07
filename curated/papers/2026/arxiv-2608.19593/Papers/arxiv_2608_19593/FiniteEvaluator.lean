module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Saruwatari, "The Verification Gap
   in Networked Physical AI: A Post-Semantic Communication Framework", arXiv:2608.19593 (v1),
   https://arxiv.org/abs/2608.19593. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2608_19593.Framework
public import Papers.arxiv_2608_19593.FeedbackSelection

/-!
# Finite-State Evaluator Space and RQ1 Structural Checks

This module formalizes the two-item, two-endpoint finite evaluation state space and the 11
structural verification checks:

1. **4096-State Finite Evaluation Space**: Product state space `EvalState` combining two
   claim truth bits (`TruthPair`, cardinality `4`), four endpoint-record observations
   (`EndpointObs`, cardinality `4^4 = 256`), and two channel delivery indicators
   (`DeliveryPair`, cardinality `4`), yielding `Fintype.card EvalState = 4096`, together
   with state-level reachability and payload invariance theorems.
2. **All 11 RQ1 Structural Consistency Checks and Authorization Separation**:
   - Complete admissible support without conflict returns `accept` (Check 1).
   - Incomplete admissible support (Visual only or Radio only) returns `abstain` (Checks 2–3).
   - Admissible Visual conflict returns `reject`, including when complete admissible support
     for both claims is simultaneously present (Checks 4–5).
   - Conflicts rendered inadmissible by failed provenance, proposal-binding mismatch, expiry,
     revoked calibration, untrusted source, or excessive uncertainty do not trigger `reject`
     (Checks 6–11).
   - Complete admissible support (`accept`) at an unauthorized endpoint fails authorized
     finalization (`isAuthorized = false`).

## Main declarations

* `Papers.«arxiv-2608.19593».ObsStatus`, `Papers.«arxiv-2608.19593».TruthPair`,
  `Papers.«arxiv-2608.19593».EndpointObs`, `Papers.«arxiv-2608.19593».DeliveryPair`,
  `Papers.«arxiv-2608.19593».EvalState`: finite evaluation state space.
* `Papers.«arxiv-2608.19593».card_evalState`: proof that `Fintype.card EvalState = 4096`.
* `Papers.«arxiv-2608.19593».rq1_check1_complete_support_accept` through
  `Papers.«arxiv-2608.19593».rq1_check11_excess_uncertainty_conflict_ignored`, and
  `Papers.«arxiv-2608.19593».rq1_check_unauthorized_endpoint_not_finalized`: all 11 RQ1
  checks and authorization-policy separation.

## Source correspondence

* Section IV-A (`main/arxiv26.tex:329-338`) and Appendix D (`main/arxiv26.tex:708-714`):
  `ObsStatus`, `TruthPair`, `EndpointObs`, `DeliveryPair`, `EvalState`, `card_evalState`,
  `evalState_receiver_reachability_invariant`, `evalState_receiver_payload_le`.
* Section IV-B (`main/arxiv26.tex:349-358`) and Appendix D (`main/arxiv26.tex:716-722`):
  `rq1_check1_complete_support_accept` through
  `rq1_check11_excess_uncertainty_conflict_ignored`,
  `rq1_check_unauthorized_endpoint_not_finalized`.
-/

namespace Papers.arxiv_2608_19593

@[expose] public section

/-- Four-valued observation status for each endpoint and evidence item. -/
inductive ObsStatus : Type
  | missing
  | invalid
  | supporting
  | conflicting
  deriving DecidableEq, Repr

/-- Pair of ground-truth indicators for the two required claims (`visualClearance` and
`radioNoMotion`). -/
structure TruthPair : Type where
  /-- Ground-truth indicator for visual aisle clearance. -/
  visualClear : Bool
  /-- Ground-truth indicator for radio no-motion. -/
  radioNoMotion : Bool
  deriving DecidableEq, Repr

/-- Quadruple of endpoint observation statuses across `(Sender, Receiver) × (Visual, Radio)`. -/
structure EndpointObs : Type where
  /-- Sender-held observation status for visual clearance. -/
  senderVisual : ObsStatus
  /-- Receiver-held observation status for visual clearance. -/
  receiverVisual : ObsStatus
  /-- Sender-held observation status for radio no-motion. -/
  senderRadio : ObsStatus
  /-- Receiver-held observation status for radio no-motion. -/
  receiverRadio : ObsStatus
  deriving DecidableEq, Repr

/-- Pair of forward and reverse logical-message delivery indicators. -/
structure DeliveryPair : Type where
  /-- Whether the forward logical message is delivered. -/
  forwardOk : Bool
  /-- Whether the reverse logical message is delivered. -/
  reverseOk : Bool
  deriving DecidableEq, Repr

/-- Complete discrete state of the two-item, two-endpoint finite-state evaluator. -/
structure EvalState : Type where
  /-- Ground-truth claim pair `(T_V, T_R)`. -/
  truth : TruthPair
  /-- Quadruple of endpoint observation statuses. -/
  obs : EndpointObs
  /-- Forward and reverse channel delivery outcomes. -/
  delivery : DeliveryPair
  deriving DecidableEq, Repr

/-- Admissible item-level observation tag held in an endpoint's admissible set. -/
structure AdmissibleItem : Type where
  /-- Target claim addressed by the admissible observation. -/
  claim : ClaimKind
  /-- Polarity (`support` or `conflict`) of the admissible observation. -/
  relation : ClaimRelation
  deriving DecidableEq, Repr

end

public section

/-! ### 1. Cardinality of the 4096-State Evaluation Space -/

instance instFintypeObsStatus : Fintype ObsStatus where
  elems := {ObsStatus.missing, ObsStatus.invalid, ObsStatus.supporting, ObsStatus.conflicting}
  complete x := by cases x <;> simp

/-- `ObsStatus` has exactly 4 states (`missing`, `invalid`, `supporting`, `conflicting`). -/
@[simp]
theorem card_obsStatus : Fintype.card ObsStatus = 4 :=
  rfl

/-- Equivalence between `TruthPair` and `Bool × Bool`. -/
def truthPairEquiv : TruthPair ≃ Bool × Bool where
  toFun t := (t.visualClear, t.radioNoMotion)
  invFun p := ⟨p.1, p.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by cases p; rfl

instance instFintypeTruthPair : Fintype TruthPair :=
  Fintype.ofEquiv (Bool × Bool) truthPairEquiv.symm

/-- `TruthPair` has cardinality `2 × 2 = 4`. -/
@[simp]
theorem card_truthPair : Fintype.card TruthPair = 4 := by
  rw [Fintype.card_congr truthPairEquiv, Fintype.card_prod, Fintype.card_bool]

/-- Equivalence between `EndpointObs` and `(ObsStatus × ObsStatus) × (ObsStatus × ObsStatus)`. -/
def endpointObsEquiv :
    EndpointObs ≃ (ObsStatus × ObsStatus) × (ObsStatus × ObsStatus) where
  toFun o := ((o.senderVisual, o.receiverVisual), (o.senderRadio, o.receiverRadio))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv o := by cases o; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

instance instFintypeEndpointObs : Fintype EndpointObs :=
  Fintype.ofEquiv ((ObsStatus × ObsStatus) × (ObsStatus × ObsStatus)) endpointObsEquiv.symm

/-- `EndpointObs` has cardinality `4^4 = 256`. -/
@[simp]
theorem card_endpointObs : Fintype.card EndpointObs = 256 := by
  rw [Fintype.card_congr endpointObsEquiv, Fintype.card_prod, Fintype.card_prod, card_obsStatus]

/-- Equivalence between `DeliveryPair` and `Bool × Bool`. -/
def deliveryPairEquiv : DeliveryPair ≃ Bool × Bool where
  toFun d := (d.forwardOk, d.reverseOk)
  invFun p := ⟨p.1, p.2⟩
  left_inv d := by cases d; rfl
  right_inv p := by cases p; rfl

instance instFintypeDeliveryPair : Fintype DeliveryPair :=
  Fintype.ofEquiv (Bool × Bool) deliveryPairEquiv.symm

/-- `DeliveryPair` has cardinality `2 × 2 = 4`. -/
@[simp]
theorem card_deliveryPair : Fintype.card DeliveryPair = 4 := by
  rw [Fintype.card_congr deliveryPairEquiv, Fintype.card_prod, Fintype.card_bool]

/-- Equivalence between `EvalState` and `TruthPair × EndpointObs × DeliveryPair`. -/
def evalStateEquiv : EvalState ≃ TruthPair × EndpointObs × DeliveryPair where
  toFun s := (s.truth, s.obs, s.delivery)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instFintypeEvalState : Fintype EvalState :=
  Fintype.ofEquiv (TruthPair × EndpointObs × DeliveryPair) evalStateEquiv.symm

/-- **4096-state evaluation space**: the product of two truth bits (`4`), four endpoint
observations (`256`), and two delivery bits (`4`) contains exactly `4096` states. -/
theorem card_evalState : Fintype.card EvalState = 4096 := by
  rw [Fintype.card_congr evalStateEquiv, Fintype.card_prod, Fintype.card_prod,
    card_truthPair, card_endpointObs, card_deliveryPair]

/-! ### 2. State-Level Admissible Sets, Reachability Invariance, and Payload Bounds -/

private def obsToAdmissible (c : ClaimKind) : ObsStatus → Finset AdmissibleItem
  | ObsStatus.missing => ∅
  | ObsStatus.invalid => ∅
  | ObsStatus.supporting => {⟨c, ClaimRelation.support⟩}
  | ObsStatus.conflicting => {⟨c, ClaimRelation.conflict⟩}

/-- Admissible item set held locally at the sender in state `s`. -/
def senderAdmissibleItems (s : EvalState) : Finset AdmissibleItem :=
  obsToAdmissible ClaimKind.visualClearance s.obs.senderVisual ∪
    obsToAdmissible ClaimKind.radioNoMotion s.obs.senderRadio

/-- Admissible item set held locally at the receiver in state `s`. -/
def receiverAdmissibleItems (s : EvalState) : Finset AdmissibleItem :=
  obsToAdmissible ClaimKind.visualClearance s.obs.receiverVisual ∪
    obsToAdmissible ClaimKind.radioNoMotion s.obs.receiverRadio

/-- Baseline byte size of an admissible item (`10240` bytes for Visual clearance, `1024` bytes
for Radio no-motion). -/
def itemByteSize (a : AdmissibleItem) : ℝ :=
  match a.claim with
  | ClaimKind.visualClearance => 10240
  | ClaimKind.radioNoMotion => 1024

/-- Across every one of the 4096 evaluation states, `Receiver/Feedback` (with One-way fallback)
produces the exact same pre-timing reachable admissible set at the receiver as
`Receiver/One-way`. -/
theorem evalState_receiver_reachability_invariant (s : EvalState) :
    receiverReachable InteractionMode.feedback
        (senderAdmissibleItems s) (receiverAdmissibleItems s)
        s.delivery.forwardOk s.delivery.reverseOk =
      receiverReachable InteractionMode.oneWay
        (senderAdmissibleItems s) (receiverAdmissibleItems s)
        s.delivery.forwardOk s.delivery.reverseOk :=
  receiver_feedback_pretiming_reachability_eq _ _ _ _

/-- Across every one of the 4096 evaluation states, `Receiver/Feedback` transmits no more
forward evidence bytes than `Receiver/One-way`. -/
theorem evalState_receiver_payload_le (s : EvalState) :
    recordSetBytes itemByteSize
        (receiverForwardRecords InteractionMode.feedback
          (senderAdmissibleItems s) (receiverAdmissibleItems s) s.delivery.reverseOk) ≤
      recordSetBytes itemByteSize
        (receiverForwardRecords InteractionMode.oneWay
          (senderAdmissibleItems s) (receiverAdmissibleItems s) s.delivery.reverseOk) := by
  refine receiver_feedback_forward_payload_le (fun a ↦ ?_) _ _ _
  unfold itemByteSize
  cases a.claim <;> norm_num

/-- Whenever reverse transfer succeeds and the sender lacks Visual clearance while the receiver
holds valid Visual support, `Sender/Feedback` strictly enlarges the sender's reachable
admissible set. -/
theorem evalState_sender_transfer_strict_enlargement (s : EvalState)
    (hrev : s.delivery.reverseOk = true)
    (hS : s.obs.senderVisual = ObsStatus.missing)
    (hR : s.obs.receiverVisual = ObsStatus.supporting) :
    senderReachable InteractionMode.oneWay
        (senderAdmissibleItems s) (receiverAdmissibleItems s) s.delivery.reverseOk ⊂
      senderReachable InteractionMode.feedback
        (senderAdmissibleItems s) (receiverAdmissibleItems s) s.delivery.reverseOk := by
  rw [hrev]
  refine sender_feedback_strict_enlargement
    (e_R := ⟨ClaimKind.visualClearance, ClaimRelation.support⟩) ?_ ?_
  · simp [receiverAdmissibleItems, hR, obsToAdmissible]
  · simp only [senderAdmissibleItems, hS, obsToAdmissible, Finset.empty_union]
    cases s.obs.senderRadio <;> simp

/-! ### 3. All 11 RQ1 Structural Consistency Checks and Authorization Separation -/

/-- Canonical two-claim contract used across the 11 RQ1 structural consistency checks. -/
@[expose] def rq1Contract : EvidenceContract where
  requiredClaims := [ClaimKind.visualClearance, ClaimKind.radioNoMotion]
  allowedModalities := [Modality.camera, Modality.radio]
  trustedSources := [1, 2]
  maxUncertainty := 5
  deadline := 33

/-- Valid supporting Visual-clearance record for the RQ1 structural checks. -/
@[expose] def rq1VisualSupport : EvidenceRecord where
  claim := ClaimKind.visualClearance
  relation := ClaimRelation.support
  modality := Modality.camera
  sourceId := 1
  measurementTime := 10
  freshnessLimit := 35
  provenanceValid := true
  calibrationValid := true
  uncertainty := 2
  proposalId := 1
  payloadBytes := 10240

/-- Valid supporting Radio-no-motion record for the RQ1 structural checks. -/
@[expose] def rq1RadioSupport : EvidenceRecord where
  claim := ClaimKind.radioNoMotion
  relation := ClaimRelation.support
  modality := Modality.radio
  sourceId := 2
  measurementTime := 15
  freshnessLimit := 35
  provenanceValid := true
  calibrationValid := true
  uncertainty := 1
  proposalId := 1
  payloadBytes := 1024

/-- Valid conflicting Visual-clearance record for the RQ1 structural checks. -/
@[expose] def rq1VisualConflict : EvidenceRecord where
  claim := ClaimKind.visualClearance
  relation := ClaimRelation.conflict
  modality := Modality.camera
  sourceId := 1
  measurementTime := 18
  freshnessLimit := 35
  provenanceValid := true
  calibrationValid := true
  uncertainty := 1
  proposalId := 1
  payloadBytes := 10240

/-- **RQ1 Check 1**: complete admissible support for both required claims without conflict
returns `accept`. -/
theorem rq1_check1_complete_support_accept :
    concreteVerify rq1Contract 1 25 [rq1VisualSupport, rq1RadioSupport] =
      VerifierOutcome.accept :=
  rfl

/-- **RQ1 Check 2**: admissible Visual support alone (missing Radio support) returns
`abstain`. -/
theorem rq1_check2_visual_only_abstain :
    concreteVerify rq1Contract 1 25 [rq1VisualSupport] = VerifierOutcome.abstain :=
  rfl

/-- **RQ1 Check 3**: admissible Radio support alone (missing Visual support) returns
`abstain`. -/
theorem rq1_check3_radio_only_abstain :
    concreteVerify rq1Contract 1 25 [rq1RadioSupport] = VerifierOutcome.abstain :=
  rfl

/-- **RQ1 Check 4**: an admissible Visual conflict alone returns `reject`. -/
theorem rq1_check4_admissible_conflict_reject :
    concreteVerify rq1Contract 1 25 [rq1VisualConflict] = VerifierOutcome.reject :=
  rfl

/-- **RQ1 Check 5**: conflict-first precedence—an admissible Visual conflict overrides
complete admissible support for both claims and returns `reject`. -/
theorem rq1_check5_conflict_before_support_reject :
    concreteVerify rq1Contract 1 25 [rq1VisualSupport, rq1RadioSupport, rq1VisualConflict] =
      VerifierOutcome.reject :=
  rfl

/-- **RQ1 Check 6**: a conflicting record with failed provenance (`provenanceValid = false`)
is inadmissible and does not trigger `reject`. -/
theorem rq1_check6_invalid_provenance_conflict_ignored :
    concreteVerify rq1Contract 1 25
      [rq1VisualSupport, rq1RadioSupport, { rq1VisualConflict with provenanceValid := false }] =
      VerifierOutcome.accept :=
  rfl

/-- **RQ1 Check 7**: a conflicting record bound to a different proposal (`proposalId = 0`)
is inadmissible and does not trigger `reject`. -/
theorem rq1_check7_mismatched_binding_conflict_ignored :
    concreteVerify rq1Contract 1 25
      [rq1VisualSupport, rq1RadioSupport, { rq1VisualConflict with proposalId := 0 }] =
      VerifierOutcome.accept :=
  rfl

/-- **RQ1 Check 8**: an expired conflicting record (`measurementTime + freshnessLimit < 25`)
is inadmissible and does not trigger `reject`. -/
theorem rq1_check8_expired_conflict_ignored :
    concreteVerify rq1Contract 1 25
      [rq1VisualSupport, rq1RadioSupport,
        { rq1VisualConflict with measurementTime := 1, freshnessLimit := 10 }] =
      VerifierOutcome.accept :=
  rfl

/-- **RQ1 Check 9**: a conflicting record with revoked calibration (`calibrationValid = false`)
is inadmissible and does not trigger `reject`. -/
theorem rq1_check9_revoked_calibration_conflict_ignored :
    concreteVerify rq1Contract 1 25
      [rq1VisualSupport, rq1RadioSupport, { rq1VisualConflict with calibrationValid := false }] =
      VerifierOutcome.accept :=
  rfl

/-- **RQ1 Check 10**: a conflicting record from an untrusted source (`sourceId = 99`)
is inadmissible and does not trigger `reject`. -/
theorem rq1_check10_untrusted_source_conflict_ignored :
    concreteVerify rq1Contract 1 25
      [rq1VisualSupport, rq1RadioSupport, { rq1VisualConflict with sourceId := 99 }] =
      VerifierOutcome.accept :=
  rfl

/-- **RQ1 Check 11**: a conflicting record exceeding the uncertainty ceiling (`uncertainty = 10`)
is inadmissible and does not trigger `reject`. -/
theorem rq1_check11_excess_uncertainty_conflict_ignored :
    concreteVerify rq1Contract 1 25
      [rq1VisualSupport, rq1RadioSupport, { rq1VisualConflict with uncertainty := 10 }] =
      VerifierOutcome.accept :=
  rfl

/-- **Authorization separation check**: complete admissible support yielding `accept` at an
unauthorized endpoint (`endpoint = 2 ∉ [1]`) does not produce authorized finalization. -/
theorem rq1_check_unauthorized_endpoint_not_finalized :
    let w : ConcreteEpisodeState :=
      { proposal := ⟨1, "Proceed"⟩, contract := rq1Contract, decisionTime := 25,
        records := [rq1VisualSupport, rq1RadioSupport], authorizedEndpoints := [1], endpoint := 2 }
    concreteVerify w.contract w.proposal.id w.decisionTime w.records = VerifierOutcome.accept ∧
      w.isAuthorized = false :=
  ⟨rfl, rfl⟩

end

end Papers.arxiv_2608_19593
