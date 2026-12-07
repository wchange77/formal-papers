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

public import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

/-!
# Post-Semantic Verification, Gap Classification, and Authorized Finalization

This module formalizes the core post-semantic communication verification architecture,
observation collapse theorem, and structural verifier properties:

1. **Outcomes, Gap Classification, and Runtime Boundary**: Verifier outcomes (`reject`,
   `accept`, `abstain`), verification-gap taxonomy (`none`, `resolvedConflict`, `evidenceGap`,
   `authorityGap`), authorized finalization (`Γ_q = Accept ∧ i ∈ A`), and the downstream
   runtime gate (`act` vs `stop`).
2. **Structural Property 1 (Conflict-First Verifier Consistency)**: Common-path admissibility
   filtering `E_q(d, t) = {e ∈ R | V_q(e, d, t)}`, inadmissibility invariance (inadmissible
   records neither contribute support nor trigger `reject`), conflict-first precedence over
   support completeness, and exact characterizations of `accept` and `abstain`.
3. **Observation 1 (Proposal-Only Collapse) and Table 1 Counterexamples**: Proof that no
   proposal-only decision rule `g ∘ π` can separate states with equal reduced proposals
   `π(w₁) = π(w₂)` and distinct required outcomes `a*(w₁) ≠ a*(w₂)`, instantiated across all
   four concrete mechanisms (proposal binding, freshness expiry, admissible conflict, and
   finalization authority) on structured evidence records and contracts.

## Main declarations

* `Papers.«arxiv-2608.19593».VerifierOutcome`: three-valued verifier outcome.
* `Papers.«arxiv-2608.19593».GapKind`: exhaustive classification of episode verification outcomes.
* `Papers.«arxiv-2608.19593».RuntimeDecision`: downstream runtime gate output (`act` or `stop`).
* `Papers.«arxiv-2608.19593».admissibleSet`, `Papers.«arxiv-2608.19593».verifyAdmissible`,
  `Papers.«arxiv-2608.19593».verifyRecords`: common-path validation and conflict-first verifier.
* `Papers.«arxiv-2608.19593».verifyRecords_insert_inadmissible`,
  `Papers.«arxiv-2608.19593».verifyRecords_eq_reject_of_admissible_conflict`,
  `Papers.«arxiv-2608.19593».verifyRecords_eq_accept_of_complete_no_conflict`: Structural
  Property 1.
* `Papers.«arxiv-2608.19593».authorizedFinalization`, `Papers.«arxiv-2608.19593».classifyGap`,
  `Papers.«arxiv-2608.19593».classifyGap_exhaustive`: authorization separation and exhaustive
  gap partition.
* `Papers.«arxiv-2608.19593».proposal_only_collapse`: Observation 1.
* `Papers.«arxiv-2608.19593».EvidenceRecord`, `Papers.«arxiv-2608.19593».EvidenceContract`,
  `Papers.«arxiv-2608.19593».concreteVerify`: structured evidence records, contracts, and
  computable verifier.

## Source correspondence

* `\label{tab:counterexamples}` in `main/arxiv26.tex`:
  `table1_proposal_binding_collapse`, `table1_freshness_expiry_collapse`,
  `table1_admissible_conflict_collapse`, `table1_finalization_authority_collapse`.
* Section III-A–C (`main/arxiv26.tex:204-277`): `EvidenceRecord`, `EvidenceContract`,
  `EvidenceContract.validRecord`, `GapKind`, `classifyGap`, `classifyGap_exhaustive`,
  `runtimeGate`.
* Observation 1 (`main/arxiv26.tex:547-565`): `proposal_only_collapse`.
* Structural Property 1 (`main/arxiv26.tex:567-594`): `admissibleSet`, `verifyAdmissible`,
  `verifyRecords`, `verifyRecords_eq_verifier_admissible`, `verifyRecords_insert_inadmissible`,
  `verifyRecords_eq_reject_of_admissible_conflict`,
  `verifyRecords_eq_accept_of_complete_no_conflict`, `verifyRecords_eq_abstain_iff`.
* Authorized finalization (`main/arxiv26.tex:596-601`): `authorizedFinalization`,
  `not_authorizedFinalization_of_not_mem`.
-/

namespace Papers.arxiv_2608_19593

@[expose] public section

/-- Three-valued output of the post-semantic evidence verifier `Γ_q`. -/
inductive VerifierOutcome : Type
  | reject
  | accept
  | abstain
  deriving DecidableEq, Repr

/-- Exhaustive classification of an episode's verification and authorization outcome. -/
inductive GapKind : Type
  | none
  | resolvedConflict
  | evidenceGap
  | authorityGap
  deriving DecidableEq, Repr

/-- Decision returned by the downstream runtime safety gate. -/
inductive RuntimeDecision : Type
  | act
  | stop
  deriving DecidableEq, Repr

/-- Physical claim categories required by an evidence contract. -/
inductive ClaimKind : Type
  | visualClearance
  | radioNoMotion
  deriving DecidableEq, Repr

/-- Polarity of an evidence record relative to its target claim. -/
inductive ClaimRelation : Type
  | support
  | conflict
  deriving DecidableEq, Repr

/-- Observation modality carried by an evidence record. -/
inductive Modality : Type
  | camera
  | radio
  | signedEstimate
  deriving DecidableEq, Repr

/-- Structured evidence record carrying claim, relation, provenance, timing, uncertainty,
proposal binding, and payload metadata. -/
structure EvidenceRecord : Type where
  /-- Target physical claim addressed by the record. -/
  claim : ClaimKind
  /-- Polarity (`support` or `conflict`) with respect to `claim`. -/
  relation : ClaimRelation
  /-- Observation modality producing the record. -/
  modality : Modality
  /-- Identifier of the originating sensor or endpoint. -/
  sourceId : ℕ
  /-- Timestamp at which the underlying observation was measured. -/
  measurementTime : ℕ
  /-- Maximum admissible age (`TTL`) after `measurementTime`. -/
  freshnessLimit : ℕ
  /-- Whether cryptographic or structural provenance checks succeed. -/
  provenanceValid : Bool
  /-- Whether sensor calibration remains valid at decision time. -/
  calibrationValid : Bool
  /-- Quantified observation uncertainty bound. -/
  uncertainty : ℕ
  /-- Identifier of the semantic proposal to which this record is bound. -/
  proposalId : ℕ
  /-- Serialized evidence payload size in bytes. -/
  payloadBytes : ℕ
  deriving DecidableEq, Repr

/-- Application-declared evidence contract specifying required claims, acceptable modalities,
trusted sources, maximum uncertainty, and decision deadline. -/
structure EvidenceContract : Type where
  /-- List of physical claims that must be supported before finalization. -/
  requiredClaims : List ClaimKind
  /-- Modalities admitted by the contract. -/
  allowedModalities : List Modality
  /-- Source identifiers trusted under the contract. -/
  trustedSources : List ℕ
  /-- Upper bound on admissible record uncertainty. -/
  maxUncertainty : ℕ
  /-- Latest decision time at which records remain eligible for finalization. -/
  deadline : ℕ
  deriving DecidableEq, Repr

/-- Semantic proposal combining an identifier with a reduced proposal text representation. -/
structure Proposal : Type where
  /-- Unique proposal cycle or route identifier. -/
  id : ℕ
  /-- Reduced semantic proposal description (e.g. `"Proceed"`). -/
  text : String
  deriving DecidableEq, Repr

/-- Concrete episode state pairing a semantic proposal, contract, decision time, candidate
records, authorization set, and evaluating endpoint. -/
structure ConcreteEpisodeState : Type where
  /-- Semantic proposal under evaluation. -/
  proposal : Proposal
  /-- Application-declared evidence contract. -/
  contract : EvidenceContract
  /-- Decision time at which verification and finalization occur. -/
  decisionTime : ℕ
  /-- Candidate evidence records available at the evaluating endpoint. -/
  records : List EvidenceRecord
  /-- Set of endpoint identifiers permitted to finalize actions. -/
  authorizedEndpoints : List ℕ
  /-- Endpoint attempting to finalize the action. -/
  endpoint : ℕ
  deriving DecidableEq, Repr

end

public section

/-! ### 1. Abstract Conflict-First Verifier and Structural Property 1 -/

section AbstractVerifier

variable {Record ProposalTime Time Contract Endpoint : Type*}

/-- The admissible record set `E_q(d, t) = {e ∈ R | V_q(e, d, t)}` selected by the common
validation predicate `valid`. -/
def admissibleSet (valid : Contract → Record → ProposalTime → Time → Prop)
    (q : Contract) (d : ProposalTime) (t : Time) (R : Set Record) : Set Record :=
  {e ∈ R | valid q e d t}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def (valid : Contract → Record → ProposalTime → Time → Prop)
    (q : Contract) (d : ProposalTime) (t : Time) (R : Set Record) :
    admissibleSet valid q d t R = {e ∈ R | valid q e d t} := by
  unfold admissibleSet; rfl

/-- Membership characterization for `admissibleSet`. -/
@[simp]
theorem mem_admissibleSet {valid : Contract → Record → ProposalTime → Time → Prop}
    {q : Contract} {d : ProposalTime} {t : Time} {R : Set Record} {e : Record} :
    e ∈ admissibleSet valid q d t R ↔ e ∈ R ∧ valid q e d t :=
  Iff.rfl

/-- Conflict-first verifier `Γ_q(d, E)` evaluated on an admissible record set `E`. -/
noncomputable def verifyAdmissible (conflicts : Contract → ProposalTime → Record → Prop)
    (supportComplete : Contract → ProposalTime → Set Record → Prop)
    (q : Contract) (d : ProposalTime) (E : Set Record) : VerifierOutcome := by
  classical
  exact if ∃ e ∈ E, conflicts q d e then
    VerifierOutcome.reject
  else if supportComplete q d E then
    VerifierOutcome.accept
  else
    VerifierOutcome.abstain

/-- Definitional unfolding of `verifyAdmissible`. -/
theorem verifyAdmissible_def (conflicts : Contract → ProposalTime → Record → Prop)
    (supportComplete : Contract → ProposalTime → Set Record → Prop)
    (q : Contract) (d : ProposalTime) (E : Set Record) :
    verifyAdmissible conflicts supportComplete q d E =
      by classical exact if ∃ e ∈ E, conflicts q d e then VerifierOutcome.reject
         else if supportComplete q d E then VerifierOutcome.accept
         else VerifierOutcome.abstain := by
  unfold verifyAdmissible
  congr!

/-- Full post-semantic verifier `Γ_q(d, E_q(R, d, t))` applying common-path validation before
conflict-first evaluation. -/
noncomputable def verifyRecords (valid : Contract → Record → ProposalTime → Time → Prop)
    (conflicts : Contract → ProposalTime → Record → Prop)
    (supportComplete : Contract → ProposalTime → Set Record → Prop)
    (q : Contract) (d : ProposalTime) (t : Time) (R : Set Record) : VerifierOutcome :=
  verifyAdmissible conflicts supportComplete q d (admissibleSet valid q d t R)

/-- `verifyRecords` depends on `R` solely through its admissible subset `admissibleSet`. -/
theorem verifyRecords_eq_verifyAdmissible
    (valid : Contract → Record → ProposalTime → Time → Prop)
    (conflicts : Contract → ProposalTime → Record → Prop)
    (supportComplete : Contract → ProposalTime → Set Record → Prop)
    (q : Contract) (d : ProposalTime) (t : Time) (R : Set Record) :
    verifyRecords valid conflicts supportComplete q d t R =
      verifyAdmissible conflicts supportComplete q d (admissibleSet valid q d t R) := by
  unfold verifyRecords; rfl

/-- Inserting an inadmissible record (`¬ valid q e d t`) leaves `admissibleSet` unchanged. -/
theorem admissibleSet_insert_of_not_valid
    {valid : Contract → Record → ProposalTime → Time → Prop}
    {q : Contract} {d : ProposalTime} {t : Time} {R : Set Record} {e : Record}
    (hnot : ¬ valid q e d t) :
    admissibleSet valid q d t (insert e R) = admissibleSet valid q d t R := by
  ext x
  simp only [mem_admissibleSet, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | hx, hv⟩
    · exact False.elim (hnot hv)
    · exact ⟨hx, hv⟩
  · rintro ⟨hx, hv⟩
    exact ⟨Or.inr hx, hv⟩

/-- **Structural Property 1 (part 1 — inadmissibility invariance)**: an inadmissible record
neither contributes support nor triggers `reject`. -/
theorem verifyRecords_insert_inadmissible
    {valid : Contract → Record → ProposalTime → Time → Prop}
    (conflicts : Contract → ProposalTime → Record → Prop)
    (supportComplete : Contract → ProposalTime → Set Record → Prop)
    {q : Contract} {d : ProposalTime} {t : Time} {R : Set Record} {e : Record}
    (hnot : ¬ valid q e d t) :
    verifyRecords valid conflicts supportComplete q d t (insert e R) =
      verifyRecords valid conflicts supportComplete q d t R := by
  simp only [verifyRecords, admissibleSet_insert_of_not_valid hnot]

/-- **Structural Property 1 (part 2 — conflict-first precedence)**: any admissible conflict
produces `reject`, even when required support is complete. -/
theorem verifyRecords_eq_reject_of_admissible_conflict
    {valid : Contract → Record → ProposalTime → Time → Prop}
    {conflicts : Contract → ProposalTime → Record → Prop}
    (supportComplete : Contract → ProposalTime → Set Record → Prop)
    {q : Contract} {d : ProposalTime} {t : Time} {R : Set Record}
    (hcon : ∃ e ∈ R, valid q e d t ∧ conflicts q d e) :
    verifyRecords valid conflicts supportComplete q d t R = VerifierOutcome.reject := by
  classical
  rcases hcon with ⟨e, heR, hval, hconf⟩
  have hex : ∃ x ∈ admissibleSet valid q d t R, conflicts q d x := ⟨e, ⟨heR, hval⟩, hconf⟩
  simp only [verifyRecords, verifyAdmissible, hex, ite_true]

/-- **Structural Property 1 (part 3 — complete unconflicted support)**: when no admissible
conflict exists and admissible support is complete, the verifier returns `accept`. -/
theorem verifyRecords_eq_accept_of_complete_no_conflict
    {valid : Contract → Record → ProposalTime → Time → Prop}
    {conflicts : Contract → ProposalTime → Record → Prop}
    {supportComplete : Contract → ProposalTime → Set Record → Prop}
    {q : Contract} {d : ProposalTime} {t : Time} {R : Set Record}
    (hnocon : ∀ e ∈ admissibleSet valid q d t R, ¬ conflicts q d e)
    (hsup : supportComplete q d (admissibleSet valid q d t R)) :
    verifyRecords valid conflicts supportComplete q d t R = VerifierOutcome.accept := by
  classical
  have hnex : ¬ ∃ e ∈ admissibleSet valid q d t R, conflicts q d e := by
    rintro ⟨e, he, hc⟩
    exact hnocon e he hc
  simp only [verifyRecords, verifyAdmissible, hnex, hsup, ite_false, ite_true]

/-- Exact characterization of `abstain`: no admissible conflict and incomplete admissible
support. -/
theorem verifyRecords_eq_abstain_iff
    {valid : Contract → Record → ProposalTime → Time → Prop}
    {conflicts : Contract → ProposalTime → Record → Prop}
    {supportComplete : Contract → ProposalTime → Set Record → Prop}
    {q : Contract} {d : ProposalTime} {t : Time} {R : Set Record} :
    verifyRecords valid conflicts supportComplete q d t R = VerifierOutcome.abstain ↔
      (∀ e ∈ admissibleSet valid q d t R, ¬ conflicts q d e) ∧
        ¬ supportComplete q d (admissibleSet valid q d t R) := by
  classical
  simp only [verifyRecords, verifyAdmissible]
  split_ifs with hcon hsup
  · simp only [false_iff, not_and, not_not]
    rcases hcon with ⟨e, he, hc⟩
    exact fun h ↦ False.elim (h e he hc)
  · simp only [false_iff, not_and, not_not]
    exact fun _ ↦ hsup
  · simp only [true_iff]
    refine ⟨?_, hsup⟩
    intro e he hc
    exact hcon ⟨e, he, hc⟩

/-! ### 2. Authorized Finalization, Gap Classification, and Runtime Gate -/

/-- Authorized finalization holds iff the verifier returns `accept` and the evaluating endpoint
belongs to the declared authorization policy `authSet`. -/
def authorizedFinalization (outcome : VerifierOutcome) (authSet : Set Endpoint)
    (i : Endpoint) : Prop :=
  outcome = VerifierOutcome.accept ∧ i ∈ authSet

/-- Unfolding lemma for `authorizedFinalization`. -/
@[simp]
theorem authorizedFinalization_iff {outcome : VerifierOutcome} {authSet : Set Endpoint}
    {i : Endpoint} :
    authorizedFinalization outcome authSet i ↔
      outcome = VerifierOutcome.accept ∧ i ∈ authSet :=
  Iff.rfl

/-- An unauthorized endpoint cannot finalize an action even when evidence verification returns
`accept`. -/
theorem not_authorizedFinalization_of_not_mem {outcome : VerifierOutcome}
    {authSet : Set Endpoint} {i : Endpoint} (hi : i ∉ authSet) :
    ¬ authorizedFinalization outcome authSet i :=
  fun h ↦ hi h.2

/-- Partition of verifier and authorization results into `none` (finalized), `resolvedConflict`
(`reject`), `evidenceGap` (`abstain`), and `authorityGap` (`accept` at unauthorized endpoint). -/
noncomputable def classifyGap (outcome : VerifierOutcome) (authSet : Set Endpoint)
    (i : Endpoint) : GapKind := by
  classical
  exact match outcome with
  | VerifierOutcome.reject => GapKind.resolvedConflict
  | VerifierOutcome.abstain => GapKind.evidenceGap
  | VerifierOutcome.accept =>
      if i ∈ authSet then GapKind.none else GapKind.authorityGap

/-- `classifyGap` is `none` iff authorized finalization succeeds. -/
theorem classifyGap_eq_none_iff {outcome : VerifierOutcome} {authSet : Set Endpoint}
    {i : Endpoint} :
    classifyGap outcome authSet i = GapKind.none ↔
      authorizedFinalization outcome authSet i := by
  classical
  cases outcome <;> simp [classifyGap]

/-- `classifyGap` is `resolvedConflict` iff the verifier returned `reject`. -/
theorem classifyGap_eq_resolvedConflict_iff {outcome : VerifierOutcome}
    {authSet : Set Endpoint} {i : Endpoint} :
    classifyGap outcome authSet i = GapKind.resolvedConflict ↔
      outcome = VerifierOutcome.reject := by
  classical
  cases outcome <;> simp [classifyGap]
  split_ifs <;> simp

/-- `classifyGap` is `evidenceGap` iff the verifier returned `abstain`. -/
theorem classifyGap_eq_evidenceGap_iff {outcome : VerifierOutcome}
    {authSet : Set Endpoint} {i : Endpoint} :
    classifyGap outcome authSet i = GapKind.evidenceGap ↔
      outcome = VerifierOutcome.abstain := by
  classical
  cases outcome <;> simp [classifyGap]
  split_ifs <;> simp

/-- `classifyGap` is `authorityGap` iff the verifier returned `accept` at an unauthorized
endpoint. -/
theorem classifyGap_eq_authorityGap_iff {outcome : VerifierOutcome}
    {authSet : Set Endpoint} {i : Endpoint} :
    classifyGap outcome authSet i = GapKind.authorityGap ↔
      outcome = VerifierOutcome.accept ∧ i ∉ authSet := by
  classical
  cases outcome <;> simp [classifyGap]

/-- Exhaustive four-way decomposition of every verification and authorization state. -/
theorem classifyGap_exhaustive (outcome : VerifierOutcome) (authSet : Set Endpoint)
    (i : Endpoint) :
    authorizedFinalization outcome authSet i ∨
      classifyGap outcome authSet i = GapKind.resolvedConflict ∨
      classifyGap outcome authSet i = GapKind.evidenceGap ∨
      classifyGap outcome authSet i = GapKind.authorityGap := by
  cases h : classifyGap outcome authSet i
  · exact Or.inl (classifyGap_eq_none_iff.mp h)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Downstream runtime safety gate combining authorized finalization with current physical
runtime safety checks. -/
def runtimeGate (authorized : Bool) (runtimeSafe : Bool) : RuntimeDecision :=
  if authorized && runtimeSafe then RuntimeDecision.act else RuntimeDecision.stop

/-- Unfolding lemma for `runtimeGate`. -/
theorem runtimeGate_def (authorized : Bool) (runtimeSafe : Bool) :
    runtimeGate authorized runtimeSafe =
      if authorized && runtimeSafe then RuntimeDecision.act else RuntimeDecision.stop := by
  unfold runtimeGate; rfl

/-- Without authorized finalization, the runtime gate always stops execution. -/
@[simp]
theorem runtimeGate_false_left (runtimeSafe : Bool) :
    runtimeGate false runtimeSafe = RuntimeDecision.stop := by
  simp [runtimeGate]

/-- Even when authorized finalization succeeds, an unsafe runtime condition causes the
downstream runtime gate to return `stop`. -/
@[simp]
theorem runtimeGate_true_false :
    runtimeGate true false = RuntimeDecision.stop := by
  simp [runtimeGate]

/-- Existence of a runtime condition where authorized finalization still yields `stop`. -/
theorem exists_runtimeGate_stop_of_authorized :
    ∃ runtimeSafe : Bool, runtimeGate true runtimeSafe = RuntimeDecision.stop :=
  ⟨false, runtimeGate_true_false⟩

end AbstractVerifier

/-! ### 3. Observation 1: Proposal-Only Representations Can Collapse Distinct Outcomes -/

/-- **Observation 1 (Proposal-only collapse)**: if a reduced proposal map `π` identifies two
states `w₁` and `w₂` whose required outcomes `aStar w₁` and `aStar w₂` differ, then any
proposal-only decision rule `g ∘ π` disagrees with `aStar` on at least one of the two states. -/
theorem proposal_only_collapse {State ProposalRep Outcome : Type*}
    (π : State → ProposalRep) (aStar : State → Outcome)
    {w₁ w₂ : State} (hπ : π w₁ = π w₂) (ha : aStar w₁ ≠ aStar w₂)
    (g : ProposalRep → Outcome) :
    g (π w₁) ≠ aStar w₁ ∨ g (π w₂) ≠ aStar w₂ := by
  by_cases h₁ : g (π w₁) = aStar w₁
  · right
    intro h₂
    apply ha
    rw [← h₁, hπ, h₂]
  · exact Or.inl h₁

/-! ### 4. Concrete Evidence Contract Evaluator and Table 1 Counterexamples -/

/-- Common-path validation predicate `V_q(e, d, t)` checking proposal binding, measurement
causality, decision-time freshness, deadline, modality, trusted source, provenance,
calibration, and uncertainty bound. -/
@[expose] def EvidenceContract.validRecord (q : EvidenceContract) (e : EvidenceRecord)
    (proposalId : ℕ) (decisionTime : ℕ) : Bool :=
  decide (e.proposalId = proposalId) &&
    decide (e.measurementTime ≤ decisionTime) &&
    decide (decisionTime ≤ e.measurementTime + e.freshnessLimit) &&
    decide (decisionTime ≤ q.deadline) &&
    decide (e.modality ∈ q.allowedModalities) &&
    decide (e.sourceId ∈ q.trustedSources) &&
    e.provenanceValid &&
    e.calibrationValid &&
    decide (e.uncertainty ≤ q.maxUncertainty)

/-- Admissible subset of a finite record list `R` under contract `q`, proposal `proposalId`,
and `decisionTime`. -/
@[expose] def concreteAdmissible (q : EvidenceContract) (proposalId decisionTime : ℕ)
    (R : List EvidenceRecord) : List EvidenceRecord :=
  R.filter (fun e ↦ q.validRecord e proposalId decisionTime)

/-- Computable conflict-first verifier over a finite record list `R`. -/
@[expose] def concreteVerify (q : EvidenceContract) (proposalId decisionTime : ℕ)
    (R : List EvidenceRecord) : VerifierOutcome :=
  let E := concreteAdmissible q proposalId decisionTime R
  if E.any (fun e ↦ decide (e.claim ∈ q.requiredClaims ∧ e.relation = ClaimRelation.conflict)) then
    VerifierOutcome.reject
  else if q.requiredClaims.all (fun c ↦
      E.any (fun e ↦ decide (e.claim = c ∧ e.relation = ClaimRelation.support))) then
    VerifierOutcome.accept
  else
    VerifierOutcome.abstain

/-- Computable authorized finalization predicate on a concrete episode state. -/
@[expose] def ConcreteEpisodeState.isAuthorized (w : ConcreteEpisodeState) : Bool :=
  decide (concreteVerify w.contract w.proposal.id w.decisionTime w.records =
    VerifierOutcome.accept) &&
    decide (w.endpoint ∈ w.authorizedEndpoints)

/-- Exact correspondence between the computable `List`-based `concreteVerify` and the
general `Set`-based `verifyRecords`. -/
theorem concreteVerify_eq_verifyRecords (q : EvidenceContract) (proposalId decisionTime : ℕ)
    (R : List EvidenceRecord) :
    concreteVerify q proposalId decisionTime R =
      verifyRecords
        (fun q' e d t ↦ q'.validRecord e d t = true)
        (fun q' _ e ↦ e.claim ∈ q'.requiredClaims ∧ e.relation = ClaimRelation.conflict)
        (fun q' _ E ↦ ∀ c ∈ q'.requiredClaims,
          ∃ e ∈ E, e.claim = c ∧ e.relation = ClaimRelation.support)
        q proposalId decisionTime {e | e ∈ R} := by
  have hadm : ∀ e : EvidenceRecord,
      e ∈ concreteAdmissible q proposalId decisionTime R ↔
        e ∈ admissibleSet (fun q' e' d t ↦ q'.validRecord e' d t = true)
          q proposalId decisionTime {e' | e' ∈ R} := by
    intro e
    simp [concreteAdmissible, admissibleSet]
  unfold concreteVerify verifyRecords verifyAdmissible
  congr! 1
  · simp [hadm]
  · congr! 1
    simp [hadm]

private def warehouseContract : EvidenceContract where
  requiredClaims := [ClaimKind.visualClearance, ClaimKind.radioNoMotion]
  allowedModalities := [Modality.camera, Modality.radio]
  trustedSources := [1, 2]
  maxUncertainty := 5
  deadline := 50

private def visualSupport (propId : ℕ) : EvidenceRecord where
  claim := ClaimKind.visualClearance
  relation := ClaimRelation.support
  modality := Modality.camera
  sourceId := 1
  measurementTime := 10
  freshnessLimit := 20
  provenanceValid := true
  calibrationValid := true
  uncertainty := 2
  proposalId := propId
  payloadBytes := 10240

private def radioSupport (propId : ℕ) : EvidenceRecord where
  claim := ClaimKind.radioNoMotion
  relation := ClaimRelation.support
  modality := Modality.radio
  sourceId := 2
  measurementTime := 12
  freshnessLimit := 20
  provenanceValid := true
  calibrationValid := true
  uncertainty := 1
  proposalId := propId
  payloadBytes := 1024

private def visualConflict (propId : ℕ) : EvidenceRecord where
  claim := ClaimKind.visualClearance
  relation := ClaimRelation.conflict
  modality := Modality.camera
  sourceId := 1
  measurementTime := 15
  freshnessLimit := 20
  provenanceValid := true
  calibrationValid := true
  uncertainty := 1
  proposalId := propId
  payloadBytes := 10240

private def warehouseBaselineState : ConcreteEpisodeState where
  proposal := ⟨1, "Proceed"⟩
  contract := warehouseContract
  decisionTime := 25
  records := [visualSupport 1, radioSupport 1]
  authorizedEndpoints := [1]
  endpoint := 1

private lemma concrete_verify_collapse_of_ne {w₂ : ConcreteEpisodeState}
    (htext : w₂.proposal.text = "Proceed")
    {o₂ : VerifierOutcome} (ho₂ : o₂ ≠ VerifierOutcome.accept)
    (hv₂ : concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records = o₂) :
    ∃ w₁ w₂ : ConcreteEpisodeState,
      w₁.proposal.text = "Proceed" ∧
      w₂.proposal.text = "Proceed" ∧
      concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records =
        VerifierOutcome.accept ∧
      concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records = o₂ ∧
      ∀ g : String → VerifierOutcome,
        g w₁.proposal.text ≠
            concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records ∨
          g w₂.proposal.text ≠
            concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records := by
  have hv₁ : concreteVerify warehouseBaselineState.contract warehouseBaselineState.proposal.id
      warehouseBaselineState.decisionTime warehouseBaselineState.records =
      VerifierOutcome.accept := rfl
  refine ⟨warehouseBaselineState, w₂, rfl, htext, hv₁, hv₂, ?_⟩
  exact proposal_only_collapse (fun w : ConcreteEpisodeState ↦ w.proposal.text)
    (fun w : ConcreteEpisodeState ↦
      concreteVerify w.contract w.proposal.id w.decisionTime w.records)
    htext.symm (by rw [hv₁, hv₂]; exact ho₂.symm)

/-- **Table 1, Row 1 (Proposal binding)**: two concrete states sharing the proposal text
`"Proceed"`, one with records bound to proposal `1` (`accept`) and one with a record bound
to earlier proposal `0` (`abstain`), defeat every proposal-only verifier rule. -/
theorem table1_proposal_binding_collapse :
    ∃ w₁ w₂ : ConcreteEpisodeState,
      w₁.proposal.text = "Proceed" ∧
      w₂.proposal.text = "Proceed" ∧
      concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records =
        VerifierOutcome.accept ∧
      concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records =
        VerifierOutcome.abstain ∧
      ∀ g : String → VerifierOutcome,
        g w₁.proposal.text ≠
            concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records ∨
          g w₂.proposal.text ≠
            concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records :=
  concrete_verify_collapse_of_ne
    (w₂ := { warehouseBaselineState with records := [visualSupport 0, radioSupport 1] })
    rfl (by decide) rfl

/-- **Table 1, Row 2 (Freshness / expiry)**: two concrete states sharing `"Proceed"`, one
evaluated at `t = 25` (`accept`) and one at `t = 31` after `visualSupport` expires at
`10 + 20 = 30` (`abstain`), defeat every proposal-only verifier rule. -/
theorem table1_freshness_expiry_collapse :
    ∃ w₁ w₂ : ConcreteEpisodeState,
      w₁.proposal.text = "Proceed" ∧
      w₂.proposal.text = "Proceed" ∧
      concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records =
        VerifierOutcome.accept ∧
      concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records =
        VerifierOutcome.abstain ∧
      ∀ g : String → VerifierOutcome,
        g w₁.proposal.text ≠
            concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records ∨
          g w₂.proposal.text ≠
            concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records :=
  concrete_verify_collapse_of_ne
    (w₂ := { warehouseBaselineState with decisionTime := 31 })
    rfl (by decide) rfl

/-- **Table 1, Row 3 (Admissible conflict)**: two concrete states sharing `"Proceed"`, one
with unconflicted support (`accept`) and one adding an admissible conflict (`reject`), defeat
every proposal-only verifier rule. -/
theorem table1_admissible_conflict_collapse :
    ∃ w₁ w₂ : ConcreteEpisodeState,
      w₁.proposal.text = "Proceed" ∧
      w₂.proposal.text = "Proceed" ∧
      concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records =
        VerifierOutcome.accept ∧
      concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records =
        VerifierOutcome.reject ∧
      ∀ g : String → VerifierOutcome,
        g w₁.proposal.text ≠
            concreteVerify w₁.contract w₁.proposal.id w₁.decisionTime w₁.records ∨
          g w₂.proposal.text ≠
            concreteVerify w₂.contract w₂.proposal.id w₂.decisionTime w₂.records :=
  concrete_verify_collapse_of_ne
    (w₂ := { warehouseBaselineState with
      records := [visualSupport 1, radioSupport 1, visualConflict 1] })
    rfl (by decide) rfl

/-- **Table 1, Row 4 (Finalization authority)**: two concrete states sharing `"Proceed"` and
identical complete admissible evidence (`accept`), evaluated at an authorized endpoint
(`isAuthorized = true`) versus an unauthorized endpoint (`isAuthorized = false`), defeat
every proposal-only authorization rule. -/
theorem table1_finalization_authority_collapse :
    ∃ w₁ w₂ : ConcreteEpisodeState,
      w₁.proposal.text = "Proceed" ∧
      w₂.proposal.text = "Proceed" ∧
      w₁.isAuthorized = true ∧
      w₂.isAuthorized = false ∧
      ∀ g : String → Bool,
        g w₁.proposal.text ≠ w₁.isAuthorized ∨ g w₂.proposal.text ≠ w₂.isAuthorized := by
  let w₂ : ConcreteEpisodeState := { warehouseBaselineState with endpoint := 2 }
  have ha₁ : warehouseBaselineState.isAuthorized = true := rfl
  have ha₂ : w₂.isAuthorized = false := rfl
  refine ⟨warehouseBaselineState, w₂, rfl, rfl, ha₁, ha₂, ?_⟩
  exact proposal_only_collapse (fun w : ConcreteEpisodeState ↦ w.proposal.text)
    (fun w : ConcreteEpisodeState ↦ w.isAuthorized)
    rfl (by rw [ha₁, ha₂]; decide)

end

end Papers.arxiv_2608_19593
