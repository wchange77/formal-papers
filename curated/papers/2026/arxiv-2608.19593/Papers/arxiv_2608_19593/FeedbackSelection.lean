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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2608_19593.Framework
public import Papers.arxiv_2608_19593.TimingAvailability

/-!
# Feedback Function Separation and Requirement-Based Selection

This module formalizes the two communication functions of post-semantic feedback and the
requirement-preserving policy selection ordering:

1. **Communication Policies**: The four formal combinations of finalization endpoint
   (`sender` or `receiver`) and interaction mode (`oneWay` or `feedback`), including the
   declared One-way fallback when reverse receiver-status feedback is lost.
2. **Structural Property 2 (Separation of Feedback Functions)**:
   - *Sender finalization (evidence transfer)*: successful reverse transfer strictly enlarges
     the reachable admissible evidence set `E_S ⊂ E_S ∪ E_R` whenever the receiver holds an
     admissible record `e_R ∉ E_S`, and can turn `abstain` into `accept`.
   - *Receiver finalization (evidence coordination)*: under the declared One-way fallback on
     status loss, Feedback leaves pre-timing evidence reachability identically equal to
     One-way (`E_R ∪ (E_S \ E_R) = E_R ∪ E_S`) while weakly reducing forward evidence payload
     (and strictly reducing it whenever a positive-size redundant record lies in `E_S ∩ E_R`).
   - *Timing reversal*: because Feedback incurs a second logical message (`T_F > T_1`),
     decision-time freshness and deadline constraints can reverse a timely outcome.
3. **Requirement-Based Feasibility and Lexicographic Selection**: Coverage and selective-error
   feasibility (`C_x ≥ C_min ∧ E_x ≤ E_max`) and lexicographic minimization of
   `(B_x, N_x, I_x)` breaking exact ties in favor of One-way.

## Main declarations

* `Papers.«arxiv-2608.19593».EndpointRole`, `Papers.«arxiv-2608.19593».InteractionMode`,
  `Papers.«arxiv-2608.19593».CommPolicy`: formal communication policies.
* `Papers.«arxiv-2608.19593».senderReachable`, `Papers.«arxiv-2608.19593».receiverReachable`,
  `Papers.«arxiv-2608.19593».receiverForwardRecords`,
  `Papers.«arxiv-2608.19593».recordSetBytes`: reachable evidence sets and forward payloads.
* `Papers.«arxiv-2608.19593».sender_feedback_strict_enlargement`,
  `Papers.«arxiv-2608.19593».receiver_feedback_pretiming_reachability_eq`,
  `Papers.«arxiv-2608.19593».receiver_feedback_forward_payload_le`,
  `Papers.«arxiv-2608.19593».receiver_feedback_forward_payload_lt`,
  `Papers.«arxiv-2608.19593».feedback_timing_outcome_reversal`: Structural Property 2.
* `Papers.«arxiv-2608.19593».CandidateMetrics`,
  `Papers.«arxiv-2608.19593».CandidateMetrics.isFeasible`,
  `Papers.«arxiv-2608.19593».CandidateMetrics.lexLt`,
  `Papers.«arxiv-2608.19593».oneWay_wins_exact_tie`: requirement-preserving selection order.

## Source correspondence

* Section III-D (`main/arxiv26.tex:279-313`): `EndpointRole`, `InteractionMode`, `CommPolicy`,
  `senderReachable`, `receiverReachable`, `receiverForwardRecords`.
* Structural Property 2 (`main/arxiv26.tex:632-654`): `sender_feedback_reachable_subset`,
  `sender_feedback_strict_enlargement`, `sender_feedback_completes_support`,
  `receiver_feedback_pretiming_reachability_eq`, `receiver_feedback_forward_payload_le`,
  `receiver_feedback_forward_payload_lt`, `feedback_timing_outcome_reversal`.
* Appendix C, Eqs. (11)–(12) (`main/arxiv26.tex:656-670`): `CandidateMetrics`,
  `CandidateMetrics.isFeasible`, `CandidateMetrics.lexLt`, `oneWay_wins_exact_tie`,
  `receiver_feedback_selected_when_payload_reduced`,
  `oneWay_selected_when_feedback_infeasible`.
-/

namespace Papers.arxiv_2608_19593

open scoped BigOperators

@[expose] public section

/-- Endpoint designated by the authorization policy to finalize an action. -/
inductive EndpointRole : Type
  | sender
  | receiver
  deriving DecidableEq, Repr

/-- Interaction structure between sender and receiver after proposal formation. -/
inductive InteractionMode : Type
  | oneWay
  | feedback
  deriving DecidableEq, Repr

/-- Communication policy pairing the authorized finalizer role with the interaction mode. -/
structure CommPolicy : Type where
  /-- Endpoint authorized to finalize the action (`sender` or `receiver`). -/
  finalizer : EndpointRole
  /-- Message exchange pattern (`oneWay` or `feedback`). -/
  mode : InteractionMode
  deriving DecidableEq, Repr

/-- Candidate evaluation metrics `(C_x, E_x, B_x, N_x, I_x)` for requirement-based policy
selection. -/
structure CandidateMetrics : Type where
  /-- Unconditional coverage probability `C_x` of timely `Accept`. -/
  coverage : ℝ
  /-- Selective error probability `E_x` among timely `Accept` episodes. -/
  selectiveError : ℝ
  /-- Expected evidence payload `B_x` (bytes) per proposal episode. -/
  expectedPayload : ℝ
  /-- Logical-message count `N_x` per proposal episode. -/
  logicalMessages : ℕ
  /-- Tie-breaking indicator (`false` for One-way, `true` for Feedback). -/
  isFeedback : Bool

end

public section

/-! ### 1. Reachable Evidence Sets and Structural Property 2 -/

section FeedbackSeparation

variable {Record : Type*} [DecidableEq Record]

/-- Pre-timing admissible record set reachable at a sender finalizer under `mode`, given
sender-held admissible set `E_S`, receiver-held admissible set `E_R`, and reverse delivery
indicator `reverseOk`. -/
def senderReachable (mode : InteractionMode) (E_S E_R : Finset Record)
    (reverseOk : Bool) : Finset Record :=
  match mode with
  | InteractionMode.oneWay => E_S
  | InteractionMode.feedback => if reverseOk then E_S ∪ E_R else E_S

/-- Forward record set transmitted by the sender under receiver finalization (`mode`),
using status-guided suppression `E_S \ E_R` when reverse status succeeds and falling back
to full `E_S` when reverse status is lost. -/
def receiverForwardRecords (mode : InteractionMode) (E_S E_R : Finset Record)
    (reverseOk : Bool) : Finset Record :=
  match mode with
  | InteractionMode.oneWay => E_S
  | InteractionMode.feedback => if reverseOk then E_S \ E_R else E_S

/-- Pre-timing admissible record set reachable at a receiver finalizer under `mode`, given
forward delivery indicator `forwardOk` and reverse status indicator `reverseOk`. -/
def receiverReachable (mode : InteractionMode) (E_S E_R : Finset Record)
    (forwardOk reverseOk : Bool) : Finset Record :=
  if forwardOk then
    E_R ∪ receiverForwardRecords mode E_S E_R reverseOk
  else
    E_R

/-- Total evidence byte size of a finite record set `S`. -/
def recordSetBytes (size : Record → ℝ) (S : Finset Record) : ℝ :=
  ∑ e ∈ S, size e

/-- Under sender finalization, Feedback reachability always contains One-way reachability. -/
theorem sender_feedback_reachable_subset (E_S E_R : Finset Record) (reverseOk : Bool) :
    senderReachable InteractionMode.oneWay E_S E_R reverseOk ⊆
      senderReachable InteractionMode.feedback E_S E_R reverseOk := by
  simp only [senderReachable]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl E_S

/-- **Structural Property 2 (part 1 — evidence transfer under sender finalization)**:
when reverse transfer succeeds (`reverseOk = true`) and the receiver holds an admissible
record `e_R ∉ E_S`, Feedback strictly enlarges the reachable admissible evidence set at the
sender (`E_S ⊂ E_S ∪ E_R`). -/
theorem sender_feedback_strict_enlargement {E_S E_R : Finset Record}
    {e_R : Record} (heR : e_R ∈ E_R) (hnotS : e_R ∉ E_S) :
    senderReachable InteractionMode.oneWay E_S E_R true ⊂
      senderReachable InteractionMode.feedback E_S E_R true := by
  simp only [senderReachable, ↓reduceIte, Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.subset_union_left, ?_⟩
  intro heq
  apply hnotS
  rw [heq]
  exact Finset.mem_union_right E_S heR

/-- Under sender finalization, successful reverse transfer can turn an unconflicted `abstain`
under One-way into `accept` under Feedback by completing required support. -/
theorem sender_feedback_completes_support {ProposalTime Contract : Type*}
    {conflicts : Contract → ProposalTime → Record → Prop}
    {supportComplete : Contract → ProposalTime → Set Record → Prop}
    {q : Contract} {d : ProposalTime} {E_S E_R : Finset Record}
    (hnocon : ∀ e ∈ ((E_S ∪ E_R : Finset Record) : Set Record), ¬ conflicts q d e)
    (hincomp : ¬ supportComplete q d (E_S : Set Record))
    (hcomp : supportComplete q d ((E_S ∪ E_R : Finset Record) : Set Record)) :
    verifyAdmissible conflicts supportComplete q d
        (senderReachable InteractionMode.oneWay E_S E_R true : Set Record) =
      VerifierOutcome.abstain ∧
    verifyAdmissible conflicts supportComplete q d
        (senderReachable InteractionMode.feedback E_S E_R true : Set Record) =
      VerifierOutcome.accept := by
  classical
  have hnoconS : ∀ e ∈ (E_S : Set Record), ¬ conflicts q d e :=
    fun e he ↦ hnocon e (Finset.coe_subset.mpr Finset.subset_union_left he)
  have hnexS : ¬ ∃ e ∈ (E_S : Set Record), conflicts q d e := by
    rintro ⟨e, he, hc⟩
    exact hnoconS e he hc
  have hnexSR : ¬ ∃ e ∈ ((E_S ∪ E_R : Finset Record) : Set Record), conflicts q d e := by
    rintro ⟨e, he, hc⟩
    exact hnocon e he hc
  simp only [senderReachable, ↓reduceIte, verifyAdmissible_def, hnexS, hincomp, hnexSR, hcomp,
    and_self]

/-- **Structural Property 2 (part 2 — pre-timing reachability invariance under receiver
finalization)**: with the declared One-way fallback on reverse status loss, `Receiver/Feedback`
and `Receiver/One-way` induce the exact same pre-timing admissible evidence set at the
receiver for every `(E_S, E_R, forwardOk, reverseOk)`. -/
theorem receiver_feedback_pretiming_reachability_eq (E_S E_R : Finset Record)
    (forwardOk reverseOk : Bool) :
    receiverReachable InteractionMode.feedback E_S E_R forwardOk reverseOk =
      receiverReachable InteractionMode.oneWay E_S E_R forwardOk reverseOk := by
  cases forwardOk <;> cases reverseOk <;> simp [receiverReachable, receiverForwardRecords]

/-- **Structural Property 2 (part 3a — weak forward payload reduction)**: for any
nonnegative record size function `size`, `Receiver/Feedback` transmits no more forward
evidence bytes than `Receiver/One-way`. -/
theorem receiver_feedback_forward_payload_le {size : Record → ℝ}
    (hnonneg : ∀ e, 0 ≤ size e) (E_S E_R : Finset Record) (reverseOk : Bool) :
    recordSetBytes size (receiverForwardRecords InteractionMode.feedback E_S E_R reverseOk) ≤
      recordSetBytes size (receiverForwardRecords InteractionMode.oneWay E_S E_R reverseOk) := by
  cases reverseOk
  · simp [receiverForwardRecords, recordSetBytes]
  · simp only [receiverForwardRecords, ↓reduceIte, recordSetBytes]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun e _ _ ↦ hnonneg e)

/-- **Structural Property 2 (part 3b — strict forward payload reduction)**: when reverse
status succeeds (`reverseOk = true`) and the sender and receiver share a redundant record
`e ∈ E_S ∩ E_R` of strictly positive byte size, `Receiver/Feedback` transmits strictly fewer
forward evidence bytes than `Receiver/One-way`. -/
theorem receiver_feedback_forward_payload_lt {size : Record → ℝ}
    (hnonneg : ∀ e, 0 ≤ size e) {E_S E_R : Finset Record}
    {e : Record} (heS : e ∈ E_S) (heR : e ∈ E_R) (hpos : 0 < size e) :
    recordSetBytes size (receiverForwardRecords InteractionMode.feedback E_S E_R true) <
      recordSetBytes size (receiverForwardRecords InteractionMode.oneWay E_S E_R true) := by
  simp only [receiverForwardRecords, ↓reduceIte, recordSetBytes]
  have hnot : e ∉ E_S \ E_R := fun h ↦ (Finset.mem_sdiff.mp h).2 heR
  exact Finset.sum_lt_sum_of_subset Finset.sdiff_subset heS hnot hpos (fun x _ _ ↦ hnonneg x)

/-- **Structural Property 2 (part 4 — timing reversal)**: when per-message latency `δ > 0`
(with `B_r ≥ 0` and `R > 0`), the extra logical message in Feedback increases ready time from
`T_1` to `T_F`, so there exist age, lifetime, and deadline parameters where One-way is timely
and Feedback expires or misses the deadline. -/
theorem feedback_timing_outcome_reversal {δ B_r B_f R T_p : ℝ}
    (hδ : 0 < δ) (hBr : 0 ≤ B_r) (hR : 0 < R) :
    ∃ A_e L_e D : ℝ,
      IsTimely A_e L_e D (readyTimeOneWay δ B_f R T_p) ∧
        ¬ IsTimely A_e L_e D (readyTimeFeedback δ B_r B_f R T_p) :=
  exists_timely_oneWay_not_feedback (readyTimeOneWay_lt_feedback_of_pos_latency hδ hBr hR)

end FeedbackSeparation

/-! ### 2. Requirement-Based Feasibility and Lexicographic Selection -/

/-- Feasibility of candidate metrics under minimum unconditional coverage `cMin` and maximum
selective error `eMax`. -/
def CandidateMetrics.isFeasible (cMin eMax : ℝ) (m : CandidateMetrics) : Prop :=
  cMin ≤ m.coverage ∧ m.selectiveError ≤ eMax

/-- Unfolding lemma for `CandidateMetrics.isFeasible`. -/
@[simp]
theorem CandidateMetrics.isFeasible_iff {cMin eMax : ℝ} {m : CandidateMetrics} :
    m.isFeasible cMin eMax ↔ cMin ≤ m.coverage ∧ m.selectiveError ≤ eMax :=
  Iff.rfl

/-- Strict lexicographic preference `(B_1, N_1, I_1) < (B_2, N_2, I_2)` minimizing expected
evidence payload `B`, then logical-message count `N`, and breaking exact ties in favor of
One-way (`isFeedback = false`) over Feedback (`isFeedback = true`). -/
def CandidateMetrics.lexLt (m₁ m₂ : CandidateMetrics) : Prop :=
  m₁.expectedPayload < m₂.expectedPayload ∨
    (m₁.expectedPayload = m₂.expectedPayload ∧
      (m₁.logicalMessages < m₂.logicalMessages ∨
        (m₁.logicalMessages = m₂.logicalMessages ∧
          m₁.isFeedback = false ∧ m₂.isFeedback = true)))

/-- `CandidateMetrics.lexLt` is irreflexive. -/
theorem CandidateMetrics.lexLt_irrefl (m : CandidateMetrics) : ¬ m.lexLt m := by
  unfold CandidateMetrics.lexLt
  intro h
  rcases h with hB | ⟨_, hN | ⟨_, hF1, hF2⟩⟩
  · exact lt_irrefl _ hB
  · exact lt_irrefl _ hN
  · rw [hF1] at hF2
    cases hF2

/-- `CandidateMetrics.lexLt` is transitive. -/
theorem CandidateMetrics.lexLt_trans {m₁ m₂ m₃ : CandidateMetrics}
    (h12 : m₁.lexLt m₂) (h23 : m₂.lexLt m₃) : m₁.lexLt m₃ := by
  unfold CandidateMetrics.lexLt at *
  rcases h12 with hB12 | ⟨hBeq12, hN12 | ⟨hNeq12, hF1, hF2⟩⟩
  · rcases h23 with hB23 | ⟨hBeq23, _⟩
    · exact Or.inl (lt_trans hB12 hB23)
    · exact Or.inl (hBeq23 ▸ hB12)
  · rcases h23 with hB23 | ⟨hBeq23, hN23 | ⟨hNeq23, _⟩⟩
    · exact Or.inl (hBeq12 ▸ hB23)
    · exact Or.inr ⟨hBeq12.trans hBeq23, Or.inl (lt_trans hN12 hN23)⟩
    · exact Or.inr ⟨hBeq12.trans hBeq23, Or.inl (hNeq23 ▸ hN12)⟩
  · rcases h23 with hB23 | ⟨hBeq23, hN23 | ⟨hNeq23, hF2', hF3⟩⟩
    · exact Or.inl (hBeq12 ▸ hB23)
    · exact Or.inr ⟨hBeq12.trans hBeq23, Or.inl (hNeq12 ▸ hN23)⟩
    · exact Or.inr ⟨hBeq12.trans hBeq23, Or.inr ⟨hNeq12.trans hNeq23, hF1, hF3⟩⟩

/-- `CandidateMetrics.lexLt` is asymmetric. -/
theorem CandidateMetrics.lexLt_asymm {m₁ m₂ : CandidateMetrics}
    (h12 : m₁.lexLt m₂) : ¬ m₂.lexLt m₁ :=
  fun h21 ↦ CandidateMetrics.lexLt_irrefl m₁ (CandidateMetrics.lexLt_trans h12 h21)

/-- Exact ties in expected payload and logical-message count are resolved strictly in favor
of One-way over Feedback. -/
theorem oneWay_wins_exact_tie {mOW mFB : CandidateMetrics}
    (hB : mOW.expectedPayload = mFB.expectedPayload)
    (hN : mOW.logicalMessages = mFB.logicalMessages)
    (hOW : mOW.isFeedback = false) (hFB : mFB.isFeedback = true) :
    mOW.lexLt mFB :=
  Or.inr ⟨hB, Or.inr ⟨hN, hOW, hFB⟩⟩

/-- When both receiver-finalized candidates are feasible and Feedback suppresses expected
payload (`mFB.expectedPayload < mOW.expectedPayload`), Feedback is strictly preferred. -/
theorem receiver_feedback_selected_when_payload_reduced {cMin eMax : ℝ}
    {mOW mFB : CandidateMetrics}
    (hFeasOW : mOW.isFeasible cMin eMax) (hFeasFB : mFB.isFeasible cMin eMax)
    (hB : mFB.expectedPayload < mOW.expectedPayload) :
    mOW.isFeasible cMin eMax ∧ mFB.isFeasible cMin eMax ∧ mFB.lexLt mOW :=
  ⟨hFeasOW, hFeasFB, Or.inl hB⟩

/-- When reverse latency or loss pushes Feedback coverage below `cMin` while One-way remains
feasible, Feedback is eliminated by the feasibility filter. -/
theorem oneWay_selected_when_feedback_infeasible {cMin eMax : ℝ}
    {mOW mFB : CandidateMetrics}
    (hFeasOW : mOW.isFeasible cMin eMax) (hCovFB : mFB.coverage < cMin) :
    mOW.isFeasible cMin eMax ∧ ¬ mFB.isFeasible cMin eMax :=
  ⟨hFeasOW, fun h ↦ not_le_of_gt hCovFB h.1⟩

end

end Papers.arxiv_2608_19593
