module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Bollig, "Causal Past Logic for
   Runtime Verification of Distributed LLM Agent Workflows", arXiv:2605.20923,
   https://arxiv.org/abs/2605.20923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20923.MSC
public import Papers.arxiv_2605_20923.CPLSyntax
public import Papers.arxiv_2605_20923.CPLSemantics
public import Papers.arxiv_2605_20923.MonitorState
public import Papers.arxiv_2605_20923.LocalEval
public import Papers.arxiv_2605_20923.EventUpdate
import Mathlib.Data.Fintype.Basic

/-!
# Distributed Code Review Example and Non-Vacuity Witnesses

This module formalizes the concurrent code review trace from Section 2
(`sec:overview`, `fig:review-trace`, `main.tex:230-399`) of Benedikt Bollig,
*Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows*
(`arXiv:2605.20923`).

The trace has three lifelines (`orchestrator`, `testRunner`, `committer`) and seven events:
the `TestRunner` passes the required check (`tsend`) and delivers the update (`trecv`),
then encounters a later regression (`tfsend`) whose message arrives (`tfrecv`) only after
the `Orchestrator` sends the merge proposal (`osend`, `orecv`) and the `Committer` makes
its choice (`cdec`). Along a send-time linear extension in which `tfsend` precedes `cdec`,
we prove that:

* the latest causally visible `TestRunner` event at `cdec` is still `tsend`, whereas at
  `tfrecv` it becomes `tfsend`;
* the CPL merge guard `@TestRunner.candidate = candidate ∧
  @TestRunner(status ≠ failed S status = passed)` holds at `cdec` and fails at `tfrecv`;
* the distributed online monitor computes `true` at `cdec` and `false` at `tfrecv`;
* all hypotheses of `CoherentPreEval`, `local_evaluation`, `monitor_invariants`, and
  `monitor_correctness` are jointly inhabited on this non-degenerate MSC.
-/

public section

namespace Papers.arxiv_2605_20923

/-- The three lifelines in Figure 2 (`fig:review-trace`, `main.tex:334`). -/
inductive ReviewLifeline where
  /-- The workflow orchestrator distributing merge proposals. -/
  | orchestrator
  /-- The test-runner agent reporting pre-merge and full-suite results. -/
  | testRunner
  /-- The committer agent owning the merge choice guard. -/
  | committer
  deriving @[expose] DecidableEq, Repr

/-- The seven events in Figure 2 (`fig:review-trace`, `main.tex:339-360`). -/
inductive ReviewEvent where
  /-- `TestRunner`: required check passes; send result. -/
  | tsend
  /-- `Committer`: receive required-check pass. -/
  | trecv
  /-- `TestRunner`: full check fails; send update. -/
  | tfsend
  /-- `Orchestrator`: send merge proposal. -/
  | osend
  /-- `Committer`: receive merge proposal. -/
  | orecv
  /-- `Committer`: choice event evaluating the merge guard. -/
  | cdec
  /-- `Committer`: failure update arrives after the merge decision. -/
  | tfrecv
  deriving @[expose] DecidableEq, Repr

/-- Workflow variables used in the code review guard (`main.tex:282-288`). -/
inductive ReviewVar where
  /-- Merge candidate identifier (`candidate`). -/
  | candidate
  /-- Reviewer status (`status`). -/
  | status
  deriving @[expose] DecidableEq, Repr

/-- Stored values in the code review scenario. -/
inductive ReviewVal where
  /-- Unset / neutral value. -/
  | noneVal
  /-- Merge candidate `pr42`. -/
  | pr42
  /-- Required pre-merge checks passed. -/
  | passed
  /-- Full test suite failed. -/
  | failed
  deriving @[expose] DecidableEq, Repr

/-- Application predicate symbols used in the code review guard. -/
inductive ReviewPred where
  /-- Binary value equality `t₁ = t₂`. -/
  | eqVal
  /-- Unary check `t = passed`. -/
  | eqPassed
  /-- Unary check `t ≠ failed`. -/
  | neFailed
  deriving @[expose] DecidableEq, Repr

/-- Application predicate interpretation for the code review guard. -/
@[expose] def reviewInterp : ReviewPred → List ReviewVal → Bool
  | .eqVal, [v₁, v₂] => decide (v₁ = v₂)
  | .eqPassed, [v] => decide (v = .passed)
  | .neFailed, [v] => decide (v ≠ .failed)
  | _, _ => false

/-- Finite enumeration of `ReviewEvent`. -/
instance instFintypeReviewEvent : Fintype ReviewEvent where
  elems := {.tsend, .trecv, .tfsend, .osend, .orecv, .cdec, .tfrecv}
  complete e := by cases e <;> simp

/-- Lifeline assignment `pid` for Figure 2 (`fig:review-trace`). -/
@[expose] def reviewPid : ReviewEvent → ReviewLifeline
  | .osend => .orchestrator
  | .tsend | .tfsend => .testRunner
  | .trecv | .orecv | .cdec | .tfrecv => .committer

/-- Event classification `kind` for Figure 2 (`fig:review-trace`). -/
@[expose] def reviewKind : ReviewEvent → EventKind ReviewLifeline
  | .tsend | .tfsend | .osend => .send .committer
  | .trecv | .orecv | .tfrecv => .recv
  | .cdec => .choice

/-- Local immediate-successor relation `→` for Figure 2 (`fig:review-trace`). -/
@[expose] def reviewLocalSucc : ReviewEvent → ReviewEvent → Prop
  | .tsend, .tfsend => True
  | .trecv, .orecv => True
  | .orecv, .cdec => True
  | .cdec, .tfrecv => True
  | _, _ => False

/-- Message matching relation `◁` for Figure 2 (`fig:review-trace`). -/
@[expose] def reviewMsg : ReviewEvent → ReviewEvent → Prop
  | .tsend, .trecv => True
  | .osend, .orecv => True
  | .tfsend, .tfrecv => True
  | _, _ => False

/-- Event valuations `val` for Figure 2 (`fig:review-trace`). -/
@[expose] def reviewVal : ReviewEvent → ReviewVar → ReviewVal
  | .osend, .candidate => .pr42
  | .osend, .status => .noneVal
  | .tsend, .candidate => .pr42
  | .tsend, .status => .passed
  | .tfsend, .candidate => .pr42
  | .tfsend, .status => .failed
  | .trecv, .candidate => .noneVal
  | .trecv, .status => .noneVal
  | .orecv, .candidate => .pr42
  | .orecv, .status => .noneVal
  | .cdec, .candidate => .pr42
  | .cdec, .status => .noneVal
  | .tfrecv, .candidate => .pr42
  | .tfrecv, .status => .noneVal

/-- Topological rank corresponding to send-time ordering in Figure 2 (`main.tex:339-346`):
`tsend(0) < trecv(1) < tfsend(2) < osend(3) < orecv(4) < cdec(5) < tfrecv(6)`. -/
@[expose] def reviewRank : ReviewEvent → ℕ
  | .tsend => 0
  | .trecv => 1
  | .tfsend => 2
  | .osend => 3
  | .orecv => 4
  | .cdec => 5
  | .tfrecv => 6

/-- Local 0-based lifeline rank on each lifeline. -/
private def reviewLocalRank : ReviewEvent → ℕ
  | .osend => 0
  | .tsend => 0
  | .tfsend => 1
  | .trecv => 0
  | .orecv => 1
  | .cdec => 2
  | .tfrecv => 3

private theorem reviewLocalRank_inj {A : ReviewLifeline}
    (x y : {e : ReviewEvent // reviewPid e = A})
    (h : reviewLocalRank x.1 = reviewLocalRank y.1) : x = y := by
  rcases x with ⟨ex, hx⟩
  rcases y with ⟨ey, hy⟩
  apply Subtype.ext
  have hpid : reviewPid ex = reviewPid ey := hx.trans hy.symm
  cases ex <;> cases ey <;> simp [reviewPid, reviewLocalRank] at hpid h ⊢

private theorem reviewRank_lt_of_edge {x y : ReviewEvent}
    (h : reviewLocalSucc x y ∨ reviewMsg x y) : reviewRank x < reviewRank y := by
  cases x <;> cases y <;> simp_all [reviewLocalSucc, reviewMsg, reviewRank]

private theorem reviewRank_lt_of_transGen {x y : ReviewEvent}
    (h : Relation.TransGen (fun a b ↦ reviewLocalSucc a b ∨ reviewMsg a b) x y) :
    reviewRank x < reviewRank y := by
  induction h with
  | single hstep => exact reviewRank_lt_of_edge hstep
  | tail _ hstep ih => exact lt_trans ih (reviewRank_lt_of_edge hstep)

/-- Concrete 3-lifeline, 7-event **Message Sequence Chart** formalizing Figure 2
(`fig:review-trace`, `main.tex:322-369`). -/
def reviewMSC : MSC ReviewLifeline ReviewEvent ReviewVar ReviewVal where
  finite_events := inferInstance
  localSucc := reviewLocalSucc
  msg := reviewMsg
  kind := reviewKind
  pid := reviewPid
  val := reviewVal
  localSucc_pid := by
    intro e f h
    cases e <;> cases f <;> simp_all [reviewLocalSucc, reviewPid]
  localSucc_isCovBy := fun A ↦ by
    let lo : LinearOrder {e : ReviewEvent // reviewPid e = A} :=
      LinearOrder.lift' (fun x ↦ reviewLocalRank x.1) (fun x y h ↦ reviewLocalRank_inj x y h)
    refine ⟨lo, fun x y ↦ ?_⟩
    rcases x with ⟨ex, hx⟩
    rcases y with ⟨ey, hy⟩
    change reviewLocalSucc ex ey ↔
      reviewLocalRank ex < reviewLocalRank ey ∧
        ∀ z : {e : ReviewEvent // reviewPid e = A},
          reviewLocalRank ex < reviewLocalRank z.1 →
            ¬ reviewLocalRank z.1 < reviewLocalRank ey
    have hsucc_iff : reviewLocalSucc ex ey ↔ reviewLocalRank ex + 1 = reviewLocalRank ey := by
      cases A <;> cases ex <;> cases ey <;>
        simp_all [reviewPid, reviewLocalSucc, reviewLocalRank]
    rw [hsucc_iff]
    constructor
    · intro heq
      refine ⟨by omega, fun z h1 h2 ↦ by omega⟩
    · rintro ⟨hlt, hno⟩
      by_contra hne
      have hgap : reviewLocalRank ex + 1 < reviewLocalRank ey := by omega
      have hmid : ∃ z : {e : ReviewEvent // reviewPid e = A},
          reviewLocalRank ex < reviewLocalRank z.1 ∧ reviewLocalRank z.1 < reviewLocalRank ey := by
        cases A with
        | orchestrator =>
          cases ex <;> cases ey <;> simp [reviewPid, reviewLocalRank] at hx hy hgap
        | testRunner =>
          cases ex <;> cases ey <;> simp [reviewPid, reviewLocalRank] at hx hy hgap
        | committer =>
          cases ex <;> cases ey <;> simp [reviewPid, reviewLocalRank] at hx hy hgap
          · exact ⟨⟨.orecv, rfl⟩, by decide, by decide⟩
          · exact ⟨⟨.orecv, rfl⟩, by decide, by decide⟩
          · exact ⟨⟨.cdec, rfl⟩, by decide, by decide⟩
      obtain ⟨z, h1, h2⟩ := hmid
      exact hno z h1 h2
  msg_kind_send := by
    intro s r h
    cases s <;> cases r <;> simp_all [reviewMsg, reviewKind, reviewPid]
  msg_kind_recv := by
    intro s r h
    cases s <;> cases r <;> simp_all [reviewMsg, reviewKind]
  msg_pid_ne := by
    intro s r h
    cases s <;> cases r <;> simp_all [reviewMsg, reviewPid]
  recv_unique_send := by
    intro r hr
    cases r with
    | trecv =>
      refine ⟨.tsend, trivial, fun s hs ↦ ?_⟩
      cases s <;> simp_all [reviewMsg]
    | orecv =>
      refine ⟨.osend, trivial, fun s hs ↦ ?_⟩
      cases s <;> simp_all [reviewMsg]
    | tfrecv =>
      refine ⟨.tfsend, trivial, fun s hs ↦ ?_⟩
      cases s <;> simp_all [reviewMsg]
    | tsend | tfsend | osend | cdec => simp [reviewKind] at hr
  send_at_most_one_recv := by
    intro s r₁ r₂ h₁ h₂
    cases s <;> cases r₁ <;> cases r₂ <;> simp_all [reviewMsg]
  acyclic := fun e h ↦ Nat.lt_irrefl _ (reviewRank_lt_of_transGen h)

/-- Initial local stores (all variables unset) for the code review workflow. -/
@[expose] def reviewInitStore : ReviewLifeline → ReviewVar → ReviewVal :=
  fun _ _ ↦ .noneVal

/-- Stateful operational store update `effect` (`main.tex:701, 727`): choice and receive
updates preserve unrelated variables, while `orecv` installs candidate `pr42` and
`tsend`/`tfsend` update the reviewer's test status. -/
@[expose] def reviewEffect : ReviewEvent → (ReviewVar → ReviewVal) → (ReviewVar → ReviewVal)
  | .osend, _ => fun v ↦ match v with | .candidate => .pr42 | .status => .noneVal
  | .tsend, _ => fun v ↦ match v with | .candidate => .pr42 | .status => .passed
  | .tfsend, σ => fun v ↦ match v with | .candidate => σ .candidate | .status => .failed
  | .trecv, σ => σ
  | .orecv, σ => fun v ↦ match v with | .candidate => .pr42 | .status => σ .status
  | .cdec, σ => σ
  | .tfrecv, σ => σ

/-- Helper: `reviewMSC.lastLocal` on each concrete event. -/
private theorem reviewMSC_lastLocal_tsend : reviewMSC.lastLocal .tsend = none := by
  rw [reviewMSC.lastLocal_eq_none_iff]
  intro f hlt
  obtain ⟨g, hsucc, _⟩ := reviewMSC.localLt_iff_exists_localSucc_le.mp hlt
  cases g <;> cases hsucc

private theorem reviewMSC_lastLocal_osend : reviewMSC.lastLocal .osend = none := by
  rw [reviewMSC.lastLocal_eq_none_iff]
  intro f hlt
  obtain ⟨g, hsucc, _⟩ := reviewMSC.localLt_iff_exists_localSucc_le.mp hlt
  cases g <;> cases hsucc

private theorem reviewMSC_lastLocal_trecv : reviewMSC.lastLocal .trecv = none := by
  rw [reviewMSC.lastLocal_eq_none_iff]
  intro f hlt
  obtain ⟨g, hsucc, _⟩ := reviewMSC.localLt_iff_exists_localSucc_le.mp hlt
  cases g <;> cases hsucc

private theorem reviewMSC_lastLocal_tfsend : reviewMSC.lastLocal .tfsend = some .tsend :=
  reviewMSC.lastLocal_eq_some_iff_localSucc.mpr trivial

private theorem reviewMSC_lastLocal_orecv : reviewMSC.lastLocal .orecv = some .trecv :=
  reviewMSC.lastLocal_eq_some_iff_localSucc.mpr trivial

private theorem reviewMSC_lastLocal_cdec : reviewMSC.lastLocal .cdec = some .orecv :=
  reviewMSC.lastLocal_eq_some_iff_localSucc.mpr trivial

private theorem reviewMSC_lastLocal_tfrecv : reviewMSC.lastLocal .tfrecv = some .cdec :=
  reviewMSC.lastLocal_eq_some_iff_localSucc.mpr trivial

/-- The stateful code-review `reviewEffect` is compatible with `reviewMSC.val`. -/
theorem reviewEffect_consistent :
    EffectConsistent reviewMSC reviewInitStore reviewEffect := by
  rw [effectConsistent_iff]
  intro e
  cases e with
  | osend =>
    rw [reviewMSC_lastLocal_osend]
    funext v; cases v <;> rfl
  | tsend =>
    rw [reviewMSC_lastLocal_tsend]
    funext v; cases v <;> rfl
  | tfsend =>
    rw [reviewMSC_lastLocal_tfsend]
    funext v; cases v <;> rfl
  | trecv =>
    rw [reviewMSC_lastLocal_trecv]
    funext v; cases v <;> rfl
  | orecv =>
    rw [reviewMSC_lastLocal_orecv]
    funext v; cases v <;> rfl
  | cdec =>
    rw [reviewMSC_lastLocal_cdec]
    funext v; cases v <;> rfl
  | tfrecv =>
    rw [reviewMSC_lastLocal_tfrecv]
    funext v; cases v <;> rfl

/-- Send-time linear extension of `reviewMSC` (`main.tex:391-394`), in which the failure
send `tfsend` appears *before* the merge choice `cdec`. -/
@[expose] def reviewLinearExt : List ReviewEvent :=
  [.tsend, .trecv, .tfsend, .osend, .orecv, .cdec, .tfrecv]

private theorem reviewRank_le_of_causalLe {x y : ReviewEvent}
    (h : reviewMSC.causalLe x y) : reviewRank x ≤ reviewRank y := by
  exact reviewMSC.causalLe_induction (P := fun z ↦ reviewRank x ≤ reviewRank z) le_rfl
    (fun _ _ _ hedge ih ↦ ih.trans (Nat.le_of_lt (reviewRank_lt_of_edge hedge))) h

private theorem reviewRank_getElem_reviewLinearExt (i : Fin reviewLinearExt.length) :
    reviewRank reviewLinearExt[i] = i.1 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl

/-- `reviewLinearExt` is a valid linear extension of `reviewMSC`. -/
theorem reviewLinearExt_isLinearExtension :
    reviewMSC.IsLinearExtension reviewLinearExt := by
  rw [reviewMSC.isLinearExtension_iff, reviewMSC.isCausalPrefix_iff]
  have hall : ∀ e : ReviewEvent, e ∈ reviewLinearExt := by
    intro e
    cases e <;> simp [reviewLinearExt]
  refine ⟨⟨by decide, fun x y _ hxy ↦ ⟨hall x, fun i j hi hj ↦ ?_⟩⟩, hall⟩
  have hle : reviewRank x ≤ reviewRank y := reviewRank_le_of_causalLe hxy
  rw [← hi, ← hj, reviewRank_getElem_reviewLinearExt i,
    reviewRank_getElem_reviewLinearExt j] at hle
  exact hle

/-- The CPL candidate-identity condition `@TestRunner.candidate = candidate`
(`main.tex:282, 387`). -/
@[expose] def candidateMatchFormula : Formula ReviewLifeline ReviewVar ReviewPred :=
  .atom ⟨.eqVal, [.atField .testRunner .candidate, .localVar .candidate]⟩

/-- The CPL temporal test-status condition `@TestRunner(status ≠ failed S status = passed)`
(`main.tex:286-288, 383`). -/
@[expose] def testsPassedFormula : Formula ReviewLifeline ReviewVar ReviewPred :=
  .atLifeline .testRunner
    (.since (.atom ⟨.neFailed, [.localVar .status]⟩)
            (.atom ⟨.eqPassed, [.localVar .status]⟩))

/-- The combined Committer merge guard for the TestRunner check in Figure 2
(`main.tex:381-389`). -/
@[expose] def reviewGuard : Formula ReviewLifeline ReviewVar ReviewPred :=
  .and candidateMatchFormula testsPassedFormula

private theorem not_causalLe_tfsend_cdec : ¬ reviewMSC.causalLe .tfsend .cdec := by
  have hclosed : ∀ y : ReviewEvent, reviewMSC.causalLe .tfsend y →
      y = .tfsend ∨ y = .tfrecv := by
    intro y h
    exact reviewMSC.causalLe_induction (P := fun z ↦ z = .tfsend ∨ z = .tfrecv) (Or.inl rfl)
      (fun b c _ hedge ih ↦ by
        rcases ih with rfl | rfl <;> cases c <;>
          simp_all [reviewMSC, reviewLocalSucc, reviewMsg]) h
  intro h
  rcases hclosed .cdec h with h1 | h2
  · cases h1
  · cases h2

/-- At the merge choice event `cdec`, the latest causally visible `TestRunner` event is
`tsend` (the required-check pass), NOT `tfsend` (which has not yet arrived)
(`main.tex:378-381`). -/
theorem reviewMSC_lastVisible_testRunner_cdec :
    reviewMSC.lastVisible .testRunner .cdec = some .tsend := by
  rw [reviewMSC.lastVisible_eq_some_iff]
  have htsend_cdec : reviewMSC.causalLe .tsend .cdec := by
    have h1 : reviewMSC.causalLe .tsend .trecv := reviewMSC.causalLe_of_msg trivial
    have h2 : reviewMSC.causalLe .trecv .orecv := reviewMSC.causalLe_of_localSucc trivial
    have h3 : reviewMSC.causalLe .orecv .cdec := reviewMSC.causalLe_of_localSucc trivial
    exact reviewMSC.causalLe_trans h1 (reviewMSC.causalLe_trans h2 h3)
  refine ⟨rfl, htsend_cdec, fun g hg hgc ↦ ?_⟩
  cases g with
  | tsend => exact reviewMSC.localLe_refl .tsend
  | tfsend => exact (not_causalLe_tfsend_cdec hgc).elim
  | trecv | osend | orecv | cdec | tfrecv => simp [reviewMSC, reviewPid] at hg

/-- Once the late failure update arrives at `tfrecv`, the latest causally visible
`TestRunner` event becomes `tfsend`. -/
theorem reviewMSC_lastVisible_testRunner_tfrecv :
    reviewMSC.lastVisible .testRunner .tfrecv = some .tfsend := by
  rw [reviewMSC.lastVisible_eq_some_iff]
  refine ⟨rfl, reviewMSC.causalLe_of_msg trivial, fun g hg _ ↦ ?_⟩
  cases g with
  | tsend => exact reviewMSC.localLe_of_localSucc trivial
  | tfsend => exact reviewMSC.localLe_refl .tfsend
  | trecv | osend | orecv | cdec | tfrecv => simp [reviewMSC, reviewPid] at hg

/-- At the merge choice event `cdec`, the Committer's CPL guard holds denotationally
(`main.tex:381-389`). -/
theorem reviewGuard_holds_at_cdec :
    reviewMSC.Satisfies reviewInterp .cdec reviewGuard := by
  rw [reviewGuard, reviewMSC.satisfies_and_iff]
  constructor
  · rw [candidateMatchFormula, reviewMSC.satisfies_atom_iff,
      evalAtom_eq_of_mapM_some reviewInterp (vals := [.pr42, .pr42])]
    · rfl
    · simp only [List.mapM_cons, List.mapM_nil, MSC.evalTerm_atField,
        MSC.evalTerm_localVar, reviewMSC_lastVisible_testRunner_cdec, Option.map_some]
      rfl
  · rw [testsPassedFormula, reviewMSC.satisfies_atLifeline_iff]
    refine ⟨.tsend, reviewMSC_lastVisible_testRunner_cdec, ?_⟩
    rw [reviewMSC.satisfies_since_iff]
    left
    rw [reviewMSC.satisfies_atom_iff,
      evalAtom_eq_of_mapM_some reviewInterp (vals := [.passed])]
    · rfl
    · simp only [List.mapM_cons, List.mapM_nil, MSC.evalTerm_localVar]
      rfl

/-- After the late failure arrives at `tfrecv`, the Committer's CPL guard no longer holds. -/
theorem reviewGuard_fails_at_tfrecv :
    ¬ reviewMSC.Satisfies reviewInterp .tfrecv reviewGuard := by
  intro hsat
  rw [reviewGuard, reviewMSC.satisfies_and_iff] at hsat
  have htests := hsat.2
  rw [testsPassedFormula, reviewMSC.satisfies_atLifeline_iff] at htests
  obtain ⟨fMax, hfMax, hsince⟩ := htests
  rw [reviewMSC_lastVisible_testRunner_tfrecv] at hfMax
  cases hfMax
  rw [reviewMSC.satisfies_since_iff] at hsince
  rcases hsince with hpass | ⟨hnefail, _⟩
  · rw [reviewMSC.satisfies_atom_iff,
      evalAtom_eq_of_mapM_some reviewInterp (vals := [.failed])] at hpass
    · cases hpass
    · simp only [List.mapM_cons, List.mapM_nil, MSC.evalTerm_localVar]
      rfl
  · rw [reviewMSC.satisfies_atom_iff,
      evalAtom_eq_of_mapM_some reviewInterp (vals := [.failed])] at hnefail
    · cases hnefail
    · simp only [List.mapM_cons, List.mapM_nil, MSC.evalTerm_localVar]
      rfl

/-- The online monitor running along `reviewLinearExt` (where `tfsend` precedes `cdec`)
evaluates `reviewGuard` to `true` at `cdec` (via **Theorem 1**). -/
theorem reviewMonitor_eval_cdec :
    evalAtEvent reviewMSC {reviewGuard} reviewInterp reviewInitStore reviewEffect
      reviewLinearExt reviewLinearExt_isLinearExtension .cdec reviewGuard = true :=
  (monitor_correctness_at_event reviewMSC {reviewGuard} reviewInterp reviewInitStore
    reviewEffect reviewEffect_consistent reviewLinearExt
    reviewLinearExt_isLinearExtension .cdec (Finset.mem_singleton_self _)).mpr
    reviewGuard_holds_at_cdec

/-- The online monitor running along `reviewLinearExt` evaluates `reviewGuard` to `false`
at `tfrecv` once the failure update arrives (via **Theorem 1**). -/
theorem reviewMonitor_eval_tfrecv :
    evalAtEvent reviewMSC {reviewGuard} reviewInterp reviewInitStore reviewEffect
      reviewLinearExt reviewLinearExt_isLinearExtension .tfrecv reviewGuard = false := by
  have hcorr := monitor_correctness_at_event reviewMSC {reviewGuard} reviewInterp
    reviewInitStore reviewEffect reviewEffect_consistent reviewLinearExt
    reviewLinearExt_isLinearExtension .tfrecv (Finset.mem_singleton_self _)
  cases hev : evalAtEvent reviewMSC {reviewGuard} reviewInterp reviewInitStore reviewEffect
      reviewLinearExt reviewLinearExt_isLinearExtension .tfrecv reviewGuard with
  | false => rfl
  | true => exact (reviewGuard_fails_at_tfrecv (hcorr.mp hev)).elim

/-- Joint non-vacuity witness for **Definition 5** (`CoherentPreEval`) and **Lemma 1**
(`local_evaluation`) on the non-degenerate 3-lifeline, 7-event code review MSC at `cdec`. -/
theorem coherentPreEval_nonvacuous :
    ∃ st : MonitorState ReviewLifeline ReviewVar ReviewPred ReviewVal,
      CoherentPreEval reviewMSC {reviewGuard} reviewInterp .committer .cdec st ∧
      evalFormula reviewInterp .committer st reviewGuard = true := by
  let i : Fin reviewLinearExt.length := ⟨5, by decide⟩
  have hget : reviewLinearExt[i] = .cdec := rfl
  have hcoh := coherentPreEval_at_step reviewMSC {reviewGuard} reviewInterp reviewInitStore
    reviewEffect reviewEffect_consistent reviewLinearExt reviewLinearExt_isLinearExtension i
    (A := .committer) (by rfl)
  rw [hget] at hcoh
  refine ⟨_, hcoh, ?_⟩
  exact (local_evaluation reviewMSC {reviewGuard} reviewInterp (A := .committer) rfl hcoh
    (mem_sub_of_mem (Finset.mem_singleton_self _))).mpr reviewGuard_holds_at_cdec

/-- Joint non-vacuity witness for **Lemma 2** (`monitor_invariants`) and **Theorem 1**
(`monitor_correctness`) on the non-degenerate 3-lifeline, 7-event code review MSC,
showing both a true verdict (`cdec`) and a false verdict (`tfrecv`). -/
theorem monitor_correctness_nonvacuous :
    EffectConsistent reviewMSC reviewInitStore reviewEffect ∧
    reviewMSC.IsLinearExtension reviewLinearExt ∧
    evalAtEvent reviewMSC {reviewGuard} reviewInterp reviewInitStore reviewEffect
      reviewLinearExt reviewLinearExt_isLinearExtension .cdec reviewGuard = true ∧
    evalAtEvent reviewMSC {reviewGuard} reviewInterp reviewInitStore reviewEffect
      reviewLinearExt reviewLinearExt_isLinearExtension .tfrecv reviewGuard = false :=
  ⟨reviewEffect_consistent, reviewLinearExt_isLinearExtension,
    reviewMonitor_eval_cdec, reviewMonitor_eval_tfrecv⟩

end Papers.arxiv_2605_20923
