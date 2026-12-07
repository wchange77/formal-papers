module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh-Hai Tran, Igor Konnov, Josef Widder,
   "A case study on parametric verification of failure detectors", arXiv:2112.08826,
   https://arxiv.org/abs/2112.08826, DOI: https://doi.org/10.46298/lmcs-19(1:17)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08826.CutoffVerification

/-!
# One-Sender / One-Receiver Reduction for the Chandra–Toueg Failure Detector

This module formalizes, proved under standard Lean axioms, the one-sender / one-receiver
abstraction of the 2-process Chandra–Toueg failure detector (`forte21/encoding.tex` §7.1), proves
exact trace equivalence with 2-process partial-synchrony runs of `chandraTouegAlg timeoutInit`,
lifts the equivalence to all `N ≥ 2` via `CutoffVerification`, and verifies Strong Accuracy,
Eventual Strong Accuracy, and Strong Completeness directly on the reduced one-sender /
one-receiver system (`arXiv:2112.08826v1`).

## Main declarations

- **One-sender / one-receiver transition system**: `OneSenderOneReceiverState`, `osorInit`,
  `osorProj`, `OSORCorrectS`, `OSORCorrectR`, `OSORSuspected`, `osorSAAtom`, `osorSAFormula`,
  `osorESAFormula`, `osorSCAtom`, `osorSCFormula`, `OSORSchedStep`, `OSORSndStep`, `OSORRcvStep`,
  `OSORCompStep`, `IsOSORTimedSubroundRun`, `OSORHoldsPS1`, `OSORHoldsPS2`,
  `IsAdmissibleOSORPartialSyncSubround`, `IsAdmissibleOSORPartialSync`.
- **Projection, lifting, and trace equivalence**: `osorProj_isAdmissibleOSORPartialSyncSubround`,
  `osorLift_isAdmissiblePartialSyncSubround`, `traceEquiv_two_osor_partialSync`.
- **End-to-end cutoffs, verification, and non-vacuity**: `ct_osor_strongCompleteness_cutoff`,
  `ct_osor_eventuallyStrongAccuracy_cutoff`, `ct_osor_strongAccuracy_cutoff`,
  `ct_osor_strongAccuracy`, `ct_osor_eventualStrongAccuracy`, `ct_osor_strongCompleteness`,
  `exists_ct_osor_partialSync_run`.

## Source correspondence

- `forte21/encoding.tex` §7.1: `\label{eq:simpleSA}`, `\label{eq:simpleSC}`
  and the one-sender / one-receiver abstraction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

/-! ### One-sender / one-receiver system (`forte21/encoding.tex` §7.1) -/

section OneSenderOneReceiverSystem

/-- Reduced global configuration for the one-sender / one-receiver abstraction of 2-process
Chandra–Toueg (`0` = sender, `1` = receiver, retaining only channel `0 → 1` and receiver state). -/
@[ext]
structure OneSenderOneReceiverState where
  /-- Program counter of the sender. -/
  sPc : CTLoc
  /-- Program counter of the receiver. -/
  rPc : CTLoc
  /-- Messages received by the receiver from the sender. -/
  rRcvd : Set Unit
  /-- Receiver's local datum (`timeout`, `suspected`, `waitingTime`) for the sender. -/
  rDatum : CTDatum
  /-- Age-tagged message buffer from sender to receiver. -/
  buf01 : Set (Unit × ℕ)
  /-- Activation flag of the sender for the current round. -/
  sActive : Bool
  /-- Activation flag of the receiver for the current round. -/
  rActive : Bool

/-- Initial state of the one-sender / one-receiver system with initial timeout `timeoutInit`. -/
def osorInit (timeoutInit : ℕ) : OneSenderOneReceiverState where
  sPc := .sendAlive
  rPc := .sendAlive
  rRcvd := ∅
  rDatum := ⟨timeoutInit, false, 0⟩
  buf01 := ∅
  sActive := false
  rActive := false

/-- Definitional unfolding of `osorInit`. -/
lemma osorInit_def (timeoutInit : ℕ) :
    osorInit timeoutInit = ⟨.sendAlive, .sendAlive, ∅, ⟨timeoutInit, false, 0⟩, ∅, false, false⟩ :=
  rfl

/-- Projection from a 2-process Chandra–Toueg configuration to `OneSenderOneReceiverState`. -/
def osorProj (κ : TimedConfig CTLoc Unit CTDatum 2) : OneSenderOneReceiverState where
  sPc := (κ.lstate 0).pc
  rPc := (κ.lstate 1).pc
  rRcvd := (κ.lstate 1).rcvd 0
  rDatum := (κ.lstate 1).lvar 0
  buf01 := κ.buf 0 1
  sActive := κ.active 0
  rActive := κ.active 1

/-- Definitional unfolding of `osorProj`. -/
lemma osorProj_def (κ : TimedConfig CTLoc Unit CTDatum 2) :
    osorProj κ = ⟨(κ.lstate 0).pc, (κ.lstate 1).pc, (κ.lstate 1).rcvd 0, (κ.lstate 1).lvar 0,
      κ.buf 0 1, κ.active 0, κ.active 1⟩ :=
  rfl

@[simp]
theorem osorProj_globalInit (timeoutInit : ℕ) :
    osorProj (globalInit (chandraTouegAlg timeoutInit) 2) = osorInit timeoutInit := rfl

/-- Sender correctness predicate (`Correct(1)` in 1-indexed notation). -/
def OSORCorrectS (σ : OneSenderOneReceiverState) : Prop := σ.sPc ≠ .crashed

/-- Receiver correctness predicate (`Correct(2)` in 1-indexed notation). -/
def OSORCorrectR (σ : OneSenderOneReceiverState) : Prop := σ.rPc ≠ .crashed

/-- Suspicion predicate (`Suspected(2, 1)` in 1-indexed notation). -/
def OSORSuspected (σ : OneSenderOneReceiverState) : Prop := σ.rDatum.suspected = true

/-- State-level Strong Accuracy atom in the one-sender / one-receiver system. -/
def osorSAAtom : LTL.Formula (OneSenderOneReceiverState → Prop) :=
  ((LTL.Formula.atom OSORCorrectS).and (LTL.Formula.atom OSORCorrectR)).imp
    (LTL.Formula.atom OSORSuspected).neg

/-- Reduced Strong Accuracy property (`eq:simpleSA`) on `OneSenderOneReceiverState`. -/
def osorSAFormula : LTL.Formula (OneSenderOneReceiverState → Prop) := osorSAAtom.always

/-- Reduced Eventual Strong Accuracy property (`eq:simpleESA`) on `OneSenderOneReceiverState`. -/
def osorESAFormula : LTL.Formula (OneSenderOneReceiverState → Prop) :=
  osorSAAtom.always.eventually

/-- State-level Strong Completeness atom in the one-sender / one-receiver system. -/
def osorSCAtom : LTL.Formula (OneSenderOneReceiverState → Prop) :=
  ((LTL.Formula.atom OSORCorrectS).neg.and (LTL.Formula.atom OSORCorrectR)).imp
    (LTL.Formula.atom OSORSuspected)

/-- Reduced Strong Completeness property (`eq:simpleSC`) on `OneSenderOneReceiverState`. -/
def osorSCFormula : LTL.Formula (OneSenderOneReceiverState → Prop) :=
  osorSCAtom.always.eventually

@[simp]
theorem satisfies_osorSAFormula_iff (π : ℕ → OneSenderOneReceiverState) :
    LTL.Formula.Satisfies stateVal π osorSAFormula ↔
      ∀ t, OSORCorrectS (π t) ∧ OSORCorrectR (π t) → ¬ OSORSuspected (π t) := by
  simp [osorSAFormula, osorSAAtom]

@[simp]
theorem satisfies_osorESAFormula_iff (π : ℕ → OneSenderOneReceiverState) :
    LTL.Formula.Satisfies stateVal π osorESAFormula ↔
      ∃ t₀, ∀ t ≥ t₀, OSORCorrectS (π t) ∧ OSORCorrectR (π t) → ¬ OSORSuspected (π t) := by
  rw [osorESAFormula, LTL.Formula.satisfies_eventually_always]
  simp [osorSAAtom]

@[simp]
theorem satisfies_osorSCFormula_iff (π : ℕ → OneSenderOneReceiverState) :
    LTL.Formula.Satisfies stateVal π osorSCFormula ↔
      ∃ t₀, ∀ t ≥ t₀, ¬ OSORCorrectS (π t) ∧ OSORCorrectR (π t) → OSORSuspected (π t) := by
  rw [osorSCFormula, LTL.Formula.satisfies_eventually_always]
  simp [osorSCAtom]

@[simp] theorem isNextFree_osorSAFormula : IsNextFree osorSAFormula := by
  simp [osorSAFormula, osorSAAtom]

@[simp] theorem isNextFree_osorESAFormula : IsNextFree osorESAFormula := by
  simp [osorESAFormula, osorSAAtom]

@[simp] theorem isNextFree_osorSCFormula : IsNextFree osorSCFormula := by
  simp [osorSCFormula, osorSCAtom]

/-- `Schedule` sub-round transition for the one-sender / one-receiver system. -/
def OSORSchedStep (σ σ' : OneSenderOneReceiverState) : Prop :=
  σ.sActive = false ∧ σ.rActive = false ∧
    (σ'.sPc = σ.sPc ∨ (σ.sPc ≠ .crashed ∧ σ'.sPc = .crashed)) ∧
    (σ'.sPc = .crashed → σ'.sActive = false) ∧
    (σ'.rPc = σ.rPc ∨ (σ.rPc ≠ .crashed ∧ σ'.rPc = .crashed)) ∧
    σ'.rRcvd = σ.rRcvd ∧ σ'.rDatum = σ.rDatum ∧
    (σ'.rPc = .crashed → σ'.rActive = false) ∧
    (σ'.rPc ≠ .crashed → σ'.buf01 = incBufAges σ.buf01) ∧
    (σ'.rPc = .crashed → σ'.buf01 = ∅)

/-- `Send` sub-round transition for the one-sender / one-receiver system: sender transmits `"alive"`
to `buf01` while receiver advances Task 1 locally without sending a message. -/
def OSORSndStep (σ σ' : OneSenderOneReceiverState) : Prop :=
  (if σ.sActive = true ∧ σ.sPc = .sendAlive then
    σ'.sPc = .rcvAlive ∧ σ'.sActive = false ∧ ((), 0) ∉ σ.buf01 ∧
      σ'.buf01 = {((), 0)} ∪ σ.buf01
  else σ'.sPc = σ.sPc ∧ σ'.sActive = σ.sActive ∧ σ'.buf01 = σ.buf01) ∧
  (if σ.rActive = true ∧ σ.rPc = .sendAlive then
    σ'.rPc = .rcvAlive ∧ σ'.rRcvd = σ.rRcvd ∧
      σ'.rDatum = ctNextVal .sendAlive ∅ σ.rDatum ∧ σ'.rActive = false
  else σ'.rPc = σ.rPc ∧ σ'.rRcvd = σ.rRcvd ∧ σ'.rDatum = σ.rDatum ∧ σ'.rActive = σ.rActive)

/-- `Receive` sub-round transition for the one-sender / one-receiver system: sender does nothing
in Task 3, while receiver delivers `S₀ ⊆ buf01` from the sender. -/
def OSORRcvStep (σ σ' : OneSenderOneReceiverState) : Prop :=
  (if σ.sActive = true ∧ σ.sPc = .rcvAlive then
    σ'.sPc = .checkTimeout ∧ σ'.sActive = false
  else σ'.sPc = σ.sPc ∧ σ'.sActive = σ.sActive) ∧
  (if σ.rActive = true ∧ σ.rPc = .rcvAlive then
    σ'.rPc = .checkTimeout ∧ σ'.rActive = false ∧
      ∃ S₀ : Set (Unit × ℕ), S₀ ∩ σ'.buf01 = ∅ ∧ σ'.buf01 ∪ S₀ = σ.buf01 ∧
        σ'.rRcvd = σ.rRcvd ∪ detagMsgs S₀ ∧
        σ'.rDatum = ctNextVal .rcvAlive (detagMsgs S₀) σ.rDatum
  else σ'.rPc = σ.rPc ∧ σ'.rRcvd = σ.rRcvd ∧ σ'.rDatum = σ.rDatum ∧
    σ'.rActive = σ.rActive ∧ σ'.buf01 = σ.buf01)

/-- `Comp` sub-round transition for the one-sender / one-receiver system. -/
def OSORCompStep (σ σ' : OneSenderOneReceiverState) : Prop :=
  (if σ.sActive = true ∧ σ.sPc = .checkTimeout then
    σ'.sPc = .sendAlive ∧ σ'.sActive = false
  else σ'.sPc = σ.sPc ∧ σ'.sActive = σ.sActive) ∧
  (if σ.rActive = true ∧ σ.rPc = .checkTimeout then
    σ'.rPc = .sendAlive ∧ σ'.rRcvd = σ.rRcvd ∧
      σ'.rDatum = ctNextVal .checkTimeout ∅ σ.rDatum ∧ σ'.rActive = false
  else σ'.rPc = σ.rPc ∧ σ'.rRcvd = σ.rRcvd ∧ σ'.rDatum = σ.rDatum ∧ σ'.rActive = σ.rActive) ∧
  σ'.buf01 = σ.buf01

/-- Age-tagged sub-round execution in the one-sender / one-receiver system. -/
def IsOSORTimedSubroundRun (timeoutInit : ℕ) (σ : ℕ → OneSenderOneReceiverState) : Prop :=
  σ 0 = osorInit timeoutInit ∧
    ∀ k, OSORSchedStep (σ (4 * k)) (σ (4 * k + 1)) ∧
      OSORSndStep (σ (4 * k + 1)) (σ (4 * k + 2)) ∧
      OSORRcvStep (σ (4 * k + 2)) (σ (4 * k + 3)) ∧
      OSORCompStep (σ (4 * k + 3)) (σ (4 * k + 4))

/-- Message-delay constraint `(PS1)` on channel `0 → 1` in the one-sender / one-receiver system. -/
def OSORHoldsPS1 (Δ : ℕ) (σ : ℕ → OneSenderOneReceiverState) : Prop :=
  ∀ k : ℕ, 0 < k → (σ (4 * k - 2)).rActive = true → (σ (4 * k - 2)).rPc = .rcvAlive →
    ∀ age, ((), age) ∈ (σ (4 * k - 1)).buf01 → age < Δ

/-- Relative-speed constraint `(PS2)` for sender and receiver in the one-sender / one-receiver
system. -/
def OSORHoldsPS2 (Φ : ℕ) (σ : ℕ → OneSenderOneReceiverState) : Prop :=
  (∀ k : ℕ, 0 < k →
    (∀ l, 4 * k - 3 ≤ l → l ≤ 4 * (k + Φ) → (σ l).sPc ≠ .crashed) →
    ∃ t, 4 * k - 3 ≤ t ∧ t ≤ 4 * (k + Φ) ∧ (σ t).sActive = true ∧ (σ t).sPc ≠ .crashed) ∧
  (∀ k : ℕ, 0 < k →
    (∀ l, 4 * k - 3 ≤ l → l ≤ 4 * (k + Φ) → (σ l).rPc ≠ .crashed) →
    ∃ t, 4 * k - 3 ≤ t ∧ t ≤ 4 * (k + Φ) ∧ (σ t).rActive = true ∧ (σ t).rPc ≠ .crashed)

/-- Direct sub-round partial-synchrony run in the one-sender / one-receiver system. -/
def IsAdmissibleOSORPartialSyncSubround (timeoutInit Δ Φ : ℕ)
    (σ : ℕ → OneSenderOneReceiverState) : Prop :=
  IsOSORTimedSubroundRun timeoutInit σ ∧ OSORHoldsPS1 Δ σ ∧ OSORHoldsPS2 Φ σ

/-- Stuttered partial-synchrony admissible run in the one-sender / one-receiver system. -/
def IsAdmissibleOSORPartialSync (timeoutInit Δ Φ : ℕ)
    (σ : ℕ → OneSenderOneReceiverState) : Prop :=
  σ 0 = osorInit timeoutInit ∧
    ∃ σ', StutterEquiv σ σ' ∧ IsAdmissibleOSORPartialSyncSubround timeoutInit Δ Φ σ'

theorem isAdmissibleOSORPartialSync_of_subround {timeoutInit Δ Φ : ℕ}
    {σ : ℕ → OneSenderOneReceiverState}
    (h : IsAdmissibleOSORPartialSyncSubround timeoutInit Δ Φ σ) :
    IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ :=
  ⟨h.1.1, σ, StutterEquiv.refl σ, h⟩

theorem forall_isAdmissibleOSORPartialSync_iff_subround {AP : Type*} (timeoutInit Δ Φ : ℕ)
    (val : OneSenderOneReceiverState → AP → Prop) {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ → LTL.Formula.Satisfies val σ φ) ↔
      (∀ σ', IsAdmissibleOSORPartialSyncSubround timeoutInit Δ Φ σ' →
        LTL.Formula.Satisfies val σ' φ) :=
  ⟨fun h σ' hs ↦ h σ' (isAdmissibleOSORPartialSync_of_subround hs), fun h _ ha ↦ by
    obtain ⟨σ', hse, hs⟩ := ha.2
    exact (hxf.satisfies_congr_of_stutterEquiv_trace val hse).mpr (h σ' hs)⟩

section OSORProjectionAndLifting

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, hi⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private lemma osorProj_schedStep {timeoutInit : ℕ} {κ κ' : TimedConfig CTLoc Unit CTDatum 2}
    (h : SchedStepT (chandraTouegAlg timeoutInit) κ κ') :
    OSORSchedStep (osorProj κ) (osorProj κ') := by
  rcases h with ⟨hact, hstep, hcr, hage, hclr⟩
  have hs : (κ'.lstate 0).pc = (κ.lstate 0).pc ∨
      ((κ.lstate 0).pc ≠ .crashed ∧ (κ'.lstate 0).pc = .crashed) := by
    rcases hstep 0 with hst | hcrash
    · rw [templateStep_stutter_iff] at hst; exact Or.inl (congrArg (·.pc) hst.symm)
    · rw [templateStep_crash_iff] at hcrash; exact Or.inr ⟨hcrash.1, hcrash.2.1⟩
  have hr : ((κ'.lstate 1).pc = (κ.lstate 1).pc ∨
      ((κ.lstate 1).pc ≠ .crashed ∧ (κ'.lstate 1).pc = .crashed)) ∧
      (κ'.lstate 1).rcvd 0 = (κ.lstate 1).rcvd 0 ∧
      (κ'.lstate 1).lvar 0 = (κ.lstate 1).lvar 0 := by
    rcases hstep 1 with hst | hcrash
    · rw [templateStep_stutter_iff] at hst; exact ⟨Or.inl (congrArg (·.pc) hst.symm),
        congrArg (fun ρ ↦ ρ.rcvd 0) hst.symm, congrArg (fun ρ ↦ ρ.lvar 0) hst.symm⟩
    · rw [templateStep_crash_iff] at hcrash
      exact ⟨Or.inr ⟨hcrash.1, hcrash.2.1⟩, (hcrash.2.2 0).1.symm, (hcrash.2.2 0).2.symm⟩
  exact ⟨hact 0, hact 1, hs, hcr 0, hr.1, hr.2.1, hr.2.2, hcr 1,
    fun hnc ↦ hage 0 1 hnc, fun hc ↦ hclr 1 hc 0⟩

private lemma osorProj_sndStep {timeoutInit : ℕ} {κ κ' : TimedConfig CTLoc Unit CTDatum 2}
    (h : SndStepT (chandraTouegAlg timeoutInit) κ κ') :
    OSORSndStep (osorProj κ) (osorProj κ') := by
  rcases h with ⟨hdis, hena⟩
  constructor
  · by_cases he : ProcEnabled κ 0 (chandraTouegAlg timeoutInit).locSnd
    · obtain ⟨⟨m, hm1, hm2, hst⟩, ha⟩ := hena 0 he
      cases m
      rw [templateStep_csnd_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locSnd, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact ⟨by simpa [osorProj, he.2] using hst.2.1, ha, hm1 1, hm2 1⟩
      · exact False.elim (h' he)
    · obtain ⟨hfrz, hact, hbuf⟩ := hdis 0 he
      rw [templateStep_stutter_iff] at hfrz
      simp only [procEnabled_def, chandraTouegAlg_locSnd, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact False.elim (he h')
      · exact ⟨congrArg (·.pc) hfrz.symm, hact.symm, (hbuf 1).symm⟩
  · by_cases he : ProcEnabled κ 1 (chandraTouegAlg timeoutInit).locSnd
    · obtain ⟨⟨m, _, _, hst⟩, ha⟩ := hena 1 he
      cases m
      rw [templateStep_csnd_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locSnd, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact ⟨by simpa [osorProj, he.2] using hst.2.1, (hst.2.2.2.1 0).symm,
          by simpa [osorProj, he.2] using hst.2.2.2.2 0, ha⟩
      · exact False.elim (h' he)
    · obtain ⟨hfrz, hact, _⟩ := hdis 1 he
      rw [templateStep_stutter_iff] at hfrz
      simp only [procEnabled_def, chandraTouegAlg_locSnd, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact False.elim (he h')
      · exact ⟨congrArg (·.pc) hfrz.symm, congrArg (fun ρ ↦ ρ.rcvd 0) hfrz.symm,
          congrArg (fun ρ ↦ ρ.lvar 0) hfrz.symm, hact.symm⟩

private lemma osorProj_rcvStep {timeoutInit : ℕ} {κ κ' : TimedConfig CTLoc Unit CTDatum 2}
    (h : RcvStepT (chandraTouegAlg timeoutInit) κ κ') :
    OSORRcvStep (osorProj κ) (osorProj κ') := by
  rcases h with ⟨hdis, hena⟩
  constructor
  · by_cases he : ProcEnabled κ 0 (chandraTouegAlg timeoutInit).locRcv
    · obtain ⟨⟨S, _, _, hst⟩, ha⟩ := hena 0 he
      rw [templateStep_crcv_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locRcv, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact ⟨by simpa [osorProj, he.2] using hst.2.1, ha⟩
      · exact False.elim (h' he)
    · obtain ⟨hfrz, hact, _⟩ := hdis 0 he
      rw [templateStep_stutter_iff] at hfrz
      simp only [procEnabled_def, chandraTouegAlg_locRcv, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact False.elim (he h')
      · exact ⟨congrArg (·.pc) hfrz.symm, hact.symm⟩
  · by_cases he : ProcEnabled κ 1 (chandraTouegAlg timeoutInit).locRcv
    · obtain ⟨⟨S, hs1, hs2, hst⟩, ha⟩ := hena 1 he
      rw [templateStep_crcv_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locRcv, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact ⟨by simpa [osorProj, he.2] using hst.2.1, ha, S 0, hs1 0, hs2 0, hst.2.2.2.1 0,
          by simpa [osorProj, he.2] using hst.2.2.2.2 0⟩
      · exact False.elim (h' he)
    · obtain ⟨hfrz, hact, hbuf⟩ := hdis 1 he
      rw [templateStep_stutter_iff] at hfrz
      simp only [procEnabled_def, chandraTouegAlg_locRcv, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact False.elim (he h')
      · exact ⟨congrArg (·.pc) hfrz.symm, congrArg (fun ρ ↦ ρ.rcvd 0) hfrz.symm,
          congrArg (fun ρ ↦ ρ.lvar 0) hfrz.symm, hact.symm, (hbuf 0).symm⟩

private lemma osorProj_compStep {timeoutInit : ℕ} {κ κ' : TimedConfig CTLoc Unit CTDatum 2}
    (h : CompStepT (chandraTouegAlg timeoutInit) κ κ') :
    OSORCompStep (osorProj κ) (osorProj κ') := by
  rcases h with ⟨hena, hdis, hbuf⟩
  refine ⟨?_, ?_, (hbuf 0 1).symm⟩
  · by_cases he : ProcEnabled κ 0 (chandraTouegAlg timeoutInit).locComp
    · obtain ⟨hst, ha⟩ := hena 0 he
      rw [templateStep_comp_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locComp, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact ⟨by simpa [osorProj, he.2] using hst.2.1, ha⟩
      · exact False.elim (h' he)
    · obtain ⟨hst, ha⟩ := hdis 0 he
      rw [templateStep_stutter_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locComp, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact False.elim (he h')
      · exact ⟨congrArg (·.pc) hst.symm, ha⟩
  · by_cases he : ProcEnabled κ 1 (chandraTouegAlg timeoutInit).locComp
    · obtain ⟨hst, ha⟩ := hena 1 he
      rw [templateStep_comp_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locComp, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact ⟨by simpa [osorProj, he.2] using hst.2.1, hst.2.2.2.1 0,
          by simpa [osorProj, he.2] using hst.2.2.2.2 0, ha⟩
      · exact False.elim (h' he)
    · obtain ⟨hst, ha⟩ := hdis 1 he
      rw [templateStep_stutter_iff] at hst
      simp only [procEnabled_def, chandraTouegAlg_locComp, Set.mem_singleton_iff] at he
      split_ifs with h'
      · exact False.elim (he h')
      · exact ⟨congrArg (·.pc) hst.symm, congrArg (fun ρ ↦ ρ.rcvd 0) hst.symm,
          congrArg (fun ρ ↦ ρ.lvar 0) hst.symm, ha⟩

theorem osorProj_isAdmissibleOSORPartialSyncSubround {timeoutInit Δ Φ : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum 2}
    (h : IsAdmissiblePartialSyncSubround (chandraTouegAlg timeoutInit) Δ Φ π) :
    IsAdmissibleOSORPartialSyncSubround timeoutInit Δ Φ (fun t ↦ osorProj (π t)) := by
  rcases h with ⟨hrun, hps1, hps2⟩
  refine ⟨⟨by simp [hrun.1], fun k ↦ ?_⟩, ?_, ?_⟩
  · exact ⟨osorProj_schedStep (hrun.2 k).1, osorProj_sndStep (hrun.2 k).2.1,
      osorProj_rcvStep (hrun.2 k).2.2.1, osorProj_compStep (hrun.2 k).2.2.2⟩
  · intro k hk ha hpc age hmem
    exact hps1 1 k hk ⟨ha, by simp [osorProj] at hpc; simp [hpc]⟩ 0 () age hmem
  · constructor
    · intro k hk hnc
      obtain ⟨t, ht1, ht2, hen⟩ := hps2 0 k hk fun l hl1 hl2 ↦ hnc l hl1 hl2
      refine ⟨t, ht1, ht2, ?_, ?_⟩
      · rcases hen with h1 | h1 | h1 <;> exact h1.1
      · rcases hen with h1 | h1 | h1
        · have := h1.2; simp at this; simp [osorProj, this]
        · have := h1.2; simp at this; simp [osorProj, this]
        · have := h1.2; simp at this; simp [osorProj, this]
    · intro k hk hnc
      obtain ⟨t, ht1, ht2, hen⟩ := hps2 1 k hk fun l hl1 hl2 ↦ hnc l hl1 hl2
      refine ⟨t, ht1, ht2, ?_, ?_⟩
      · rcases hen with h1 | h1 | h1 <;> exact h1.1
      · rcases hen with h1 | h1 | h1
        · have := h1.2; simp at this; simp [osorProj, this]
        · have := h1.2; simp at this; simp [osorProj, this]
        · have := h1.2; simp at this; simp [osorProj, this]

/-- Single `Schedule` lift step constructing a 2-process configuration over an OSOR target state. -/
def osorSchedLiftStep (σn : OneSenderOneReceiverState)
    (κ : TimedConfig CTLoc Unit CTDatum 2) : TimedConfig CTLoc Unit CTDatum 2 where
  lstate i :=
    if i = 0 then ⟨σn.sPc, (κ.lstate 0).rcvd, (κ.lstate 0).lvar⟩
    else ⟨σn.rPc, fun j ↦ if j = 0 then σn.rRcvd else (κ.lstate 1).rcvd 1,
      fun j ↦ if j = 0 then σn.rDatum else (κ.lstate 1).lvar 1⟩
  buf s r :=
    if s = 0 ∧ r = 1 then σn.buf01
    else if (if r = 0 then σn.sPc else σn.rPc) = .crashed then ∅
    else incBufAges (κ.buf s r)
  active i := if i = 0 then σn.sActive else σn.rActive

/-- Single `Send` lift step constructing a 2-process configuration over an OSOR target state. -/
noncomputable def osorSndLiftStep (σn : OneSenderOneReceiverState)
    (κ : TimedConfig CTLoc Unit CTDatum 2) : TimedConfig CTLoc Unit CTDatum 2 where
  lstate i :=
    if i = 0 then
      if κ.active 0 = true ∧ (κ.lstate 0).pc = .sendAlive then
        ⟨σn.sPc, (κ.lstate 0).rcvd, fun q ↦ ctNextVal .sendAlive ∅ ((κ.lstate 0).lvar q)⟩
      else κ.lstate 0
    else
      if κ.active 1 = true ∧ (κ.lstate 1).pc = .sendAlive then
        ⟨σn.rPc, fun j ↦ if j = 0 then σn.rRcvd else (κ.lstate 1).rcvd 1,
          fun j ↦ if j = 0 then σn.rDatum else ctNextVal .sendAlive ∅ ((κ.lstate 1).lvar 1)⟩
      else κ.lstate 1
  buf s r :=
    if s = 0 ∧ r = 1 then σn.buf01
    else if κ.active s = true ∧ (κ.lstate s).pc = .sendAlive then {((), 0)} ∪ κ.buf s r
    else κ.buf s r
  active i := if i = 0 then σn.sActive else σn.rActive

/-- Single `Receive` lift step constructing a 2-process configuration over an OSOR target state. -/
noncomputable def osorRcvLiftStep (σn : OneSenderOneReceiverState)
    (κ : TimedConfig CTLoc Unit CTDatum 2) : TimedConfig CTLoc Unit CTDatum 2 where
  lstate i :=
    if i = 0 then
      if κ.active 0 = true ∧ (κ.lstate 0).pc = .rcvAlive then
        ⟨σn.sPc, fun s ↦ (κ.lstate 0).rcvd s ∪ detagMsgs (κ.buf s 0),
          fun s ↦ ctNextVal .rcvAlive (detagMsgs (κ.buf s 0)) ((κ.lstate 0).lvar s)⟩
      else κ.lstate 0
    else
      if κ.active 1 = true ∧ (κ.lstate 1).pc = .rcvAlive then
        ⟨σn.rPc, fun j ↦ if j = 0 then σn.rRcvd else (κ.lstate 1).rcvd 1 ∪ detagMsgs (κ.buf 1 1),
          fun j ↦ if j = 0 then σn.rDatum else
            ctNextVal .rcvAlive (detagMsgs (κ.buf 1 1)) ((κ.lstate 1).lvar 1)⟩
      else κ.lstate 1
  buf s r :=
    if s = 0 ∧ r = 1 then σn.buf01
    else if κ.active r = true ∧ (κ.lstate r).pc = .rcvAlive then ∅
    else κ.buf s r
  active i := if i = 0 then σn.sActive else σn.rActive

/-- Single `Comp` lift step constructing a 2-process configuration over an OSOR target state. -/
noncomputable def osorCompLiftStep (σn : OneSenderOneReceiverState)
    (κ : TimedConfig CTLoc Unit CTDatum 2) : TimedConfig CTLoc Unit CTDatum 2 where
  lstate i :=
    if i = 0 then
      if κ.active 0 = true ∧ (κ.lstate 0).pc = .checkTimeout then
        ⟨σn.sPc, (κ.lstate 0).rcvd, fun q ↦ ctNextVal .checkTimeout ∅ ((κ.lstate 0).lvar q)⟩
      else κ.lstate 0
    else
      if κ.active 1 = true ∧ (κ.lstate 1).pc = .checkTimeout then
        ⟨σn.rPc, fun j ↦ if j = 0 then σn.rRcvd else (κ.lstate 1).rcvd 1,
          fun j ↦ if j = 0 then σn.rDatum else ctNextVal .checkTimeout ∅ ((κ.lstate 1).lvar 1)⟩
      else κ.lstate 1
  buf s r := if s = 0 ∧ r = 1 then σn.buf01 else κ.buf s r
  active i := if i = 0 then σn.sActive else σn.rActive

/-- Canonical lift of a one-sender / one-receiver execution to a 2-process Chandra–Toueg
execution matching it on `0 → 1` and receiver variables. -/
noncomputable def osorLift (timeoutInit : ℕ) (σ : ℕ → OneSenderOneReceiverState) :
    ℕ → TimedConfig CTLoc Unit CTDatum 2
  | 0 => globalInit (chandraTouegAlg timeoutInit) 2
  | t + 1 => match t % 4 with
    | 0 => osorSchedLiftStep (σ (t + 1)) (osorLift timeoutInit σ t)
    | 1 => osorSndLiftStep (σ (t + 1)) (osorLift timeoutInit σ t)
    | 2 => osorRcvLiftStep (σ (t + 1)) (osorLift timeoutInit σ t)
    | _ => osorCompLiftStep (σ (t + 1)) (osorLift timeoutInit σ t)

private lemma osorProj_osorSchedLiftStep (σn : OneSenderOneReceiverState)
    (κ : TimedConfig CTLoc Unit CTDatum 2) :
    osorProj (osorSchedLiftStep σn κ) = σn := by
  ext <;> simp [osorProj, osorSchedLiftStep]

private lemma osorProj_osorSndLiftStep {σn : OneSenderOneReceiverState}
    {κ : TimedConfig CTLoc Unit CTDatum 2} (h : OSORSndStep (osorProj κ) σn) :
    osorProj (osorSndLiftStep σn κ) = σn := by
  rcases h with ⟨hs, hr⟩
  refine OneSenderOneReceiverState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [osorProj, osorSndLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self]
  · split_ifs at hs with hcs <;> dsimp only [osorProj] at hcs hs
    · simp [hcs]
    · simp [hcs, hs.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.2.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.2.2.1]

private lemma osorProj_osorRcvLiftStep {σn : OneSenderOneReceiverState}
    {κ : TimedConfig CTLoc Unit CTDatum 2} (h : OSORRcvStep (osorProj κ) σn) :
    osorProj (osorRcvLiftStep σn κ) = σn := by
  rcases h with ⟨hs, hr⟩
  refine OneSenderOneReceiverState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [osorProj, osorRcvLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self]
  · split_ifs at hs with hcs <;> dsimp only [osorProj] at hcs hs
    · simp [hcs]
    · simp [hcs, hs.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.2.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.2.2.1]

private lemma osorProj_osorCompLiftStep {σn : OneSenderOneReceiverState}
    {κ : TimedConfig CTLoc Unit CTDatum 2} (h : OSORCompStep (osorProj κ) σn) :
    osorProj (osorCompLiftStep σn κ) = σn := by
  rcases h with ⟨hs, hr, _⟩
  refine OneSenderOneReceiverState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [osorProj, osorCompLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self]
  · split_ifs at hs with hcs <;> dsimp only [osorProj] at hcs hs
    · simp [hcs]
    · simp [hcs, hs.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.2.1]
  · split_ifs at hr with hcr <;> dsimp only [osorProj] at hcr hr
    · simp [hcr]
    · simp [hcr, hr.2.2.1]

private lemma schedStepT_osorSchedLiftStep {timeoutInit : ℕ}
    {σn : OneSenderOneReceiverState} {κ : TimedConfig CTLoc Unit CTDatum 2}
    (h : OSORSchedStep (osorProj κ) σn) :
    SchedStepT (chandraTouegAlg timeoutInit) κ (osorSchedLiftStep σn κ) ∧
      ∀ s r, ((), 0) ∉ (osorSchedLiftStep σn κ).buf s r := by
  rcases h with ⟨ha0, ha1, hs, hcs, hr1, hr2, hr3, hcr, hage, hclr⟩
  dsimp only [osorProj] at ha0 ha1 hs hcs hr1 hr2 hr3 hcr hage hclr
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, fun s r hr ↦ ?_, fun r hr s ↦ ?_⟩,
      fun s r hm ↦ ?_⟩
  · rcases fin2_cases i with rfl | rfl <;> assumption
  · rcases fin2_cases i with rfl | rfl
    · rcases hs with heq | ⟨hnc, hcr'⟩
      · refine Or.inl ?_; rw [templateStep_stutter_iff]; ext j <;> simp [osorSchedLiftStep, heq]
      · refine Or.inr ?_; rw [templateStep_crash_iff]
        exact ⟨hnc, by simp [osorSchedLiftStep, hcr'], fun _ ↦ ⟨by simp [osorSchedLiftStep],
          by simp [osorSchedLiftStep]⟩⟩
    · rcases hr1 with heq | ⟨hnc, hcr'⟩
      · refine Or.inl ?_; rw [templateStep_stutter_iff]
        refine TemplateState.ext (by simp [osorSchedLiftStep, heq]) (funext fun j ↦ ?_)
          (funext fun j ↦ ?_)
        · rcases fin2_cases j with rfl | rfl <;> simp [osorSchedLiftStep, hr2]
        · rcases fin2_cases j with rfl | rfl <;> simp [osorSchedLiftStep, hr3]
      · refine Or.inr ?_; rw [templateStep_crash_iff]
        refine ⟨hnc, by simp [osorSchedLiftStep, hcr'], fun j ↦ ?_⟩
        rcases fin2_cases j with rfl | rfl <;> simp [osorSchedLiftStep, hr2, hr3]
  · rcases fin2_cases i with rfl | rfl
    · simp only [osorSchedLiftStep, ↓reduceIte, chandraTouegAlg_locCrash] at hi ⊢
      exact hcs hi
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        chandraTouegAlg_locCrash] at hi ⊢
      exact hcr hi
  · rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases r with rfl | rfl
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_false,
        chandraTouegAlg_locCrash] at hr ⊢
      simp [hr]
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        chandraTouegAlg_locCrash] at hr ⊢
      exact hage hr
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and,
        chandraTouegAlg_locCrash] at hr ⊢
      simp [hr]
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and,
        chandraTouegAlg_locCrash] at hr ⊢
      simp [hr]
  · rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s with rfl | rfl
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_false,
        chandraTouegAlg_locCrash] at hr ⊢
      simp [hr]
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and,
        chandraTouegAlg_locCrash] at hr ⊢
      simp [hr]
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        chandraTouegAlg_locCrash] at hr ⊢
      exact hclr hr
    · simp only [osorSchedLiftStep, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and,
        chandraTouegAlg_locCrash] at hr ⊢
      simp [hr]
  · dsimp only [osorSchedLiftStep] at hm
    rcases fin2_cases r with rfl | rfl
    · simp only [Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte] at hm
      split_ifs at hm with hcr'
      · simp at hm
      · rw [mem_incBufAges_iff] at hm; obtain ⟨_, _, h0⟩ := hm; omega
    · simp only [Fin.isValue, Fin.reduceEq, and_true, ↓reduceIte] at hm
      split_ifs at hm with h01 hcr'
      · by_cases hc : σn.rPc = .crashed
        · rw [hclr hc] at hm; simp at hm
        · rw [hage hc, mem_incBufAges_iff] at hm; obtain ⟨_, _, h0⟩ := hm; omega
      · simp at hm
      · rw [mem_incBufAges_iff] at hm; obtain ⟨_, _, h0⟩ := hm; omega

private lemma sndStepT_osorSndLiftStep {timeoutInit : ℕ}
    {σn : OneSenderOneReceiverState} {κ : TimedConfig CTLoc Unit CTDatum 2}
    (h : OSORSndStep (osorProj κ) σn) (hno0 : ∀ s r, ((), 0) ∉ κ.buf s r) :
    SndStepT (chandraTouegAlg timeoutInit) κ (osorSndLiftStep σn κ) := by
  rcases h with ⟨hs, hr⟩
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases fin2_cases i with rfl | rfl
    · have hni : ¬ (κ.active 0 = true ∧ (κ.lstate 0).pc = .sendAlive) := by
        simpa [procEnabled_def] using hi
      split_ifs at hs with hc
      · exact False.elim (hni hc)
      dsimp only [osorProj] at hs
      refine ⟨by simp [osorSndLiftStep, hni], by simp [osorSndLiftStep, hs.2.1], fun r ↦ ?_⟩
      rcases fin2_cases r with rfl | rfl <;> simp [osorSndLiftStep, hni, hs.2.2]
    · have hni : ¬ (κ.active 1 = true ∧ (κ.lstate 1).pc = .sendAlive) := by
        simpa [procEnabled_def] using hi
      split_ifs at hr with hc
      · exact False.elim (hni hc)
      dsimp only [osorProj] at hr
      refine ⟨by simp [osorSndLiftStep, hni], by simp [osorSndLiftStep, hr.2.2.2], fun r ↦ ?_⟩
      rcases fin2_cases r with rfl | rfl <;> simp [osorSndLiftStep, hni]
  · rcases fin2_cases i with rfl | rfl
    · have hi' : κ.active 0 = true ∧ (κ.lstate 0).pc = .sendAlive := by
        simpa [procEnabled_def] using hi
      split_ifs at hs with hc
      · refine ⟨⟨(), fun r ↦ hno0 0 r, fun r ↦ ?_, ?_⟩, by simp [osorSndLiftStep, hs.2.1]⟩
        · rcases fin2_cases r with rfl | rfl <;> simp [osorSndLiftStep, hi', hs.2.2.2, osorProj]
        · simp only [templateStep_csnd_iff, chandraTouegAlg_locSnd, Set.mem_singleton_iff,
            chandraTouegAlg_nextLoc, chandraTouegAlg_genMsg, chandraTouegAlg_nextVal]
          refine ⟨hi'.2, ?_, ?_, fun _ ↦ by simp [osorSndLiftStep, hi'],
            fun _ ↦ by simp [osorSndLiftStep, hi']⟩
          · simp [osorSndLiftStep, hi', hs.1]
          · simp [hi'.2]
      · exact False.elim (hc hi')
    · have hi' : κ.active 1 = true ∧ (κ.lstate 1).pc = .sendAlive := by
        simpa [procEnabled_def] using hi
      split_ifs at hr with hc
      · dsimp only [osorProj] at hr
        refine ⟨⟨(), fun r ↦ hno0 1 r, fun r ↦ ?_, ?_⟩, by simp [osorSndLiftStep, hr.2.2.2]⟩
        · rcases fin2_cases r with rfl | rfl <;> simp [osorSndLiftStep, hi']
        · simp only [templateStep_csnd_iff, chandraTouegAlg_locSnd, Set.mem_singleton_iff,
            chandraTouegAlg_nextLoc, chandraTouegAlg_genMsg, chandraTouegAlg_nextVal]
          refine ⟨hi'.2, by simp [osorSndLiftStep, hi', hr.1], by simp [hi'.2],
            fun j ↦ ?_, fun j ↦ ?_⟩
          · rcases fin2_cases j with rfl | rfl <;> simp [osorSndLiftStep, hi', hr.2.1]
          · rcases fin2_cases j with rfl | rfl <;> simp [osorSndLiftStep, hi', hr.2.2.1]
      · exact False.elim (hc hi')

private lemma rcvStepT_osorRcvLiftStep {timeoutInit : ℕ}
    {σn : OneSenderOneReceiverState} {κ : TimedConfig CTLoc Unit CTDatum 2}
    (h : OSORRcvStep (osorProj κ) σn) :
    RcvStepT (chandraTouegAlg timeoutInit) κ (osorRcvLiftStep σn κ) := by
  rcases h with ⟨hs, hr⟩
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases fin2_cases i with rfl | rfl
    · have hni : ¬ (κ.active 0 = true ∧ (κ.lstate 0).pc = .rcvAlive) := by
        simpa [procEnabled_def] using hi
      split_ifs at hs with hc
      · exact False.elim (hni hc)
      dsimp only [osorProj] at hs
      refine ⟨by simp [osorRcvLiftStep, hni], by simp [osorRcvLiftStep, hs.2], fun s ↦ ?_⟩
      rcases fin2_cases s with rfl | rfl <;> simp [osorRcvLiftStep, hni]
    · have hni : ¬ (κ.active 1 = true ∧ (κ.lstate 1).pc = .rcvAlive) := by
        simpa [procEnabled_def] using hi
      split_ifs at hr with hc
      · exact False.elim (hni hc)
      dsimp only [osorProj] at hr
      refine ⟨by simp [osorRcvLiftStep, hni], by simp [osorRcvLiftStep, hr.2.2.2.1], fun s ↦ ?_⟩
      rcases fin2_cases s with rfl | rfl <;> simp [osorRcvLiftStep, hni, hr.2.2.2.2]
  · rcases fin2_cases i with rfl | rfl
    · have hi' : κ.active 0 = true ∧ (κ.lstate 0).pc = .rcvAlive := by
        simpa [procEnabled_def] using hi
      split_ifs at hs with hc
      · refine ⟨⟨fun s ↦ κ.buf s 0, fun s ↦ ?_, fun s ↦ ?_, ?_⟩, by simp [osorRcvLiftStep, hs.2]⟩
        · rcases fin2_cases s with rfl | rfl <;> simp [osorRcvLiftStep, hi']
        · rcases fin2_cases s with rfl | rfl <;> simp [osorRcvLiftStep, hi']
        · simp only [templateStep_crcv_iff, chandraTouegAlg_locRcv, Set.mem_singleton_iff,
            chandraTouegAlg_nextLoc, chandraTouegAlg_genMsg, chandraTouegAlg_nextVal]
          refine ⟨hi'.2, by simp [osorRcvLiftStep, hi', hs.1], by simp [hi'.2],
            fun _ ↦ by simp [osorRcvLiftStep, hi'], fun _ ↦ by simp [osorRcvLiftStep, hi']⟩
      · exact False.elim (hc hi')
    · have hi' : κ.active 1 = true ∧ (κ.lstate 1).pc = .rcvAlive := by
        simpa [procEnabled_def] using hi
      split_ifs at hr with hc
      · dsimp only [osorProj] at hr
        obtain ⟨hr1, hr2, S₀, hS1, hS2, hr3, hr4⟩ := hr
        refine ⟨⟨fun s ↦ if s = 0 then S₀ else κ.buf 1 1, fun s ↦ ?_, fun s ↦ ?_, ?_⟩,
          by simp [osorRcvLiftStep, hr2]⟩
        · rcases fin2_cases s with rfl | rfl <;> simp [osorRcvLiftStep, hi', hS1]
        · rcases fin2_cases s with rfl | rfl <;> simp [osorRcvLiftStep, hi', hS2]
        · simp only [templateStep_crcv_iff, chandraTouegAlg_locRcv, Set.mem_singleton_iff,
            chandraTouegAlg_nextLoc, chandraTouegAlg_genMsg, chandraTouegAlg_nextVal]
          refine ⟨hi'.2, by simp [osorRcvLiftStep, hi', hr1], by simp [hi'.2],
            fun j ↦ ?_, fun j ↦ ?_⟩
          · rcases fin2_cases j with rfl | rfl <;> simp [osorRcvLiftStep, hi', hr3]
          · rcases fin2_cases j with rfl | rfl <;> simp [osorRcvLiftStep, hi', hr4]
      · exact False.elim (hc hi')

private lemma compStepT_osorCompLiftStep {timeoutInit : ℕ}
    {σn : OneSenderOneReceiverState} {κ : TimedConfig CTLoc Unit CTDatum 2}
    (h : OSORCompStep (osorProj κ) σn) :
    CompStepT (chandraTouegAlg timeoutInit) κ (osorCompLiftStep σn κ) := by
  rcases h with ⟨hs, hr, hbuf⟩
  dsimp only [osorProj] at hbuf
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s r ↦ ?_⟩
  · rcases fin2_cases i with rfl | rfl
    · have hi' : κ.active 0 = true ∧ (κ.lstate 0).pc = .checkTimeout := by
        simpa [procEnabled_def] using hi
      split_ifs at hs with hc
      · refine ⟨?_, by simp [osorCompLiftStep, hs.2]⟩
        simp only [templateStep_comp_iff, chandraTouegAlg_locComp, Set.mem_singleton_iff,
          chandraTouegAlg_nextLoc, chandraTouegAlg_genMsg, chandraTouegAlg_nextVal]
        exact ⟨hi'.2, by simp [osorCompLiftStep, hi', hs.1], by simp [hi'.2],
          fun _ ↦ by simp [osorCompLiftStep, hi'], fun _ ↦ by simp [osorCompLiftStep, hi']⟩
      · exact False.elim (hc hi')
    · have hi' : κ.active 1 = true ∧ (κ.lstate 1).pc = .checkTimeout := by
        simpa [procEnabled_def] using hi
      split_ifs at hr with hc
      · dsimp only [osorProj] at hr
        refine ⟨?_, by simp [osorCompLiftStep, hr.2.2.2]⟩
        simp only [templateStep_comp_iff, chandraTouegAlg_locComp, Set.mem_singleton_iff,
          chandraTouegAlg_nextLoc, chandraTouegAlg_genMsg, chandraTouegAlg_nextVal]
        refine ⟨hi'.2, by simp [osorCompLiftStep, hi', hr.1], by simp [hi'.2],
          fun j ↦ ?_, fun j ↦ ?_⟩
        · rcases fin2_cases j with rfl | rfl <;> simp [osorCompLiftStep, hi', hr.2.1]
        · rcases fin2_cases j with rfl | rfl <;> simp [osorCompLiftStep, hi', hr.2.2.1]
      · exact False.elim (hc hi')
  · rcases fin2_cases i with rfl | rfl
    · have hni : ¬ (κ.active 0 = true ∧ (κ.lstate 0).pc = .checkTimeout) := by
        simpa [procEnabled_def] using hi
      split_ifs at hs with hc
      · exact False.elim (hni hc)
      dsimp only [osorProj] at hs
      exact ⟨by simp [osorCompLiftStep, hni], by simp [osorCompLiftStep, hs.2]⟩
    · have hni : ¬ (κ.active 1 = true ∧ (κ.lstate 1).pc = .checkTimeout) := by
        simpa [procEnabled_def] using hi
      split_ifs at hr with hc
      · exact False.elim (hni hc)
      dsimp only [osorProj] at hr
      exact ⟨by simp [osorCompLiftStep, hni], by simp [osorCompLiftStep, hr.2.2.2]⟩
  · rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;>
      simp [osorCompLiftStep, hbuf]

private lemma osorLift_proj_and_run {timeoutInit : ℕ} {σ : ℕ → OneSenderOneReceiverState}
    (hrun : IsOSORTimedSubroundRun timeoutInit σ) :
    (∀ t, osorProj (osorLift timeoutInit σ t) = σ t) ∧
      IsTimedSubroundRun (chandraTouegAlg timeoutInit) (osorLift timeoutInit σ) := by
  have h0_and_step : ∀ k,
      osorProj (osorLift timeoutInit σ (4 * k)) = σ (4 * k) ∧
      osorProj (osorLift timeoutInit σ (4 * k + 1)) = σ (4 * k + 1) ∧
      osorProj (osorLift timeoutInit σ (4 * k + 2)) = σ (4 * k + 2) ∧
      osorProj (osorLift timeoutInit σ (4 * k + 3)) = σ (4 * k + 3) ∧
      SchedStepT (chandraTouegAlg timeoutInit) (osorLift timeoutInit σ (4 * k))
        (osorLift timeoutInit σ (4 * k + 1)) ∧
      SndStepT (chandraTouegAlg timeoutInit) (osorLift timeoutInit σ (4 * k + 1))
        (osorLift timeoutInit σ (4 * k + 2)) ∧
      RcvStepT (chandraTouegAlg timeoutInit) (osorLift timeoutInit σ (4 * k + 2))
        (osorLift timeoutInit σ (4 * k + 3)) ∧
      CompStepT (chandraTouegAlg timeoutInit) (osorLift timeoutInit σ (4 * k + 3))
        (osorLift timeoutInit σ (4 * k + 4)) := by
    intro k
    induction k with
    | zero =>
      have hp0 : osorProj (osorLift timeoutInit σ 0) = σ 0 := by
        simp [osorLift, hrun.1]
      have hk := hrun.2 0
      simp only [Nat.mul_zero, Nat.zero_add] at hk
      have hsch := schedStepT_osorSchedLiftStep (timeoutInit := timeoutInit) (hp0 ▸ hk.1)
      have hp1 : osorProj (osorLift timeoutInit σ 1) = σ 1 :=
        osorProj_osorSchedLiftStep _ _
      have hk1 : OSORSndStep (osorProj (osorLift timeoutInit σ 1)) (σ 2) := hp1 ▸ hk.2.1
      have hsnd := sndStepT_osorSndLiftStep (timeoutInit := timeoutInit) hk1 hsch.2
      have hp2 : osorProj (osorLift timeoutInit σ 2) = σ 2 := osorProj_osorSndLiftStep hk1
      have hk2 : OSORRcvStep (osorProj (osorLift timeoutInit σ 2)) (σ 3) := hp2 ▸ hk.2.2.1
      have hrcv := rcvStepT_osorRcvLiftStep (timeoutInit := timeoutInit) hk2
      have hp3 : osorProj (osorLift timeoutInit σ 3) = σ 3 := osorProj_osorRcvLiftStep hk2
      have hk3 : OSORCompStep (osorProj (osorLift timeoutInit σ 3)) (σ 4) := hp3 ▸ hk.2.2.2
      have hcmp := compStepT_osorCompLiftStep (timeoutInit := timeoutInit) hk3
      refine ⟨hp0, hp1, hp2, hp3, hsch.1, hsnd, hrcv, hcmp⟩
    | succ k ih =>
      have hk := hrun.2 (k + 1)
      have heq0 : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
      have h0 : osorLift timeoutInit σ (4 * (k + 1)) =
          osorCompLiftStep (σ (4 * (k + 1))) (osorLift timeoutInit σ (4 * k + 3)) := by
        conv_lhs => rw [heq0, osorLift.eq_2, show (4 * k + 3) % 4 = 3 by omega]
        rw [← heq0]; rfl
      have hp4 : osorProj (osorLift timeoutInit σ (4 * (k + 1))) = σ (4 * (k + 1)) := by
        rw [h0]
        exact osorProj_osorCompLiftStep (by
          rw [ih.2.2.2.1]; simpa [show 4 * k + 4 = 4 * (k + 1) by omega] using (hrun.2 k).2.2.2)
      have h1 : osorLift timeoutInit σ (4 * (k + 1) + 1) =
          osorSchedLiftStep (σ (4 * (k + 1) + 1)) (osorLift timeoutInit σ (4 * (k + 1))) := by
        rw [osorLift.eq_2, show (4 * (k + 1)) % 4 = 0 by omega]; rfl
      have heq2 : 4 * (k + 1) + 2 = (4 * (k + 1) + 1) + 1 := by omega
      have h2 : osorLift timeoutInit σ (4 * (k + 1) + 2) =
          osorSndLiftStep (σ (4 * (k + 1) + 2)) (osorLift timeoutInit σ (4 * (k + 1) + 1)) := by
        conv_lhs => rw [heq2, osorLift.eq_2, show (4 * (k + 1) + 1) % 4 = 1 by omega]
        rw [← heq2]; rfl
      have heq3 : 4 * (k + 1) + 3 = (4 * (k + 1) + 2) + 1 := by omega
      have h3 : osorLift timeoutInit σ (4 * (k + 1) + 3) =
          osorRcvLiftStep (σ (4 * (k + 1) + 3)) (osorLift timeoutInit σ (4 * (k + 1) + 2)) := by
        conv_lhs => rw [heq3, osorLift.eq_2, show (4 * (k + 1) + 2) % 4 = 2 by omega]
        rw [← heq3]; rfl
      have heq4 : 4 * (k + 1) + 4 = (4 * (k + 1) + 3) + 1 := by omega
      have h4 : osorLift timeoutInit σ (4 * (k + 1) + 4) =
          osorCompLiftStep (σ (4 * (k + 1) + 4)) (osorLift timeoutInit σ (4 * (k + 1) + 3)) := by
        conv_lhs => rw [heq4, osorLift.eq_2, show (4 * (k + 1) + 3) % 4 = 3 by omega]
        rw [← heq4]; rfl
      have hsch := schedStepT_osorSchedLiftStep (timeoutInit := timeoutInit) (hp4 ▸ hk.1)
      have hp5 : osorProj (osorLift timeoutInit σ (4 * (k + 1) + 1)) = σ (4 * (k + 1) + 1) := by
        rw [h1]; exact osorProj_osorSchedLiftStep _ _
      have hsnd := sndStepT_osorSndLiftStep (timeoutInit := timeoutInit) (hp5 ▸ hk.2.1)
        (by rw [h1]; exact hsch.2)
      have hp6 : osorProj (osorLift timeoutInit σ (4 * (k + 1) + 2)) = σ (4 * (k + 1) + 2) := by
        rw [h2]; exact osorProj_osorSndLiftStep (hp5 ▸ hk.2.1)
      have hrcv := rcvStepT_osorRcvLiftStep (timeoutInit := timeoutInit) (hp6 ▸ hk.2.2.1)
      have hp7 : osorProj (osorLift timeoutInit σ (4 * (k + 1) + 3)) = σ (4 * (k + 1) + 3) := by
        rw [h3]; exact osorProj_osorRcvLiftStep (hp6 ▸ hk.2.2.1)
      have hcmp := compStepT_osorCompLiftStep (timeoutInit := timeoutInit) (hp7 ▸ hk.2.2.2)
      refine ⟨hp4, hp5, hp6, hp7, ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact hsch.1
      · rw [h2]; exact hsnd
      · rw [h3]; exact hrcv
      · rw [h4]; exact hcmp
  refine ⟨fun t ↦ ?_, ⟨rfl, fun k ↦ (h0_and_step k).2.2.2.2⟩⟩
  obtain ⟨k, h | h | h | h⟩ : ∃ k, t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 :=
    ⟨t / 4, by omega⟩
  all_goals rw [h]
  · exact (h0_and_step k).1
  · exact (h0_and_step k).2.1
  · exact (h0_and_step k).2.2.1
  · exact (h0_and_step k).2.2.2.1

theorem osorLift_isAdmissiblePartialSyncSubround {timeoutInit Δ Φ : ℕ}
    {σ : ℕ → OneSenderOneReceiverState}
    (h : IsAdmissibleOSORPartialSyncSubround timeoutInit Δ Φ σ) :
    (∀ t, osorProj (osorLift timeoutInit σ t) = σ t) ∧
      IsAdmissiblePartialSyncSubround (chandraTouegAlg timeoutInit) Δ Φ
        (osorLift timeoutInit σ) := by
  rcases h with ⟨hrun, hps1, hps2⟩
  obtain ⟨hproj, hrun2⟩ := osorLift_proj_and_run hrun
  refine ⟨hproj, hrun2, ?_, ?_⟩
  · intro r k hk hen s m age hmem
    cases m
    have heq2 : 4 * k - 2 = 4 * (k - 1) + 2 := by omega
    have heq1 : 4 * k - 1 = 4 * (k - 1) + 3 := by omega
    have hen' : (osorLift timeoutInit σ (4 * (k - 1) + 2)).active r = true ∧
        ((osorLift timeoutInit σ (4 * (k - 1) + 2)).lstate r).pc = .rcvAlive := by
      simpa [heq2, procEnabled_def] using hen
    rw [heq1] at hmem
    have hstep3 : osorLift timeoutInit σ (4 * (k - 1) + 3) =
        osorRcvLiftStep (σ (4 * (k - 1) + 3)) (osorLift timeoutInit σ (4 * (k - 1) + 2)) := by
      rw [show 4 * (k - 1) + 3 = (4 * (k - 1) + 2) + 1 by omega, osorLift.eq_2,
        show (4 * (k - 1) + 2) % 4 = 2 by omega]
      rfl
    rw [hstep3] at hmem
    rcases fin2_cases r with rfl | rfl
    · simp [osorRcvLiftStep, hen'] at hmem
    · rcases fin2_cases s with rfl | rfl
      · have hproj2 := hproj (4 * k - 2)
        have hbuf : (σ (4 * k - 1)).buf01 = (σ (4 * (k - 1) + 3)).buf01 := by rw [heq1]
        have hact : (σ (4 * k - 2)).rActive = true := by
          rw [← hproj2]; dsimp only [osorProj]; rw [heq2]; exact hen'.1
        have hpc : (σ (4 * k - 2)).rPc = .rcvAlive := by
          rw [← hproj2]; dsimp only [osorProj]; rw [heq2]; exact hen'.2
        apply hps1 k hk hact hpc age
        rw [hbuf]
        simpa [osorRcvLiftStep] using hmem
      · simp [osorRcvLiftStep, hen'] at hmem
  · intro i k hk hcorr
    have hpc_eq : ∀ l, ((osorLift timeoutInit σ l).lstate i).pc =
        if i = 0 then (σ l).sPc else (σ l).rPc := fun l ↦ by
      have hp := hproj l
      rcases fin2_cases i with rfl | rfl <;> simp [← hp, osorProj]
    have hact_eq : ∀ l, (osorLift timeoutInit σ l).active i =
        if i = 0 then (σ l).sActive else (σ l).rActive := fun l ↦ by
      have hp := hproj l
      rcases fin2_cases i with rfl | rfl <;> simp [← hp, osorProj]
    have hen_of_active : ∀ l, (osorLift timeoutInit σ l).active i = true →
        ((osorLift timeoutInit σ l).lstate i).pc ≠ .crashed →
        ProcEnabled (osorLift timeoutInit σ l) i (chandraTouegAlg timeoutInit).locSnd ∨
        ProcEnabled (osorLift timeoutInit σ l) i (chandraTouegAlg timeoutInit).locRcv ∨
        ProcEnabled (osorLift timeoutInit σ l) i (chandraTouegAlg timeoutInit).locComp :=
      fun l ha hnc ↦ by
        cases hpc : ((osorLift timeoutInit σ l).lstate i).pc with
        | crashed => exact False.elim (hnc hpc)
        | sendAlive => exact Or.inl ⟨ha, by simp [hpc]⟩
        | rcvAlive => exact Or.inr (Or.inl ⟨ha, by simp [hpc]⟩)
        | checkTimeout => exact Or.inr (Or.inr ⟨ha, by simp [hpc]⟩)
    rcases fin2_cases i with rfl | rfl
    · obtain ⟨t, ht1, ht2, ha, hnc⟩ := hps2.1 k hk fun l hl1 hl2 ↦ by
        simpa [hpc_eq l] using hcorr l hl1 hl2
      exact ⟨t, ht1, ht2, hen_of_active t (by simp [hact_eq t, ha]) (by simp [hpc_eq t, hnc])⟩
    · obtain ⟨t, ht1, ht2, ha, hnc⟩ := hps2.2 k hk fun l hl1 hl2 ↦ by
        simpa [hpc_eq l] using hcorr l hl1 hl2
      exact ⟨t, ht1, ht2, hen_of_active t (by simp [hact_eq t, ha]) (by simp [hpc_eq t, hnc])⟩

/-- Trace equivalence (`forte21/encoding.tex` §7.1) between 2-process partial-synchrony sub-round
executions of `chandraTouegAlg timeoutInit` and the one-sender / one-receiver system for all LTL
formulas factorable through `osorProj`. -/
theorem traceEquiv_two_osor_partialSync {AP : Type*} (timeoutInit Δ Φ : ℕ)
    (L₂ : TimedConfig CTLoc Unit CTDatum 2 → AP → Prop)
    (L_osor : OneSenderOneReceiverState → AP → Prop)
    (hobs : ∀ κ p, L₂ κ p ↔ L_osor (osorProj κ) p) :
    TraceEquiv
      {σ | IsAdmissibleOSORPartialSyncSubround timeoutInit Δ Φ σ}
      {π | IsAdmissiblePartialSyncSubround (chandraTouegAlg timeoutInit) Δ Φ π}
      L_osor L₂ :=
  traceEquiv_of_proj_refill osorProj hobs
    (fun _ h ↦ osorProj_isAdmissibleOSORPartialSyncSubround h)
    (fun _ h ↦ ⟨_, osorLift_isAdmissiblePartialSyncSubround h⟩)

end OSORProjectionAndLifting

section OSORVerificationAndEquivalences

private lemma satisfies_osor_pairSA_iff (π : ℕ → TimedConfig CTLoc Unit CTDatum 2) :
    LTL.Formula.Satisfies stateVal (fun t ↦ osorProj (π t)) osorSAFormula ↔
      LTL.Formula.Satisfies stateVal π (pairSAFormula 1 0) := by
  simp [satisfies_osorSAFormula_iff, satisfies_pairSAFormula_iff, OSORCorrectS, OSORCorrectR,
    OSORSuspected, isCorrectProc_iff, isSuspected_iff, osorProj, and_comm]

private lemma satisfies_osor_pairESA_iff (π : ℕ → TimedConfig CTLoc Unit CTDatum 2) :
    LTL.Formula.Satisfies stateVal (fun t ↦ osorProj (π t)) osorESAFormula ↔
      LTL.Formula.Satisfies stateVal π (pairESAFormula 1 0) := by
  simp [satisfies_osorESAFormula_iff, satisfies_pairESAFormula_iff, OSORCorrectS, OSORCorrectR,
    OSORSuspected, isCorrectProc_iff, isSuspected_iff, osorProj, and_comm]

private lemma satisfies_osor_pairSC_iff (π : ℕ → TimedConfig CTLoc Unit CTDatum 2) :
    LTL.Formula.Satisfies stateVal (fun t ↦ osorProj (π t)) osorSCFormula ↔
      LTL.Formula.Satisfies stateVal π (pairSCFormula 1 0) := by
  simp [satisfies_osorSCFormula_iff, satisfies_pairSCFormula_iff, OSORCorrectS, OSORCorrectR,
    OSORSuspected, isCorrectProc_iff, isSuspected_iff, osorProj, and_comm]

private lemma forall_osor_iff_two_pair {timeoutInit Δ Φ : ℕ}
    {φ₂ : LTL.Formula (TimedConfig CTLoc Unit CTDatum 2 → Prop)} (hxf₂ : IsNextFree φ₂)
    {φo : LTL.Formula (OneSenderOneReceiverState → Prop)} (hxfo : IsNextFree φo)
    (hcongr : ∀ π : ℕ → TimedConfig CTLoc Unit CTDatum 2,
      LTL.Formula.Satisfies stateVal (fun t ↦ osorProj (π t)) φo ↔
        LTL.Formula.Satisfies stateVal π φ₂) :
    (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ φ₂) ↔
      (∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ →
        LTL.Formula.Satisfies stateVal σ φo) := by
  rw [forall_isAdmissiblePartialSync_iff_subround (chandraTouegAlg timeoutInit) Δ Φ stateVal hxf₂,
      forall_isAdmissibleOSORPartialSync_iff_subround timeoutInit Δ Φ stateVal hxfo]
  constructor
  · intro h σ hσ
    obtain ⟨hproj, hπ⟩ := osorLift_isAdmissiblePartialSyncSubround hσ
    have hsat := (hcongr (osorLift timeoutInit σ)).mpr (h _ hπ)
    have hpfun : (fun t ↦ osorProj (osorLift timeoutInit σ t)) = σ := funext hproj
    exact hpfun ▸ hsat
  · intro h π hπ
    exact (hcongr π).mp (h _ (osorProj_isAdmissibleOSORPartialSyncSubround hπ))

/-- End-to-end Strong Completeness equivalence (`N ≥ 2` Chandra–Toueg vs. one-sender /
one-receiver system, `forte21/encoding.tex` §7.1). -/
theorem ct_osor_strongCompleteness_cutoff (timeoutInit Δ Φ : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL (Unit × ℕ) N)) ↔
      (∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ →
        LTL.Formula.Satisfies stateVal σ osorSCFormula) :=
  (ct_strongCompleteness_cutoff_simpleSC_PartialSync timeoutInit hN Δ Φ).trans
    (forall_osor_iff_two_pair (isNextFree_pairSCFormula 1 0) isNextFree_osorSCFormula
      satisfies_osor_pairSC_iff)

/-- End-to-end Eventual Strong Accuracy equivalence (`N ≥ 2` Chandra–Toueg vs. one-sender /
one-receiver system together with 1-process self-non-suspicion). -/
theorem ct_osor_eventuallyStrongAccuracy_cutoff (timeoutInit Δ Φ : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ →
        LTL.Formula.Satisfies stateVal σ osorESAFormula) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (pairESAFormula (N := 1) 0 0)) :=
  (ct_eventuallyStrongAccuracy_cutoff_PartialSync timeoutInit hN Δ Φ).trans
    ((ct_eventuallyStrongAccuracy_two_iff_simpleESA_and_diag timeoutInit Δ Φ).trans
      (and_congr (forall_osor_iff_two_pair (isNextFree_pairESAFormula 1 0)
        isNextFree_osorESAFormula satisfies_osor_pairESA_iff) Iff.rfl))

/-- End-to-end Strong Accuracy equivalence (`N ≥ 2` Chandra–Toueg vs. one-sender / one-receiver
system together with 1-process self-non-suspicion). -/
theorem ct_osor_strongAccuracy_cutoff (timeoutInit Δ Φ : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ →
        LTL.Formula.Satisfies stateVal σ osorSAFormula) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (pairSAFormula (N := 1) 0 0)) :=
  (ct_strongAccuracy_cutoff_PartialSync timeoutInit hN Δ Φ).trans
    ((ct_strongAccuracy_two_iff_simpleSA_and_diag timeoutInit Δ Φ).trans
      (and_congr (forall_osor_iff_two_pair (isNextFree_pairSAFormula 1 0)
        isNextFree_osorSAFormula satisfies_osor_pairSA_iff) Iff.rfl))

/-- Parametric Strong Accuracy verified on the one-sender / one-receiver system whenever
`ctSafetyGuard Δ Φ ≤ timeoutInit`. -/
theorem ct_osor_strongAccuracy (timeoutInit Δ Φ : ℕ) (hto : ctSafetyGuard Δ Φ ≤ timeoutInit) :
    ∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ →
      LTL.Formula.Satisfies stateVal σ osorSAFormula :=
  (forall_osor_iff_two_pair (isNextFree_pairSAFormula 1 0) isNextFree_osorSAFormula
    satisfies_osor_pairSA_iff).mp fun _ h2 ↦
      ct_pair_strongAccuracy_admissible h2 hto 1 0

/-- Unconditional Eventual Strong Accuracy verified on the one-sender / one-receiver system. -/
theorem ct_osor_eventualStrongAccuracy (timeoutInit Δ Φ : ℕ) :
    ∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ →
      LTL.Formula.Satisfies stateVal σ osorESAFormula :=
  (forall_osor_iff_two_pair (isNextFree_pairESAFormula 1 0) isNextFree_osorESAFormula
    satisfies_osor_pairESA_iff).mp fun _ h2 ↦
      ct_pair_eventualStrongAccuracy_admissible h2 1 0

/-- Unconditional Strong Completeness verified on the one-sender / one-receiver system. -/
theorem ct_osor_strongCompleteness (timeoutInit Δ Φ : ℕ) :
    ∀ σ, IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ →
      LTL.Formula.Satisfies stateVal σ osorSCFormula :=
  (forall_osor_iff_two_pair (isNextFree_pairSCFormula 1 0) isNextFree_osorSCFormula
    satisfies_osor_pairSC_iff).mp fun _ h2 ↦
      ct_pair_strongCompleteness_admissible h2 1 0

/-- Non-vacuity witness for `IsAdmissibleOSORPartialSync`: an admissible one-sender / one-receiver
execution where sender crashes at step `5`, receiver stays correct, receives `"alive"` from sender,
and eventually suspects sender. -/
theorem exists_ct_osor_partialSync_run (timeoutInit Δ Φ : ℕ) :
    ∃ σ : ℕ → OneSenderOneReceiverState,
      IsAdmissibleOSORPartialSync timeoutInit Δ Φ σ ∧
      (∀ t, OSORCorrectR (σ t)) ∧ OSORCorrectS (σ 4) ∧ ¬ OSORCorrectS (σ 5) ∧
      () ∈ (σ 7).rRcvd ∧ ∃ t, OSORSuspected (σ t) := by
  obtain ⟨π₂, ⟨hπ2_0, π', hse, hsub⟩, h1, hc4, hnc5, hrcvd, ts, hsusp⟩ :=
    exists_ct_partialSync_run timeoutInit Δ Φ 2 le_rfl
  refine ⟨fun t ↦ osorProj (π₂ t),
    ⟨by simp [hπ2_0], fun t ↦ osorProj (π' t), hse.map osorProj,
      osorProj_isAdmissibleOSORPartialSyncSubround hsub⟩,
    fun t ↦ h1 t, hc4, hnc5, hrcvd, ts, hsusp⟩

end OSORVerificationAndEquivalences

end OneSenderOneReceiverSystem

end Papers.arxiv_2112_08826
