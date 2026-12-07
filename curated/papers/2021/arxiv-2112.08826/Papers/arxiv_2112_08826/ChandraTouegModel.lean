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

public import Papers.arxiv_2112_08826.TemporalStutter
public import Papers.arxiv_2112_08826.ProcessModel
public import Papers.arxiv_2112_08826.EncodingReduction

/-!
# Chandra–Toueg Failure Detector: Model, LTL Specifications, and Safety Guard

This module instantiates the symmetric point-to-point template (`SymPointToPointAlg`) with the
Chandra–Toueg eventually perfect failure detector (`Algorithm 1`), defines its pairwise and
global LTL specifications over `stateVal`, and proves round-timing bounds, the inductive
waiting-time safety invariant, and parametric Strong Accuracy under arbitrary partial-synchrony
bounds `Δ Φ : ℕ` when `ctSafetyGuard Δ Φ ≤ timeoutInit` (`arXiv:2112.08826v1`). All results are
proved under standard Lean axioms (see `ChandraTouegLiveness` for Eventual Strong Accuracy,
Strong Completeness, non-vacuity, and sharpness witnesses).

## Main declarations

- **Chandra–Toueg algorithm instantiation**: `CTLoc`, `CTDatum`, `ctNextLoc`, `ctGenMsg`,
  `ctNextVal`, `chandraTouegAlg`, `isWellFormedLoc_chandraTouegAlg`, `IsCorrectProc`,
  `IsSuspected`, and crash permanence (`not_isCorrectProc_of_le_timed`,
  `not_isCorrectProc_of_le_untimed`).
- **Pairwise and global LTL specifications**: `pairSAFormula`, `pairESAFormula`, `pairSCFormula`,
  `strongAccuracyLTL`, `eventualStrongAccuracyLTL`, `strongCompletenessLTL`, with satisfaction
  and next-freeness characterizations.
- **Parametric partial-synchrony safety analysis (`PS1` + `PS2`)**:
  - `ct_round_at_most_one_step`, `ct_round_waitingTime_le_succ`: at most one active step per
    round and bounded waiting-clock growth.
  - `ct_window_executes_all_locs`: progress through the 3-cycle `.sendAlive → .rcvAlive →
    .checkTimeout` within `3 * (Φ + 1)` rounds.
  - `ct_waitingTime_lt_guard`: global waiting-clock bound `< ctSafetyGuard Δ Φ` while both
    processes remain correct.
  - `ctSafetyGuard`, `ct_esa_safety_guard`, `ct_pair_strongAccuracy`, `ct_strongAccuracyLTL`:
    safety invariant and parametric Strong Accuracy when `ctSafetyGuard Δ Φ ≤ timeoutInit`.

## Source correspondence

- `preliminaries.tex`:
  - Algorithm 1: `CTLoc`, `CTDatum`, `ctNextLoc`, `ctGenMsg`,
    `ctNextVal`, `chandraTouegAlg`.
  - Lines 54–88: `IsCorrectProc`, `IsSuspected`, `strongAccuracyLTL`,
    `eventualStrongAccuracyLTL`, `strongCompletenessLTL`.
- `forte21/encoding.tex`:
  - Formulas `(7.1)`–`(7.3)` (`\label{eq:simpleSA}`–`\label{eq:simpleSC}`): `pairSAFormula`,
    `pairESAFormula`, `pairSCFormula`.
- `forte21/reduction.tex` & `experiments-unknown.tex`:
  - Section 8.1 and Table 4 (`\label{tab:exp-iinv-ivy}` row 1):
    `ctSafetyGuard`, `ct_esa_safety_guard`, `ct_pair_strongAccuracy`, `ct_strongAccuracyLTL`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

/-! ### Concrete instantiation of the Chandra–Toueg failure detector -/

section ChandraTouegDefinition

/-- Control locations of the Chandra–Toueg failure detector process template. -/
inductive CTLoc where
  /-- Task 1: broadcast `"alive"` to all processes. -/
  | sendAlive
  /-- Task 3: receive pending `"alive"` messages and update `timeout`/`suspected`. -/
  | rcvAlive
  /-- Task 2: check whether waiting clocks have reached `timeout`. -/
  | checkTimeout
  /-- Absorbing crashed location. -/
  | crashed
  deriving DecidableEq, Repr

/-- Local per-peer data tracked by process `p` for peer `q` in Algorithm 1. -/
@[ext]
structure CTDatum where
  /-- Current timeout threshold for peer `q`. -/
  timeout : ℕ
  /-- Current suspicion flag for peer `q`. -/
  suspected : Bool
  /-- Elapsed ticks since last hearing from peer `q`. -/
  waitingTime : ℕ
  deriving DecidableEq, Repr

@[simp]
theorem ctDatum_timeout (t : ℕ) (s : Bool) (w : ℕ) :
    (CTDatum.mk t s w).timeout = t := rfl

@[simp]
theorem ctDatum_suspected (t : ℕ) (s : Bool) (w : ℕ) :
    (CTDatum.mk t s w).suspected = s := rfl

@[simp]
theorem ctDatum_waitingTime (t : ℕ) (s : Bool) (w : ℕ) :
    (CTDatum.mk t s w).waitingTime = w := rfl

/-- Cyclic next-location transition for `CTLoc`: `.sendAlive → .rcvAlive → .checkTimeout →
.sendAlive`, with `.crashed` absorbing. -/
def ctNextLoc : CTLoc → CTLoc
  | .sendAlive => .rcvAlive
  | .rcvAlive => .checkTimeout
  | .checkTimeout => .sendAlive
  | .crashed => .crashed

@[simp] theorem ctNextLoc_sendAlive : ctNextLoc .sendAlive = .rcvAlive := rfl
@[simp] theorem ctNextLoc_rcvAlive : ctNextLoc .rcvAlive = .checkTimeout := rfl
@[simp] theorem ctNextLoc_checkTimeout : ctNextLoc .checkTimeout = .sendAlive := rfl
@[simp] theorem ctNextLoc_crashed : ctNextLoc .crashed = .crashed := rfl

/-- Message generator for `chandraTouegAlg`: sends `"alive"` (`()`) only at `.sendAlive`. -/
def ctGenMsg : CTLoc → Set Unit
  | .sendAlive => {()}
  | _ => ∅

@[simp] theorem ctGenMsg_sendAlive : ctGenMsg .sendAlive = {()} := rfl
@[simp] theorem ctGenMsg_rcvAlive : ctGenMsg .rcvAlive = ∅ := rfl
@[simp] theorem ctGenMsg_checkTimeout : ctGenMsg .checkTimeout = ∅ := rfl
@[simp] theorem ctGenMsg_crashed : ctGenMsg .crashed = ∅ := rfl

/-- Local datum update function for `chandraTouegAlg`. -/
noncomputable def ctNextVal : CTLoc → Set Unit → CTDatum → CTDatum
  | .sendAlive, _, d => ⟨d.timeout, d.suspected, d.waitingTime + 1⟩
  | .rcvAlive, S, d => by
      classical
      exact if S.Nonempty then
        (if d.suspected then ⟨d.timeout + 1, false, 0⟩ else ⟨d.timeout, false, 0⟩)
      else ⟨d.timeout, d.suspected, d.waitingTime + 1⟩
  | .checkTimeout, _, d =>
      if !d.suspected && decide (d.timeout ≤ d.waitingTime) then
        ⟨d.timeout, true, d.waitingTime + 1⟩
      else ⟨d.timeout, d.suspected, d.waitingTime + 1⟩
  | .crashed, _, d => d

@[simp]
theorem ctNextVal_sendAlive (S : Set Unit) (d : CTDatum) :
    ctNextVal .sendAlive S d = ⟨d.timeout, d.suspected, d.waitingTime + 1⟩ := rfl

theorem ctNextVal_rcvAlive_of_nonempty {S : Set Unit} (hS : S.Nonempty) (d : CTDatum) :
    ctNextVal .rcvAlive S d =
      if d.suspected then ⟨d.timeout + 1, false, 0⟩ else ⟨d.timeout, false, 0⟩ := by
  classical
  dsimp [ctNextVal]
  split_ifs <;> simp_all

theorem ctNextVal_rcvAlive_of_not_nonempty {S : Set Unit} (hS : ¬ S.Nonempty) (d : CTDatum) :
    ctNextVal .rcvAlive S d = ⟨d.timeout, d.suspected, d.waitingTime + 1⟩ := by
  classical
  dsimp [ctNextVal]
  split_ifs
  rfl

@[simp]
theorem ctNextVal_rcvAlive_empty (d : CTDatum) :
    ctNextVal .rcvAlive ∅ d = ⟨d.timeout, d.suspected, d.waitingTime + 1⟩ :=
  ctNextVal_rcvAlive_of_not_nonempty Set.not_nonempty_empty d

@[simp]
theorem ctNextVal_rcvAlive_singleton (d : CTDatum) :
    ctNextVal .rcvAlive {()} d =
      if d.suspected then ⟨d.timeout + 1, false, 0⟩ else ⟨d.timeout, false, 0⟩ :=
  ctNextVal_rcvAlive_of_nonempty (Set.singleton_nonempty ()) d

@[simp]
theorem ctNextVal_checkTimeout (S : Set Unit) (d : CTDatum) :
    ctNextVal .checkTimeout S d =
      if !d.suspected && decide (d.timeout ≤ d.waitingTime) then
        ⟨d.timeout, true, d.waitingTime + 1⟩
      else ⟨d.timeout, d.suspected, d.waitingTime + 1⟩ := rfl

@[simp]
theorem ctNextVal_crashed (S : Set Unit) (d : CTDatum) :
    ctNextVal .crashed S d = d := rfl

/-- Concrete symmetric point-to-point instantiation of the Chandra–Toueg eventually perfect
failure detector (`Algorithm 1`) with initial timeout `timeoutInit`. -/
noncomputable def chandraTouegAlg (timeoutInit : ℕ) :
    SymPointToPointAlg CTLoc Unit CTDatum where
  locSnd := {.sendAlive}
  locRcv := {.rcvAlive}
  locComp := {.checkTimeout}
  locCrash := .crashed
  locInit := .sendAlive
  datumInit := ⟨timeoutInit, false, 0⟩
  nextLoc := ctNextLoc
  genMsg := ctGenMsg
  nextVal := ctNextVal

/-- Definitional unfolding of `chandraTouegAlg`. -/
lemma chandraTouegAlg_def (timeoutInit : ℕ) :
    chandraTouegAlg timeoutInit =
      ⟨{.sendAlive}, {.rcvAlive}, {.checkTimeout}, .crashed, .sendAlive, ⟨timeoutInit, false, 0⟩,
        ctNextLoc, ctGenMsg, ctNextVal⟩ := rfl

@[simp] theorem chandraTouegAlg_locSnd (t₀ : ℕ) :
    (chandraTouegAlg t₀).locSnd = {.sendAlive} := rfl
@[simp] theorem chandraTouegAlg_locRcv (t₀ : ℕ) :
    (chandraTouegAlg t₀).locRcv = {.rcvAlive} := rfl
@[simp] theorem chandraTouegAlg_locComp (t₀ : ℕ) :
    (chandraTouegAlg t₀).locComp = {.checkTimeout} := rfl
@[simp] theorem chandraTouegAlg_locCrash (t₀ : ℕ) :
    (chandraTouegAlg t₀).locCrash = .crashed := rfl
@[simp] theorem chandraTouegAlg_locInit (t₀ : ℕ) :
    (chandraTouegAlg t₀).locInit = .sendAlive := rfl
@[simp] theorem chandraTouegAlg_datumInit (t₀ : ℕ) :
    (chandraTouegAlg t₀).datumInit = ⟨t₀, false, 0⟩ := rfl
@[simp] theorem chandraTouegAlg_nextLoc (t₀ : ℕ) :
    (chandraTouegAlg t₀).nextLoc = ctNextLoc := rfl
@[simp] theorem chandraTouegAlg_genMsg (t₀ : ℕ) :
    (chandraTouegAlg t₀).genMsg = ctGenMsg := rfl
@[simp] theorem chandraTouegAlg_nextVal (t₀ : ℕ) :
    (chandraTouegAlg t₀).nextVal = ctNextVal := rfl

/-- `chandraTouegAlg timeoutInit` satisfies the location-partition condition `IsWellFormedLoc`. -/
theorem isWellFormedLoc_chandraTouegAlg (timeoutInit : ℕ) :
    IsWellFormedLoc (chandraTouegAlg timeoutInit) := by
  rw [isWellFormedLoc_def]
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp, by simp⟩
  · ext l; cases l <;> simp
  · rw [Set.disjoint_iff]; intro x hx; simp at hx
  · rw [Set.disjoint_iff]; intro x hx; simp at hx
  · rw [Set.disjoint_iff]; intro x hx; simp at hx

/-- Predicate `Correct(p)` on a global Chandra–Toueg configuration: `p` is not crashed. -/
def IsCorrectProc {BufElem : Type*} {N : ℕ}
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) (p : Fin N) : Prop :=
  (κ.lstate p).pc ≠ CTLoc.crashed

/-- Definitional unfolding of `IsCorrectProc`. -/
lemma isCorrectProc_def {BufElem : Type*} {N : ℕ}
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) (p : Fin N) :
    IsCorrectProc κ p = ((κ.lstate p).pc ≠ CTLoc.crashed) := rfl

/-- Characterization of `IsCorrectProc`. -/
lemma isCorrectProc_iff {BufElem : Type*} {N : ℕ}
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) (p : Fin N) :
    IsCorrectProc κ p ↔ (κ.lstate p).pc ≠ CTLoc.crashed := Iff.rfl

/-- Predicate `Suspected(p, q)` on a global Chandra–Toueg configuration. -/
def IsSuspected {BufElem : Type*} {N : ℕ}
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) : Prop :=
  ((κ.lstate p).lvar q).suspected = true

/-- Definitional unfolding of `IsSuspected`. -/
lemma isSuspected_def {BufElem : Type*} {N : ℕ}
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) :
    IsSuspected κ p q = (((κ.lstate p).lvar q).suspected = true) := rfl

/-- Characterization of `IsSuspected`. -/
lemma isSuspected_iff {BufElem : Type*} {N : ℕ}
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) :
    IsSuspected κ p q ↔ ((κ.lstate p).lvar q).suspected = true := Iff.rfl

/-- Single-step crash permanence along an `IsTimedSubroundRun`. -/
theorem not_isCorrectProc_succ_timed {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) {p : Fin N} {t : ℕ}
    (hcrash : ¬ IsCorrectProc (π t) p) : ¬ IsCorrectProc (π (t + 1)) p := by
  rw [isCorrectProc_iff, not_not] at hcrash ⊢
  obtain ⟨k, hmod, hk⟩ : ∃ k,
      (t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3) ∧
      (SchedStepT (chandraTouegAlg timeoutInit) (π (4 * k)) (π (4 * k + 1)) ∧
        SndStepT (chandraTouegAlg timeoutInit) (π (4 * k + 1)) (π (4 * k + 2)) ∧
        RcvStepT (chandraTouegAlg timeoutInit) (π (4 * k + 2)) (π (4 * k + 3)) ∧
        CompStepT (chandraTouegAlg timeoutInit) (π (4 * k + 3)) (π (4 * k + 4))) :=
    ⟨t / 4, by omega, hrun.2 (t / 4)⟩
  rcases hmod with rfl | rfl | rfl | rfl
  · rcases hk.1.2.1 p with hst | hcr
    · rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]
    · rw [templateStep_crash_iff] at hcr; simpa using hcr.2.1
  · have hnot : ¬ ProcEnabled (π (4 * k + 1)) p (chandraTouegAlg timeoutInit).locSnd := by
      intro hen; simp [procEnabled_def, hcrash] at hen
    have hst := (hk.2.1.1 p hnot).1; rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]
  · have hnot : ¬ ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg timeoutInit).locRcv := by
      intro hen; simp [procEnabled_def, hcrash] at hen
    have hst := (hk.2.2.1.1 p hnot).1; rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]
  · have hnot : ¬ ProcEnabled (π (4 * k + 3)) p (chandraTouegAlg timeoutInit).locComp := by
      intro hen; simp [procEnabled_def, hcrash] at hen
    have hst := (hk.2.2.2.2.1 p hnot).1; rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]

/-- Crash permanence along an `IsTimedSubroundRun`: once `p` has crashed at `t`, it remains
crashed at all `t' ≥ t`. -/
theorem not_isCorrectProc_of_le_timed {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) {p : Fin N} {t t' : ℕ}
    (hle : t ≤ t') (hcrash : ¬ IsCorrectProc (π t) p) : ¬ IsCorrectProc (π t') p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => simpa using hcrash
  | succ d ih => rw [← Nat.add_assoc]; exact not_isCorrectProc_succ_timed hrun ih

/-- Monotonicity of correctness backwards along an `IsTimedSubroundRun`. -/
theorem isCorrectProc_of_le_timed {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) {p : Fin N} {t t' : ℕ}
    (hle : t ≤ t') (hc : IsCorrectProc (π t') p) : IsCorrectProc (π t) p := by
  by_contra hcrash; exact not_isCorrectProc_of_le_timed hrun hle hcrash hc

/-- Single-step crash permanence along an `IsUntimedSubroundRun`. -/
theorem not_isCorrectProc_succ_untimed {timeoutInit N : ℕ}
    {π : ℕ → UntimedConfig CTLoc Unit CTDatum N}
    (hrun : IsUntimedSubroundRun (chandraTouegAlg timeoutInit) π) {p : Fin N} {t : ℕ}
    (hcrash : ¬ IsCorrectProc (π t) p) : ¬ IsCorrectProc (π (t + 1)) p := by
  rw [isCorrectProc_iff, not_not] at hcrash ⊢
  obtain ⟨k, hmod, hk⟩ : ∃ k,
      (t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3) ∧
      (SchedStepU (chandraTouegAlg timeoutInit) (π (4 * k)) (π (4 * k + 1)) ∧
        SndStepU (chandraTouegAlg timeoutInit) (π (4 * k + 1)) (π (4 * k + 2)) ∧
        RcvStepU (chandraTouegAlg timeoutInit) (π (4 * k + 2)) (π (4 * k + 3)) ∧
        CompStepU (chandraTouegAlg timeoutInit) (π (4 * k + 3)) (π (4 * k + 4))) :=
    ⟨t / 4, by omega, hrun.2 (t / 4)⟩
  rcases hmod with rfl | rfl | rfl | rfl
  · rcases hk.1.2.1 p with hst | hcr
    · rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]
    · rw [templateStep_crash_iff] at hcr; simpa using hcr.2.1
  · have hnot : ¬ ProcEnabled (π (4 * k + 1)) p (chandraTouegAlg timeoutInit).locSnd := by
      intro hen; simp [procEnabled_def, hcrash] at hen
    have hst := (hk.2.1.1 p hnot).1; rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]
  · have hnot : ¬ ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg timeoutInit).locRcv := by
      intro hen; simp [procEnabled_def, hcrash] at hen
    have hst := (hk.2.2.1.1 p hnot).1; rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]
  · have hnot : ¬ ProcEnabled (π (4 * k + 3)) p (chandraTouegAlg timeoutInit).locComp := by
      intro hen; simp [procEnabled_def, hcrash] at hen
    have hst := (hk.2.2.2.2.1 p hnot).1; rw [templateStep_stutter_iff] at hst; rw [← hst, hcrash]

/-- Crash permanence along an `IsUntimedSubroundRun`: once `p` has crashed at `t`, it remains
crashed at all `t' ≥ t`. -/
theorem not_isCorrectProc_of_le_untimed {timeoutInit N : ℕ}
    {π : ℕ → UntimedConfig CTLoc Unit CTDatum N}
    (hrun : IsUntimedSubroundRun (chandraTouegAlg timeoutInit) π) {p : Fin N} {t t' : ℕ}
    (hle : t ≤ t') (hcrash : ¬ IsCorrectProc (π t) p) : ¬ IsCorrectProc (π t') p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => simpa using hcrash
  | succ d ih => rw [← Nat.add_assoc]; exact not_isCorrectProc_succ_untimed hrun ih

/-- Monotonicity of correctness backwards along an `IsUntimedSubroundRun`. -/
theorem isCorrectProc_of_le_untimed {timeoutInit N : ℕ}
    {π : ℕ → UntimedConfig CTLoc Unit CTDatum N}
    (hrun : IsUntimedSubroundRun (chandraTouegAlg timeoutInit) π) {p : Fin N} {t t' : ℕ}
    (hle : t ≤ t') (hc : IsCorrectProc (π t') p) : IsCorrectProc (π t) p := by
  by_contra hcrash; exact not_isCorrectProc_of_le_untimed hrun hle hcrash hc

end ChandraTouegDefinition

/-! ### Pairwise and global LTL specifications -/

section LTLSpecifications

/-- State-level atomic formula `(Correct(p) ∧ Correct(q)) → ¬ Suspected(p, q)`. -/
def pairSAAtom {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  ((LTL.Formula.atom (fun κ ↦ IsCorrectProc κ p)).and
      (LTL.Formula.atom (fun κ ↦ IsCorrectProc κ q))).imp
    (LTL.Formula.atom (fun κ ↦ IsSuspected κ p q)).neg

/-- Pairwise Strong Accuracy formula `□ ((Correct(p) ∧ Correct(q)) → ¬ Suspected(p, q))`. -/
def pairSAFormula {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  (pairSAAtom p q).always

/-- Pairwise Eventual Strong Accuracy formula
`◇ □ ((Correct(p) ∧ Correct(q)) → ¬ Suspected(p, q))`. -/
def pairESAFormula {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  (pairSAAtom p q).always.eventually

/-- State-level atomic formula `(Correct(p) ∧ ¬ Correct(q)) → Suspected(p, q)`. -/
def pairSCAtom {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  ((LTL.Formula.atom (fun κ ↦ IsCorrectProc κ p)).and
      (LTL.Formula.atom (fun κ ↦ IsCorrectProc κ q)).neg).imp
    (LTL.Formula.atom (fun κ ↦ IsSuspected κ p q))

/-- Pairwise Strong Completeness formula
`◇ □ ((Correct(p) ∧ ¬ Correct(q)) → Suspected(p, q))`. -/
def pairSCFormula {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  (pairSCAtom p q).always.eventually

/-- Global `N`-process Strong Accuracy formula. -/
def strongAccuracyLTL (BufElem : Type*) (N : ℕ) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  (finPairConj N (fun p q ↦ pairSAAtom p q)).always

/-- Global `N`-process Eventual Strong Accuracy formula. -/
def eventualStrongAccuracyLTL (BufElem : Type*) (N : ℕ) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  (finPairConj N (fun p q ↦ pairSAAtom p q)).always.eventually

/-- Global `N`-process Strong Completeness formula. -/
def strongCompletenessLTL (BufElem : Type*) (N : ℕ) :
    LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum N → Prop) :=
  (finPairConj N (fun p q ↦ pairSCAtom p q)).always.eventually

@[simp]
theorem satisfies_pairSAFormula_iff {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairSAFormula p q) ↔
      ∀ t, IsCorrectProc (π t) p ∧ IsCorrectProc (π t) q → ¬ IsSuspected (π t) p q := by
  simp [pairSAFormula, pairSAAtom]

@[simp]
theorem satisfies_pairESAFormula_iff {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairESAFormula p q) ↔
      ∃ t₀, ∀ t ≥ t₀, IsCorrectProc (π t) p ∧ IsCorrectProc (π t) q →
        ¬ IsSuspected (π t) p q := by
  rw [pairESAFormula, LTL.Formula.satisfies_eventually_always]
  simp [pairSAAtom]

@[simp]
theorem satisfies_pairSCFormula_iff {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairSCFormula p q) ↔
      ∃ t₀, ∀ t ≥ t₀, IsCorrectProc (π t) p ∧ ¬ IsCorrectProc (π t) q →
        IsSuspected (π t) p q := by
  rw [pairSCFormula, LTL.Formula.satisfies_eventually_always]
  simp [pairSCAtom]

theorem satisfies_strongAccuracyLTL_iff {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π (strongAccuracyLTL BufElem N) ↔
      ∀ p q : Fin N, LTL.Formula.Satisfies stateVal π (pairSAFormula p q) := by
  rw [strongAccuracyLTL, satisfies_always_finPairConj_iff, satisfies_finPairConj]
  rfl

theorem satisfies_eventualStrongAccuracyLTL_iff {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π (eventualStrongAccuracyLTL BufElem N) ↔
      ∀ p q : Fin N, LTL.Formula.Satisfies stateVal π (pairESAFormula p q) := by
  rw [eventualStrongAccuracyLTL, satisfies_eventually_always_finPairConj_iff, satisfies_finPairConj]
  rfl

theorem satisfies_strongCompletenessLTL_iff {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π (strongCompletenessLTL BufElem N) ↔
      ∀ p q : Fin N, LTL.Formula.Satisfies stateVal π (pairSCFormula p q) := by
  rw [strongCompletenessLTL, satisfies_eventually_always_finPairConj_iff, satisfies_finPairConj]
  rfl

@[simp] theorem isNextFree_pairSAFormula {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    IsNextFree (pairSAFormula (BufElem := BufElem) p q) := by
  simp [pairSAFormula, pairSAAtom]

@[simp] theorem isNextFree_pairESAFormula {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    IsNextFree (pairESAFormula (BufElem := BufElem) p q) := by
  simp [pairESAFormula, pairSAAtom]

@[simp] theorem isNextFree_pairSCFormula {BufElem : Type*} {N : ℕ} (p q : Fin N) :
    IsNextFree (pairSCFormula (BufElem := BufElem) p q) := by
  simp [pairSCFormula, pairSCAtom]

@[simp] theorem isNextFree_strongAccuracyLTL (BufElem : Type*) (N : ℕ) :
    IsNextFree (strongAccuracyLTL BufElem N) := by
  simp [strongAccuracyLTL, pairSAAtom]

@[simp] theorem isNextFree_eventualStrongAccuracyLTL (BufElem : Type*) (N : ℕ) :
    IsNextFree (eventualStrongAccuracyLTL BufElem N) := by
  simp [eventualStrongAccuracyLTL, pairSAAtom]

@[simp] theorem isNextFree_strongCompletenessLTL (BufElem : Type*) (N : ℕ) :
    IsNextFree (strongCompletenessLTL BufElem N) := by
  simp [strongCompletenessLTL, pairSCAtom]

end LTLSpecifications

/-! ### Parametric timing invariants and verification under partial synchrony -/

section PartialSynchronyVerification

section StepDecomposition

private lemma sched_lvar_eq {timeoutInit N : ℕ} {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : SchedStepT (chandraTouegAlg timeoutInit) κ κ') (p q : Fin N) :
    ((κ'.lstate p).lvar q) = ((κ.lstate p).lvar q) := by
  rcases h with ⟨_, htr, _, _, _⟩
  rcases htr p with hst | hcr
  · rw [templateStep_stutter_iff] at hst; rw [hst]
  · rw [templateStep_crash_iff] at hcr; exact (hcr.2.2 q).2.symm

private lemma sched_lstate_eq_of_correct {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : SchedStepT (chandraTouegAlg timeoutInit) κ κ') {p : Fin N}
    (hc : IsCorrectProc κ' p) : κ'.lstate p = κ.lstate p := by
  rcases h with ⟨_, htr, _, _, _⟩
  rcases htr p with hst | hcr
  · rw [templateStep_stutter_iff] at hst; exact hst.symm
  · rw [templateStep_crash_iff] at hcr
    rw [isCorrectProc_iff] at hc
    exact False.elim (hc (by simpa using hcr.2.1))

private lemma snd_not_enabled {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : SndStepT (chandraTouegAlg timeoutInit) κ κ') {p : Fin N}
    (hn : ¬ ProcEnabled κ p (chandraTouegAlg timeoutInit).locSnd) :
    κ'.lstate p = κ.lstate p ∧ κ'.active p = κ.active p ∧ ∀ r, κ'.buf p r = κ.buf p r := by
  have hfrz := h.1 p hn
  have hst := hfrz.1
  rw [templateStep_stutter_iff] at hst
  exact ⟨hst.symm, hfrz.2.1.symm, fun r ↦ (hfrz.2.2 r).symm⟩

private lemma snd_enabled {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : SndStepT (chandraTouegAlg timeoutInit) κ κ') {p : Fin N}
    (he : ProcEnabled κ p (chandraTouegAlg timeoutInit).locSnd) :
    κ'.active p = false ∧ (κ.lstate p).pc = .sendAlive ∧ (κ'.lstate p).pc = .rcvAlive ∧
      (∀ r, κ'.buf p r = {((), 0)} ∪ κ.buf p r) ∧
      ∀ q, (κ'.lstate p).lvar q = ctNextVal .sendAlive ∅ ((κ.lstate p).lvar q) := by
  rcases h.2 p he with ⟨⟨m, hpred⟩, hact⟩
  rcases hpred with ⟨_, hadd, htr⟩
  rw [templateStep_csnd_iff] at htr
  rcases htr with ⟨hpc, hpc', _, _, hlvar⟩
  simp only [chandraTouegAlg_locSnd, Set.mem_singleton_iff] at hpc
  rw [hpc] at hpc' hlvar
  cases m
  refine ⟨hact, hpc, by simpa using hpc', hadd, hlvar⟩

private lemma snd_buf_subset {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : SndStepT (chandraTouegAlg timeoutInit) κ κ') (s r : Fin N) :
    κ.buf s r ⊆ κ'.buf s r := by
  by_cases he : ProcEnabled κ s (chandraTouegAlg timeoutInit).locSnd
  · rw [(snd_enabled h he).2.2.2.1 r]
    exact Set.subset_union_right
  · rw [(snd_not_enabled h he).2.2 r]

private lemma rcv_not_enabled {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : RcvStepT (chandraTouegAlg timeoutInit) κ κ') {p : Fin N}
    (hn : ¬ ProcEnabled κ p (chandraTouegAlg timeoutInit).locRcv) :
    κ'.lstate p = κ.lstate p ∧ κ'.active p = κ.active p ∧ ∀ s, κ'.buf s p = κ.buf s p := by
  have hfrz := h.1 p hn
  have hst := hfrz.1
  rw [templateStep_stutter_iff] at hst
  exact ⟨hst.symm, hfrz.2.1.symm, fun s ↦ (hfrz.2.2 s).symm⟩

private lemma rcv_enabled {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : RcvStepT (chandraTouegAlg timeoutInit) κ κ') {p : Fin N}
    (he : ProcEnabled κ p (chandraTouegAlg timeoutInit).locRcv) :
    κ'.active p = false ∧ (κ.lstate p).pc = .rcvAlive ∧ (κ'.lstate p).pc = .checkTimeout ∧
      ∃ S : Fin N → Set (Unit × ℕ),
        (∀ s, S s ∩ κ'.buf s p = ∅) ∧ (∀ s, κ'.buf s p ∪ S s = κ.buf s p) ∧
        ∀ q, (κ'.lstate p).lvar q =
          ctNextVal .rcvAlive (detagMsgs (S q)) ((κ.lstate p).lvar q) := by
  rcases h.2 p he with ⟨⟨S, hpred⟩, hact⟩
  rcases hpred with ⟨hdisj, hunion, htr⟩
  rw [templateStep_crcv_iff] at htr
  rcases htr with ⟨hpc, hpc', _, _, hlvar⟩
  simp only [chandraTouegAlg_locRcv, Set.mem_singleton_iff] at hpc
  rw [hpc] at hpc' hlvar
  exact ⟨hact, hpc, by simpa using hpc', S, hdisj, hunion, hlvar⟩

private lemma comp_not_enabled {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : CompStepT (chandraTouegAlg timeoutInit) κ κ') {p : Fin N}
    (hn : ¬ ProcEnabled κ p (chandraTouegAlg timeoutInit).locComp) :
    κ'.lstate p = κ.lstate p ∧ κ'.active p = κ.active p := by
  rcases h.2.1 p hn with ⟨hst, hact⟩
  rw [templateStep_stutter_iff] at hst
  exact ⟨hst.symm, hact⟩

private lemma comp_enabled {timeoutInit N : ℕ}
    {κ κ' : TimedConfig CTLoc Unit CTDatum N}
    (h : CompStepT (chandraTouegAlg timeoutInit) κ κ') {p : Fin N}
    (he : ProcEnabled κ p (chandraTouegAlg timeoutInit).locComp) :
    κ'.active p = false ∧ (κ.lstate p).pc = .checkTimeout ∧ (κ'.lstate p).pc = .sendAlive ∧
      ∀ q, (κ'.lstate p).lvar q = ctNextVal .checkTimeout ∅ ((κ.lstate p).lvar q) := by
  rcases h.1 p he with ⟨htr, hact⟩
  rw [templateStep_comp_iff] at htr
  rcases htr with ⟨hpc, hpc', _, _, hlvar⟩
  simp only [chandraTouegAlg_locComp, Set.mem_singleton_iff] at hpc
  rw [hpc] at hpc' hlvar
  exact ⟨hact, hpc, by simpa using hpc', hlvar⟩

/-- Step 1 (at most one active step per round): in every round `k`, process `p` is enabled in at
most one of the three active sub-rounds `4 * k + 1 (Snd)`, `4 * k + 2 (Rcv)`, `4 * k + 3 (Comp)`. -/
theorem ct_round_at_most_one_step {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) (k : ℕ) (p : Fin N) :
    (ProcEnabled (π (4 * k + 1)) p (chandraTouegAlg timeoutInit).locSnd →
      ¬ ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg timeoutInit).locRcv ∧
      ¬ ProcEnabled (π (4 * k + 3)) p (chandraTouegAlg timeoutInit).locComp) ∧
    (ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg timeoutInit).locRcv →
      ¬ ProcEnabled (π (4 * k + 3)) p (chandraTouegAlg timeoutInit).locComp) := by
  have hk := hrun.2 k
  refine ⟨fun hs ↦ ?_, fun hr hc ↦ ?_⟩
  · have hact2 : (π (4 * k + 2)).active p = false := (snd_enabled hk.2.1 hs).1
    have hnr : ¬ ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg timeoutInit).locRcv := by
      intro hr; simp [procEnabled_def, hact2] at hr
    have hact3 : (π (4 * k + 3)).active p = false := by
      rw [(rcv_not_enabled hk.2.2.1 hnr).2.1, hact2]
    refine ⟨hnr, fun hc ↦ ?_⟩
    simp [procEnabled_def, hact3] at hc
  · have hact3 : (π (4 * k + 3)).active p = false := (rcv_enabled hk.2.2.1 hr).1
    simp [procEnabled_def, hact3] at hc

/-- Positive-round (`k ≥ 1`, `4k - 3 .. 4k - 1`) version of `ct_round_at_most_one_step`. -/
theorem ct_round_at_most_one_step_pos {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) {k : ℕ} (hk : 0 < k)
    (p : Fin N) :
    (ProcEnabled (π (4 * k - 3)) p (chandraTouegAlg timeoutInit).locSnd →
      ¬ ProcEnabled (π (4 * k - 2)) p (chandraTouegAlg timeoutInit).locRcv ∧
      ¬ ProcEnabled (π (4 * k - 1)) p (chandraTouegAlg timeoutInit).locComp) ∧
    (ProcEnabled (π (4 * k - 2)) p (chandraTouegAlg timeoutInit).locRcv →
      ¬ ProcEnabled (π (4 * k - 1)) p (chandraTouegAlg timeoutInit).locComp) := by
  have h1 : 4 * (k - 1) + 1 = 4 * k - 3 := by omega
  have h2 : 4 * (k - 1) + 2 = 4 * k - 2 := by omega
  have h3 : 4 * (k - 1) + 3 = 4 * k - 1 := by omega
  rw [← h1, ← h2, ← h3]
  exact ct_round_at_most_one_step hrun (k - 1) p

private lemma ct_lvar_succ_cases {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (p q : Fin N) (t : ℕ) :
    ((t % 4 = 2 → ¬ ProcEnabled (π t) p (chandraTouegAlg timeoutInit).locRcv) ∧
        ((π (t + 1)).lstate p).lvar q = ((π t).lstate p).lvar q) ∨
      (t % 4 = 1 ∧
        ((π (t + 1)).lstate p).lvar q = ctNextVal .sendAlive ∅ (((π t).lstate p).lvar q)) ∨
      (t % 4 = 2 ∧ ProcEnabled (π t) p (chandraTouegAlg timeoutInit).locRcv ∧
        ∃ S : Fin N → Set (Unit × ℕ),
          (∀ s, S s ∩ (π (t + 1)).buf s p = ∅) ∧
          (∀ s, (π (t + 1)).buf s p ∪ S s = (π t).buf s p) ∧
          ((π (t + 1)).lstate p).lvar q =
            ctNextVal .rcvAlive (detagMsgs (S q)) (((π t).lstate p).lvar q)) ∨
      (t % 4 = 3 ∧
        ((π (t + 1)).lstate p).lvar q =
          ctNextVal .checkTimeout ∅ (((π t).lstate p).lvar q)) := by
  obtain ⟨k, hmod, hk⟩ : ∃ k,
      (t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3) ∧
      (SchedStepT (chandraTouegAlg timeoutInit) (π (4 * k)) (π (4 * k + 1)) ∧
        SndStepT (chandraTouegAlg timeoutInit) (π (4 * k + 1)) (π (4 * k + 2)) ∧
        RcvStepT (chandraTouegAlg timeoutInit) (π (4 * k + 2)) (π (4 * k + 3)) ∧
        CompStepT (chandraTouegAlg timeoutInit) (π (4 * k + 3)) (π (4 * k + 4))) :=
    ⟨t / 4, by omega, hrun.2 (t / 4)⟩
  rcases hmod with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨fun h ↦ by omega, sched_lvar_eq hk.1 p q⟩
  · by_cases he : ProcEnabled (π (4 * k + 1)) p (chandraTouegAlg timeoutInit).locSnd
    · exact Or.inr (Or.inl ⟨by omega, (snd_enabled hk.2.1 he).2.2.2.2 q⟩)
    · exact Or.inl ⟨fun h ↦ by omega,
        congrArg (fun ls ↦ ls.lvar q) (snd_not_enabled hk.2.1 he).1⟩
  · by_cases he : ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg timeoutInit).locRcv
    · right; right; left; refine ⟨by omega, he, ?_⟩
      obtain ⟨_, _, _, S, hdisj, hunion, hlvar⟩ := rcv_enabled hk.2.2.1 he
      exact ⟨S, hdisj, hunion, hlvar q⟩
    · exact Or.inl ⟨fun _ ↦ he, congrArg (fun ls ↦ ls.lvar q) (rcv_not_enabled hk.2.2.1 he).1⟩
  · by_cases he : ProcEnabled (π (4 * k + 3)) p (chandraTouegAlg timeoutInit).locComp
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, (comp_enabled hk.2.2.2 he).2.2.2 q⟩))
    · exact Or.inl ⟨fun h ↦ by omega,
        congrArg (fun ls ↦ ls.lvar q) (comp_not_enabled hk.2.2.2 he).1⟩

private lemma waitingTime_ctNextVal_le (l : CTLoc) (S : Set Unit) (d : CTDatum) :
    (ctNextVal l S d).waitingTime ≤ d.waitingTime + 1 := by
  cases l with
  | sendAlive => simp
  | rcvAlive =>
    classical
    by_cases hS : S.Nonempty
    · by_cases hs : d.suspected <;> simp [ctNextVal_rcvAlive_of_nonempty hS, hs]
    · simp [ctNextVal_rcvAlive_of_not_nonempty hS]
  | checkTimeout =>
    by_cases h : (!d.suspected && decide (d.timeout ≤ d.waitingTime)) = true <;> simp [h]
  | crashed => simp

private lemma timeout_ctNextVal_mono (l : CTLoc) (S : Set Unit) (d : CTDatum) :
    d.timeout ≤ (ctNextVal l S d).timeout := by
  cases l with
  | sendAlive => simp
  | rcvAlive =>
    classical
    by_cases hS : S.Nonempty
    · by_cases hs : d.suspected <;> simp [ctNextVal_rcvAlive_of_nonempty hS, hs]
    · simp [ctNextVal_rcvAlive_of_not_nonempty hS]
  | checkTimeout =>
    by_cases h : (!d.suspected && decide (d.timeout ≤ d.waitingTime)) = true <;> simp [h]
  | crashed => simp

/-- `timeout` never decreases along an `IsTimedSubroundRun`. -/
theorem ct_timeout_mono_step {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) (p q : Fin N) (t : ℕ) :
    (((π t).lstate p).lvar q).timeout ≤ (((π (t + 1)).lstate p).lvar q).timeout := by
  rcases ct_lvar_succ_cases hrun p q t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, S, _, _, h⟩ | ⟨_, h⟩
  · rw [h]
  · rw [h]; exact timeout_ctNextVal_mono .sendAlive ∅ _
  · rw [h]; exact timeout_ctNextVal_mono .rcvAlive _ _
  · rw [h]; exact timeout_ctNextVal_mono .checkTimeout ∅ _

/-- `timeout` is monotone along any `IsTimedSubroundRun`. -/
theorem ct_timeout_mono {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) (p q : Fin N)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (((π t₁).lstate p).lvar q).timeout ≤ (((π t₂).lstate p).lvar q).timeout := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc]; exact le_trans ih (ct_timeout_mono_step hrun p q (t₁ + d))

/-- Waiting time never changes during the `Schedule` sub-round. -/
theorem ct_sched_waitingTime_eq {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) (k : ℕ) (p q : Fin N) :
    (((π (4 * k + 1)).lstate p).lvar q).waitingTime =
      (((π (4 * k)).lstate p).lvar q).waitingTime := by
  rw [sched_lvar_eq (hrun.2 k).1 p q]

/-- Within a single round `k`, `waitingTime` increases by at most `1` at every sub-round boundary
`4 * k + r` (`r ≤ 4`). -/
theorem ct_subround_waitingTime_le {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) (k : ℕ) (p q : Fin N) :
    (((π (4 * k + 1)).lstate p).lvar q).waitingTime ≤
        (((π (4 * k)).lstate p).lvar q).waitingTime + 1 ∧
      (((π (4 * k + 2)).lstate p).lvar q).waitingTime ≤
        (((π (4 * k)).lstate p).lvar q).waitingTime + 1 ∧
      (((π (4 * k + 3)).lstate p).lvar q).waitingTime ≤
        (((π (4 * k)).lstate p).lvar q).waitingTime + 1 ∧
      (((π (4 * k + 4)).lstate p).lvar q).waitingTime ≤
        (((π (4 * k)).lstate p).lvar q).waitingTime + 1 := by
  have hk := hrun.2 k
  have h1 : ((π (4 * k + 1)).lstate p).lvar q = ((π (4 * k)).lstate p).lvar q :=
    sched_lvar_eq hk.1 p q
  have hw1 : (((π (4 * k + 1)).lstate p).lvar q).waitingTime =
      (((π (4 * k)).lstate p).lvar q).waitingTime := congrArg CTDatum.waitingTime h1
  have hmono := ct_round_at_most_one_step hrun k p
  by_cases hs : ProcEnabled (π (4 * k + 1)) p (chandraTouegAlg timeoutInit).locSnd
  · have h2 : (((π (4 * k + 2)).lstate p).lvar q).waitingTime =
        (((π (4 * k)).lstate p).lvar q).waitingTime + 1 := by
      rw [(snd_enabled hk.2.1 hs).2.2.2.2 q, h1]; simp
    have h3 : (((π (4 * k + 3)).lstate p).lvar q).waitingTime =
        (((π (4 * k)).lstate p).lvar q).waitingTime + 1 := by
      rw [(rcv_not_enabled hk.2.2.1 (hmono.1 hs).1).1, h2]
    have h4 : (((π (4 * k + 4)).lstate p).lvar q).waitingTime =
        (((π (4 * k)).lstate p).lvar q).waitingTime + 1 := by
      rw [(comp_not_enabled hk.2.2.2 (hmono.1 hs).2).1, h3]
    omega
  · have h2 : ((π (4 * k + 2)).lstate p).lvar q = ((π (4 * k)).lstate p).lvar q := by
      rw [(snd_not_enabled hk.2.1 hs).1, h1]
    have hw2 : (((π (4 * k + 2)).lstate p).lvar q).waitingTime =
        (((π (4 * k)).lstate p).lvar q).waitingTime := congrArg CTDatum.waitingTime h2
    by_cases hr : ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg timeoutInit).locRcv
    · obtain ⟨_, _, _, S, _, _, hlvar⟩ := rcv_enabled hk.2.2.1 hr
      have h3 : (((π (4 * k + 3)).lstate p).lvar q).waitingTime ≤
          (((π (4 * k)).lstate p).lvar q).waitingTime + 1 := by
        rw [hlvar q, h2]; exact waitingTime_ctNextVal_le .rcvAlive _ _
      have h4 : (((π (4 * k + 4)).lstate p).lvar q).waitingTime ≤
          (((π (4 * k)).lstate p).lvar q).waitingTime + 1 := by
        rw [(comp_not_enabled hk.2.2.2 (hmono.2 hr)).1]; exact h3
      omega
    · have h3 : ((π (4 * k + 3)).lstate p).lvar q = ((π (4 * k)).lstate p).lvar q := by
        rw [(rcv_not_enabled hk.2.2.1 hr).1, h2]
      have hw3 : (((π (4 * k + 3)).lstate p).lvar q).waitingTime =
          (((π (4 * k)).lstate p).lvar q).waitingTime := congrArg CTDatum.waitingTime h3
      by_cases hc : ProcEnabled (π (4 * k + 3)) p (chandraTouegAlg timeoutInit).locComp
      · have h4 : (((π (4 * k + 4)).lstate p).lvar q).waitingTime ≤
            (((π (4 * k)).lstate p).lvar q).waitingTime + 1 := by
          rw [(comp_enabled hk.2.2.2 hc).2.2.2 q, h3]
          exact waitingTime_ctNextVal_le .checkTimeout ∅ _
        omega
      · have hw4 : (((π (4 * k + 4)).lstate p).lvar q).waitingTime =
            (((π (4 * k)).lstate p).lvar q).waitingTime := by
          rw [(comp_not_enabled hk.2.2.2 hc).1, hw3]
        omega

/-- Step 1: `waitingTime` increases by at most `1` across each round `k ≥ 1`. -/
theorem ct_round_waitingTime_le_succ {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) {k : ℕ} (hk : 0 < k)
    (p q : Fin N) :
    (((π (4 * k)).lstate p).lvar q).waitingTime ≤
      (((π (4 * (k - 1))).lstate p).lvar q).waitingTime + 1 := by
  have heq : 4 * (k - 1) + 4 = 4 * k := by omega
  rw [← heq]; exact (ct_subround_waitingTime_le hrun (k - 1) p q).2.2.2

/-- Waiting time at `4 * k₂` exceeds `waitingTime` at `4 * k₁` by at most `k₂ - k₁`. -/
theorem ct_rounds_waitingTime_le {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π) (p q : Fin N)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (((π (4 * k₂)).lstate p).lvar q).waitingTime ≤
      (((π (4 * k₁)).lstate p).lvar q).waitingTime + (k₂ - k₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := (ct_subround_waitingTime_le hrun (k₁ + d) p q).2.2.2
    have heq : 4 * (k₁ + (d + 1)) = 4 * (k₁ + d) + 4 := by omega
    rw [heq]; omega

end StepDecomposition

section ProgressUnderPS2

/-- Process `i` executes an active transition (`Snd`, `Rcv`, or `Comp`) during round `m`. -/
def CTActiveInRound {timeoutInit N : ℕ}
    (π : ℕ → TimedConfig CTLoc Unit CTDatum N) (i : Fin N) (m : ℕ) : Prop :=
  ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd ∨
    ProcEnabled (π (4 * m + 2)) i (chandraTouegAlg timeoutInit).locRcv ∨
    ProcEnabled (π (4 * m + 3)) i (chandraTouegAlg timeoutInit).locComp

private lemma ct_activeInRound_of_active1 {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (i : Fin N) (m : ℕ) (hact : (π (4 * m + 1)).active i = true)
    (hnc : ((π (4 * m + 1)).lstate i).pc ≠ .crashed) :
    CTActiveInRound (timeoutInit := timeoutInit) π i m := by
  have hk := hrun.2 m
  cases hpc : ((π (4 * m + 1)).lstate i).pc with
  | crashed => exact False.elim (hnc hpc)
  | sendAlive => exact Or.inl (by simp [procEnabled_def, hact, hpc])
  | rcvAlive =>
    have hns : ¬ ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd := by
      simp [procEnabled_def, hpc]
    have hfrz := snd_not_enabled hk.2.1 hns
    exact Or.inr (Or.inl (by simp [procEnabled_def, hfrz.1, hfrz.2.1, hact, hpc]))
  | checkTimeout =>
    have hns : ¬ ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd := by
      simp [procEnabled_def, hpc]
    have hfrz1 := snd_not_enabled hk.2.1 hns
    have hnr : ¬ ProcEnabled (π (4 * m + 2)) i (chandraTouegAlg timeoutInit).locRcv := by
      simp [procEnabled_def, hfrz1.1, hpc]
    have hfrz2 := rcv_not_enabled hk.2.2.1 hnr
    exact Or.inr (Or.inr (by
      simp [procEnabled_def, hfrz2.1, hfrz2.2.1, hfrz1.1, hfrz1.2.1, hact, hpc]))

private lemma ct_enabled_shift {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (i : Fin N) (t : ℕ)
    (hen : ProcEnabled (π t) i (chandraTouegAlg timeoutInit).locSnd ∨
      ProcEnabled (π t) i (chandraTouegAlg timeoutInit).locRcv ∨
      ProcEnabled (π t) i (chandraTouegAlg timeoutInit).locComp) :
    CTActiveInRound (timeoutInit := timeoutInit) π i (t / 4) := by
  let m := t / 4
  have hk := hrun.2 m
  have hact_t : (π t).active i = true := by
    rcases hen with h | h | h <;> exact h.1
  have hnc_t : ((π t).lstate i).pc ≠ .crashed := by
    rcases hen with h | h | h
    · have := h.2; simp only [chandraTouegAlg_locSnd, Set.mem_singleton_iff] at this; simp [this]
    · have := h.2; simp only [chandraTouegAlg_locRcv, Set.mem_singleton_iff] at this; simp [this]
    · have := h.2; simp only [chandraTouegAlg_locComp, Set.mem_singleton_iff] at this; simp [this]
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have ht : 4 * m = t := by omega
    have := hk.1.1 i
    rw [ht, hact_t] at this; cases this
  · have ht : 4 * m + 1 = t := by omega
    rw [← ht] at hact_t hnc_t
    exact ct_activeInRound_of_active1 hrun i m hact_t hnc_t
  · have ht : 4 * m + 2 = t := by omega
    rw [← ht] at hact_t
    by_cases hs : ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd
    · exact Or.inl hs
    · have hfrz := snd_not_enabled hk.2.1 hs
      have hact1 : (π (4 * m + 1)).active i = true := by rw [← hfrz.2.1, hact_t]
      have hnc1 : IsCorrectProc (π (4 * m + 1)) i :=
        isCorrectProc_of_le_timed hrun (t' := 4 * m + 2) (by omega) (by rw [ht]; exact hnc_t)
      exact ct_activeInRound_of_active1 hrun i m hact1 hnc1
  · have ht : 4 * m + 3 = t := by omega
    rw [← ht] at hact_t
    by_cases hs : ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd
    · exact Or.inl hs
    · by_cases hr : ProcEnabled (π (4 * m + 2)) i (chandraTouegAlg timeoutInit).locRcv
      · exact Or.inr (Or.inl hr)
      · have hfrz1 := snd_not_enabled hk.2.1 hs
        have hfrz2 := rcv_not_enabled hk.2.2.1 hr
        have hact1 : (π (4 * m + 1)).active i = true := by
          rw [← hfrz1.2.1, ← hfrz2.2.1, hact_t]
        have hnc1 : IsCorrectProc (π (4 * m + 1)) i :=
          isCorrectProc_of_le_timed hrun (t' := 4 * m + 3) (by omega) (by rw [ht]; exact hnc_t)
        exact ct_activeInRound_of_active1 hrun i m hact1 hnc1

/-- Within every `Φ + 1`-round window `[k₀, k₀ + Φ]` where `i` stays correct through
`4 * (k₀ + Φ + 1)`, `i` takes an active step in at least one round `m ∈ [k₀, k₀ + Φ]`. -/
theorem ct_ps2_activeInRound {timeoutInit Φ N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π)
    (k₀ : ℕ) (i : Fin N) (hc : IsCorrectProc (π (4 * (k₀ + Φ + 1))) i) :
    ∃ m, k₀ ≤ m ∧ m ≤ k₀ + Φ ∧ CTActiveInRound (timeoutInit := timeoutInit) π i m := by
  have hcorr : ∀ l, 4 * (k₀ + 1) - 3 ≤ l → l ≤ 4 * ((k₀ + 1) + Φ) →
      ((π l).lstate i).pc ≠ (chandraTouegAlg timeoutInit).locCrash := by
    intro l _ hl2
    exact isCorrectProc_of_le_timed hrun (by omega) hc
  obtain ⟨t, ht1, ht2, hen⟩ := hps2 i (k₀ + 1) (Nat.succ_pos k₀) hcorr
  have hact := ct_enabled_shift hrun i t hen
  have hm_ge : k₀ ≤ t / 4 := by omega
  have hm_le : t / 4 ≤ k₀ + Φ := by
    by_contra hgt
    have h4 : t = 4 * (k₀ + Φ + 1) := by omega
    rw [h4] at hen
    have hfalse : (π (4 * (k₀ + Φ + 1))).active i = false := (hrun.2 (k₀ + Φ + 1)).1.1 i
    rcases hen with h | h | h <;> (rw [procEnabled_def] at h; simp [hfalse] at h)
  exact ⟨t / 4, hm_ge, hm_le, hact⟩

private def ctExecLoc {timeoutInit N : ℕ}
    (π : ℕ → TimedConfig CTLoc Unit CTDatum N) (i : Fin N) (m : ℕ) (loc : CTLoc) : Prop :=
  match loc with
  | .sendAlive => ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd
  | .rcvAlive => ProcEnabled (π (4 * m + 2)) i (chandraTouegAlg timeoutInit).locRcv
  | .checkTimeout => ProcEnabled (π (4 * m + 3)) i (chandraTouegAlg timeoutInit).locComp
  | .crashed => False

private lemma ct_round_pc_step {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (m : ℕ) (i : Fin N) (hc : IsCorrectProc (π (4 * (m + 1))) i) :
    (¬ CTActiveInRound (timeoutInit := timeoutInit) π i m →
      (π (4 * (m + 1))).lstate i = (π (4 * m)).lstate i) ∧
    (CTActiveInRound (timeoutInit := timeoutInit) π i m →
      ctExecLoc (timeoutInit := timeoutInit) π i m ((π (4 * m)).lstate i).pc ∧
      ((π (4 * (m + 1))).lstate i).pc = ctNextLoc ((π (4 * m)).lstate i).pc) := by
  have hk := hrun.2 m
  have heq : 4 * (m + 1) = 4 * m + 4 := by omega
  have hc1 : IsCorrectProc (π (4 * m + 1)) i := isCorrectProc_of_le_timed hrun (by omega) hc
  have hc0 : IsCorrectProc (π (4 * m)) i := isCorrectProc_of_le_timed hrun (by omega) hc
  have h1 : (π (4 * m + 1)).lstate i = (π (4 * m)).lstate i := sched_lstate_eq_of_correct hk.1 hc1
  rw [heq]
  constructor
  · intro hn
    have hns : ¬ ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd :=
      fun h ↦ hn (Or.inl h)
    have hnr : ¬ ProcEnabled (π (4 * m + 2)) i (chandraTouegAlg timeoutInit).locRcv :=
      fun h ↦ hn (Or.inr (Or.inl h))
    have hnc : ¬ ProcEnabled (π (4 * m + 3)) i (chandraTouegAlg timeoutInit).locComp :=
      fun h ↦ hn (Or.inr (Or.inr h))
    rw [(comp_not_enabled hk.2.2.2 hnc).1, (rcv_not_enabled hk.2.2.1 hnr).1,
      (snd_not_enabled hk.2.1 hns).1, h1]
  · intro ha
    have hm1 := ct_round_at_most_one_step hrun m i
    rcases ha with hs | hr | hcs
    · have hse := snd_enabled hk.2.1 hs
      have hpc0 : ((π (4 * m)).lstate i).pc = .sendAlive := by rw [← h1]; exact hse.2.1
      rw [hpc0, (comp_not_enabled hk.2.2.2 (hm1.1 hs).2).1,
        (rcv_not_enabled hk.2.2.1 (hm1.1 hs).1).1]
      exact ⟨hs, hse.2.2.1⟩
    · have hre := rcv_enabled hk.2.2.1 hr
      have hns : ¬ ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd :=
        fun hs ↦ (hm1.1 hs).1 hr
      have hpc0 : ((π (4 * m)).lstate i).pc = .rcvAlive := by
        rw [← h1, ← (snd_not_enabled hk.2.1 hns).1]; exact hre.2.1
      rw [hpc0, (comp_not_enabled hk.2.2.2 (hm1.2 hr)).1]
      exact ⟨hr, hre.2.2.1⟩
    · have hce := comp_enabled hk.2.2.2 hcs
      have hns : ¬ ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd :=
        fun hs ↦ (hm1.1 hs).2 hcs
      have hnr : ¬ ProcEnabled (π (4 * m + 2)) i (chandraTouegAlg timeoutInit).locRcv :=
        fun hr ↦ hm1.2 hr hcs
      have hpc0 : ((π (4 * m)).lstate i).pc = .checkTimeout := by
        rw [← h1, ← (snd_not_enabled hk.2.1 hns).1, ← (rcv_not_enabled hk.2.2.1 hnr).1]
        exact hce.2.1
      rw [hpc0]
      exact ⟨hcs, hce.2.2.1⟩

private def ctDist (target cur : CTLoc) : ℕ :=
  if cur = target then 0
  else if ctNextLoc cur = target then 1
  else if ctNextLoc (ctNextLoc cur) = target then 2
  else 3

private lemma ctDist_le_two {target cur : CTLoc} (ht : target ≠ .crashed) (hc : cur ≠ .crashed) :
    ctDist target cur ≤ 2 := by
  cases target <;> cases cur <;> simp_all [ctDist]

private lemma ctDist_next {target cur : CTLoc} (ht : target ≠ .crashed) (hc : cur ≠ .crashed)
    (hne : cur ≠ target) : ctDist target (ctNextLoc cur) + 1 = ctDist target cur := by
  cases target <;> cases cur <;> simp_all [ctDist]

private lemma ct_exists_exec_of_three {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (i : Fin N) {k₀ K m₁ m₂ m₃ : ℕ} (hm1 : k₀ ≤ m₁) (hm12 : m₁ < m₂) (hm23 : m₂ < m₃)
    (hm3K : m₃ < K) (hc : IsCorrectProc (π (4 * K)) i)
    (ha1 : CTActiveInRound (timeoutInit := timeoutInit) π i m₁)
    (ha2 : CTActiveInRound (timeoutInit := timeoutInit) π i m₂)
    (ha3 : CTActiveInRound (timeoutInit := timeoutInit) π i m₃)
    (target : CTLoc) (htarg : target ≠ .crashed) :
    ∃ m, k₀ ≤ m ∧ m < K ∧ ctExecLoc (timeoutInit := timeoutInit) π i m target := by
  by_contra hno
  push Not at hno
  have hstep_le : ∀ m, k₀ ≤ m → m < K →
      ctDist target ((π (4 * (m + 1))).lstate i).pc ≤
        ctDist target ((π (4 * m)).lstate i).pc := by
    intro m hm1' hm2'
    have hcm1 : IsCorrectProc (π (4 * (m + 1))) i := isCorrectProc_of_le_timed hrun (by omega) hc
    have hcm0 : IsCorrectProc (π (4 * m)) i := isCorrectProc_of_le_timed hrun (by omega) hc
    have hps := ct_round_pc_step hrun m i hcm1
    by_cases ha : CTActiveInRound (timeoutInit := timeoutInit) π i m
    · have ⟨hex, hnext⟩ := hps.2 ha
      have hne : ((π (4 * m)).lstate i).pc ≠ target := fun heq ↦
        hno m hm1' hm2' (heq ▸ hex)
      rw [hnext, ← ctDist_next htarg hcm0 hne]; omega
    · rw [hps.1 ha]
  have hmono : ∀ a b, k₀ ≤ a → a ≤ b → b ≤ K →
      ctDist target ((π (4 * b)).lstate i).pc ≤ ctDist target ((π (4 * a)).lstate i).pc := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (hstep_le (a + d) (by omega) (by omega)) (ih (by omega))
  have hdec : ∀ m, k₀ ≤ m → m < K → CTActiveInRound (timeoutInit := timeoutInit) π i m →
      ctDist target ((π (4 * (m + 1))).lstate i).pc + 1 =
        ctDist target ((π (4 * m)).lstate i).pc := by
    intro m hm1' hm2' ha
    have hcm1 : IsCorrectProc (π (4 * (m + 1))) i := isCorrectProc_of_le_timed hrun (by omega) hc
    have hcm0 : IsCorrectProc (π (4 * m)) i := isCorrectProc_of_le_timed hrun (by omega) hc
    have ⟨hex, hnext⟩ := (ct_round_pc_step hrun m i hcm1).2 ha
    have hne : ((π (4 * m)).lstate i).pc ≠ target := fun heq ↦
      hno m hm1' hm2' (heq ▸ hex)
    rw [hnext]; exact ctDist_next htarg hcm0 hne
  have hle2 : ctDist target ((π (4 * m₁)).lstate i).pc ≤ 2 :=
    ctDist_le_two htarg (isCorrectProc_of_le_timed hrun (by omega) hc)
  have hd1 := hdec m₁ hm1 (by omega) ha1
  have hm12_le := hmono (m₁ + 1) m₂ (by omega) (by omega) (by omega)
  have hd2 := hdec m₂ (by omega) (by omega) ha2
  have hm23_le := hmono (m₂ + 1) m₃ (by omega) (by omega) (by omega)
  have hd3 := hdec m₃ (by omega) hm3K ha3
  omega

/-- Step 2: whenever `i` remains correct through round `k₀ + 3 * (Φ + 1)`, `i` executes each of
`.sendAlive`, `.rcvAlive`, and `.checkTimeout` at least once during `[k₀, k₀ + 3 * (Φ + 1) - 1]`. -/
theorem ct_window_executes_all_locs {timeoutInit Φ N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π)
    (k₀ : ℕ) (i : Fin N) (hc : IsCorrectProc (π (4 * (k₀ + 3 * (Φ + 1)))) i) :
    (∃ m, k₀ ≤ m ∧ m < k₀ + 3 * (Φ + 1) ∧
      ProcEnabled (π (4 * m + 1)) i (chandraTouegAlg timeoutInit).locSnd) ∧
    (∃ m, k₀ ≤ m ∧ m < k₀ + 3 * (Φ + 1) ∧
      ProcEnabled (π (4 * m + 2)) i (chandraTouegAlg timeoutInit).locRcv) ∧
    (∃ m, k₀ ≤ m ∧ m < k₀ + 3 * (Φ + 1) ∧
      ProcEnabled (π (4 * m + 3)) i (chandraTouegAlg timeoutInit).locComp) := by
  obtain ⟨m₁, hm1_lo, hm1_hi, ha1⟩ := ct_ps2_activeInRound hrun hps2 k₀ i
    (isCorrectProc_of_le_timed hrun (by omega) hc)
  obtain ⟨m₂, hm2_lo, hm2_hi, ha2⟩ := ct_ps2_activeInRound hrun hps2 (k₀ + (Φ + 1)) i
    (isCorrectProc_of_le_timed hrun (by omega) hc)
  obtain ⟨m₃, hm3_lo, hm3_hi, ha3⟩ := ct_ps2_activeInRound hrun hps2 (k₀ + 2 * (Φ + 1)) i
    (isCorrectProc_of_le_timed hrun (by omega) hc)
  exact ⟨ct_exists_exec_of_three hrun i hm1_lo (by omega) (by omega) (by omega) hc ha1 ha2 ha3
      .sendAlive (by simp),
    ct_exists_exec_of_three hrun i hm1_lo (by omega) (by omega) (by omega) hc ha1 ha2 ha3
      .rcvAlive (by simp),
    ct_exists_exec_of_three hrun i hm1_lo (by omega) (by omega) (by omega) hc ha1 ha2 ha3
      .checkTimeout (by simp)⟩

end ProgressUnderPS2

section SafetyGuardAndStrongAccuracy

/-- Parametric timeout safety guard `g(Δ, Φ) := 6 * (Φ + 1) + Δ + 1`. -/
def ctSafetyGuard (Δ Φ : ℕ) : ℕ := 6 * (Φ + 1) + Δ + 1

/-- Definitional unfolding of `ctSafetyGuard`. -/
lemma ctSafetyGuard_def (Δ Φ : ℕ) : ctSafetyGuard Δ Φ = 6 * (Φ + 1) + Δ + 1 := rfl

private lemma exists_last_zero_le (f : ℕ → ℕ) (h0 : f 0 = 0) (K : ℕ) :
    ∃ k₀ ≤ K, f k₀ = 0 ∧ ∀ m, k₀ < m → m ≤ K → f m ≠ 0 := by
  classical
  induction K with
  | zero => exact ⟨0, le_rfl, h0, fun _ h1 h2 ↦ by omega⟩
  | succ K ih =>
    by_cases hK : f (K + 1) = 0
    · exact ⟨K + 1, le_rfl, hK, fun _ h1 h2 ↦ by omega⟩
    · obtain ⟨k₀, hle, hfk, hmax⟩ := ih
      refine ⟨k₀, Nat.le_succ_of_le hle, hfk, fun m hm1 hm2 ↦ ?_⟩
      rcases eq_or_lt_of_le hm2 with rfl | hm_lt
      · exact hK
      · exact hmax m hm1 (Nat.lt_succ_iff.mp hm_lt)

private lemma ct_buf_persists_if_waiting_nz {timeoutInit N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (p q : Fin N) (m_s : ℕ) (hsend : ((), 0) ∈ (π (4 * m_s + 2)).buf q p)
    (d : ℕ) (hcorr : IsCorrectProc (π (4 * (m_s + d) + 1)) p)
    (hnz : ∀ m, m_s ≤ m → m < m_s + d →
      (((π (4 * (m + 1))).lstate p).lvar q).waitingTime ≠ 0) :
    ((), d) ∈ (π (4 * (m_s + d) + 2)).buf q p := by
  induction d with
  | zero => simpa using hsend
  | succ d ih =>
    have hprev := ih (isCorrectProc_of_le_timed hrun (by omega) hcorr)
      fun m hm1 hm2 ↦ hnz m hm1 (by omega)
    have hkm := hrun.2 (m_s + d)
    have hkm1 := hrun.2 (m_s + d + 1)
    have hbuf_rcv : ((), d) ∈ (π (4 * (m_s + d) + 3)).buf q p := by
      by_cases he : ProcEnabled (π (4 * (m_s + d) + 2)) p (chandraTouegAlg timeoutInit).locRcv
      · obtain ⟨_, _, _, S, _, hunion, hlvar⟩ := rcv_enabled hkm.2.2.1 he
        have hnc : ¬ ProcEnabled (π (4 * (m_s + d) + 3)) p
            (chandraTouegAlg timeoutInit).locComp :=
          (ct_round_at_most_one_step hrun (m_s + d) p).2 he
        have hw4 : (((π (4 * (m_s + d + 1))).lstate p).lvar q).waitingTime =
            (((π (4 * (m_s + d) + 3)).lstate p).lvar q).waitingTime := by
          have heq4 : 4 * (m_s + d + 1) = 4 * (m_s + d) + 4 := by omega
          rw [heq4, (comp_not_enabled hkm.2.2.2 hnc).1]
        have hnz_d : (((π (4 * (m_s + d) + 3)).lstate p).lvar q).waitingTime ≠ 0 := by
          rw [← hw4]; exact hnz (m_s + d) (by omega) (by omega)
        have hns : ¬ (S q).Nonempty := by
          intro hs
          have hne : (detagMsgs (S q)).Nonempty := by
            rcases hs with ⟨⟨⟨⟩, a⟩, ha⟩
            exact ⟨(), mem_detagMsgs_of_mem ha⟩
          have hw0 : (((π (4 * (m_s + d) + 3)).lstate p).lvar q).waitingTime = 0 := by
            rw [hlvar q, ctNextVal_rcvAlive_of_nonempty hne]; split_ifs <;> simp
          exact hnz_d hw0
        have hSq : S q = ∅ := Set.not_nonempty_iff_eq_empty.mp hns
        have hbeq : (π (4 * (m_s + d) + 3)).buf q p = (π (4 * (m_s + d) + 2)).buf q p := by
          have hu := hunion q
          rw [hSq, Set.union_empty] at hu
          exact hu
        rw [hbeq]; exact hprev
      · rw [(rcv_not_enabled hkm.2.2.1 he).2.2 q]; exact hprev
    have hbuf_comp : ((), d) ∈ (π (4 * (m_s + d + 1))).buf q p := by
      have heq4 : 4 * (m_s + d + 1) = 4 * (m_s + d) + 4 := by omega
      rw [heq4, ← hkm.2.2.2.2.2 q p]; exact hbuf_rcv
    have hbuf_sched : ((), d + 1) ∈ (π (4 * (m_s + d + 1) + 1)).buf q p := by
      have hc1 : IsCorrectProc (π (4 * (m_s + d + 1) + 1)) p := by
        simpa [Nat.add_assoc] using hcorr
      have hage := hkm1.1.2.2.2.1 q p hc1
      rw [hage]
      exact mem_incBufAges_of_mem hbuf_comp
    have heq2 : 4 * (m_s + (d + 1)) + 2 = 4 * (m_s + d + 1) + 2 := by omega
    rw [heq2]
    exact snd_buf_subset hkm1.2.1 q p hbuf_sched

private lemma ct_forced_delivery_reset {timeoutInit Δ N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (p q : Fin N) (m_s m_r : ℕ) (hmsr : m_s < m_r) (hΔ : Δ ≤ m_r - m_s)
    (hsnd : ProcEnabled (π (4 * m_s + 1)) q (chandraTouegAlg timeoutInit).locSnd)
    (hrcv : ProcEnabled (π (4 * m_r + 2)) p (chandraTouegAlg timeoutInit).locRcv)
    (hc_p : IsCorrectProc (π (4 * m_r + 1)) p)
    (hnz : ∀ m, m_s ≤ m → m < m_r →
      (((π (4 * (m + 1))).lstate p).lvar q).waitingTime ≠ 0) :
    (((π (4 * (m_r + 1))).lstate p).lvar q).waitingTime = 0 := by
  have hsend0 : ((), 0) ∈ (π (4 * m_s + 2)).buf q p := by
    rw [(snd_enabled (hrun.2 m_s).2.1 hsnd).2.2.2.1 p]; simp
  have hpers : ((), m_r - m_s) ∈ (π (4 * m_r + 2)).buf q p := by
    have heq : m_s + (m_r - m_s) = m_r := by omega
    have hres := ct_buf_persists_if_waiting_nz hrun p q m_s hsend0 (m_r - m_s)
      (by rwa [heq]) (fun m hm1 hm2 ↦ hnz m hm1 (by omega))
    rwa [heq] at hres
  have hkr := hrun.2 m_r
  obtain ⟨_, _, _, S, _, hunion, hlvar⟩ := rcv_enabled hkr.2.2.1 hrcv
  have hps1_app : ProcEnabled (π (4 * (m_r + 1) - 2)) p (chandraTouegAlg timeoutInit).locRcv := by
    have heq : 4 * (m_r + 1) - 2 = 4 * m_r + 2 := by omega
    rw [heq]; exact hrcv
  have hnot_rem : ((), m_r - m_s) ∉ (π (4 * m_r + 3)).buf q p := by
    intro hmem
    have heq : 4 * (m_r + 1) - 1 = 4 * m_r + 3 := by omega
    have hlt := hps1 p (m_r + 1) (Nat.succ_pos m_r) hps1_app q () (m_r - m_s)
      (by rw [heq]; exact hmem)
    omega
  have hmemS : ((), m_r - m_s) ∈ S q := by
    have hu := hunion q
    rw [← hu] at hpers
    rcases hpers with h | h
    · exact False.elim (hnot_rem h)
    · exact h
  have hne : (detagMsgs (S q)).Nonempty := ⟨(), mem_detagMsgs_of_mem hmemS⟩
  have hnc : ¬ ProcEnabled (π (4 * m_r + 3)) p (chandraTouegAlg timeoutInit).locComp :=
    (ct_round_at_most_one_step hrun m_r p).2 hrcv
  have heq4 : 4 * (m_r + 1) = 4 * m_r + 4 := by omega
  rw [heq4, (comp_not_enabled hkr.2.2.2 hnc).1, hlvar q, ctNextVal_rcvAlive_of_nonempty hne]
  split_ifs <;> simp

/-- Step 3: while both `p` and `q` remain correct up to step `t`, the waiting clock at `(p, q)`
stays strictly below `ctSafetyGuard Δ Φ`. -/
theorem ct_waitingTime_lt_guard {timeoutInit Δ Φ N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π)
    (p q : Fin N) (t : ℕ) (hcp : IsCorrectProc (π t) p) (hcq : IsCorrectProc (π t) q) :
    (((π t).lstate p).lvar q).waitingTime < ctSafetyGuard Δ Φ := by
  let K := t / 4
  have h4K : 4 * K ≤ t := by omega
  have hwt_t : (((π t).lstate p).lvar q).waitingTime ≤
      (((π (4 * K)).lstate p).lvar q).waitingTime + 1 := by
    have hsub := ct_subround_waitingTime_le hrun K p q
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have ht : 4 * K = t := by omega
      rw [← ht]; omega
    · have ht : 4 * K + 1 = t := by omega
      rw [← ht]; exact hsub.1
    · have ht : 4 * K + 2 = t := by omega
      rw [← ht]; exact hsub.2.1
    · have ht : 4 * K + 3 = t := by omega
      rw [← ht]; exact hsub.2.2.1
  suffices hK : (((π (4 * K)).lstate p).lvar q).waitingTime < 6 * (Φ + 1) + Δ by
    rw [ctSafetyGuard_def]; omega
  by_contra hbig
  have hge : 6 * (Φ + 1) + Δ ≤ (((π (4 * K)).lstate p).lvar q).waitingTime := by omega
  have hw0 : (((π (4 * 0)).lstate p).lvar q).waitingTime = 0 := by
    rw [Nat.mul_zero, hrun.1]; simp
  obtain ⟨k₀, hk0_le, hk0_zero, hk0_max⟩ :=
    exists_last_zero_le (fun k ↦ (((π (4 * k)).lstate p).lvar q).waitingTime) hw0 K
  have hdiff_le := ct_rounds_waitingTime_le hrun p q hk0_le
  rw [hk0_zero, Nat.zero_add] at hdiff_le
  have hk0_gap : k₀ + 6 * (Φ + 1) + Δ ≤ K := by omega
  have hcq_s : IsCorrectProc (π (4 * (k₀ + 3 * (Φ + 1)))) q :=
    isCorrectProc_of_le_timed hrun (by omega) hcq
  obtain ⟨m_s, hms_lo, hms_hi, hsnd⟩ :=
    (ct_window_executes_all_locs hrun hps2 k₀ q hcq_s).1
  let k₁ := max (m_s + Δ) (m_s + 1)
  have hk1_le : k₁ + 3 * (Φ + 1) ≤ K := by omega
  have hcp_r : IsCorrectProc (π (4 * (k₁ + 3 * (Φ + 1)))) p :=
    isCorrectProc_of_le_timed hrun (by omega) hcp
  obtain ⟨m_r, hmr_lo, hmr_hi, hrcv⟩ :=
    (ct_window_executes_all_locs hrun hps2 k₁ p hcp_r).2.1
  have hmr_ltK : m_r < K := by omega
  have hcp_mr : IsCorrectProc (π (4 * m_r + 1)) p :=
    isCorrectProc_of_le_timed hrun (by omega) hcp
  have hres0 := ct_forced_delivery_reset hrun hps1 p q m_s m_r (by omega) (by omega)
    hsnd hrcv hcp_mr fun m hm1 hm2 ↦ hk0_max (m + 1) (by omega) (by omega)
  exact hk0_max (m_r + 1) (by omega) (by omega) hres0

/-- Step 4a (`eq:esa2` safety guard): for all `timeoutInit Δ Φ : ℕ` and all `p q t`, once
`timeout[p, q]` reaches `ctSafetyGuard Δ Φ`, `p` never suspects `q` while both remain correct. -/
theorem ct_esa_safety_guard {timeoutInit Δ Φ N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π)
    (p q : Fin N) (t : ℕ)
    (hguard : ctSafetyGuard Δ Φ ≤ (((π t).lstate p).lvar q).timeout)
    (hcorr : IsCorrectProc (π t) p ∧ IsCorrectProc (π t) q) :
    ¬ IsSuspected (π t) p q := by
  induction t with
  | zero => rw [isSuspected_iff, hrun.1]; simp
  | succ t ih =>
    have hcp : IsCorrectProc (π t) p := isCorrectProc_of_le_timed hrun (Nat.le_succ t) hcorr.1
    have hcq : IsCorrectProc (π t) q := isCorrectProc_of_le_timed hrun (Nat.le_succ t) hcorr.2
    rcases ct_lvar_succ_cases hrun p q t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, S, _, _, h⟩ | ⟨_, h⟩
    · rw [isSuspected_iff, h]; rw [h] at hguard; exact ih hguard ⟨hcp, hcq⟩
    · rw [isSuspected_iff, h, ctNextVal_sendAlive]
      rw [h, ctNextVal_sendAlive] at hguard
      exact ih hguard ⟨hcp, hcq⟩
    · rw [isSuspected_iff, h]
      rw [h] at hguard
      classical
      by_cases hS : (detagMsgs (S q)).Nonempty
      · rw [ctNextVal_rcvAlive_of_nonempty hS]; split_ifs <;> simp
      · rw [ctNextVal_rcvAlive_of_not_nonempty hS]
        rw [ctNextVal_rcvAlive_of_not_nonempty hS] at hguard
        exact ih hguard ⟨hcp, hcq⟩
    · rw [isSuspected_iff, h, ctNextVal_checkTimeout]
      rw [h, ctNextVal_checkTimeout] at hguard
      have hguard_t : ctSafetyGuard Δ Φ ≤ (((π t).lstate p).lvar q).timeout := by
        split_ifs at hguard <;> exact hguard
      have hwt_lt := ct_waitingTime_lt_guard hrun hps1 hps2 p q t hcp hcq
      have hdec : decide ((((π t).lstate p).lvar q).timeout ≤
          (((π t).lstate p).lvar q).waitingTime) = false :=
        decide_eq_false (Nat.not_le_of_lt (lt_of_lt_of_le hwt_lt hguard_t))
      have hns : (((π t).lstate p).lvar q).suspected ≠ true := ih hguard_t ⟨hcp, hcq⟩
      rw [hdec]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ctDatum_suspected]
      exact hns

/-- Step 4b (Parametric Pairwise Strong Accuracy): if `ctSafetyGuard Δ Φ ≤ timeoutInit`, then
`pairSAFormula p q` holds on every partial-synchrony run `π`. -/
theorem ct_pair_strongAccuracy {timeoutInit Δ Φ N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π)
    (hto : ctSafetyGuard Δ Φ ≤ timeoutInit) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairSAFormula p q) := by
  rw [satisfies_pairSAFormula_iff]
  intro t hc
  have hge : ctSafetyGuard Δ Φ ≤ (((π t).lstate p).lvar q).timeout := by
    refine le_trans hto ?_
    have h0 := ct_timeout_mono hrun p q (Nat.zero_le t)
    rwa [hrun.1, globalInit_lstate, templateInit_lvar] at h0
  exact ct_esa_safety_guard hrun hps1 hps2 p q t hge hc

/-- Global `N`-process Strong Accuracy under `ctSafetyGuard Δ Φ ≤ timeoutInit`. -/
theorem ct_strongAccuracyLTL {timeoutInit Δ Φ N : ℕ}
    {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π)
    (hto : ctSafetyGuard Δ Φ ≤ timeoutInit) :
    LTL.Formula.Satisfies stateVal π (strongAccuracyLTL (Unit × ℕ) N) :=
  (satisfies_strongAccuracyLTL_iff π).mpr fun p q ↦
    ct_pair_strongAccuracy hrun hps1 hps2 hto p q

end SafetyGuardAndStrongAccuracy

end PartialSynchronyVerification

end Papers.arxiv_2112_08826
