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

public import Papers.arxiv_2112_08826.ChandraTouegModel
public import Papers.arxiv_2112_08826.EncodingReduction
public import Papers.arxiv_2112_08826.TraceEquivalence
import Mathlib.Data.Nat.Find

/-!
# Chandra–Toueg Failure Detector: Liveness, Sharpness, and Non-Vacuity

This module formalizes, proved under standard Lean axioms, the parametric liveness proofs
(Eventual Strong Accuracy and Strong Completeness via liveness-to-safety reductions),
non-vacuity and parameter-sharpness witnesses, and synchronous lockstep completeness for
`chandraTouegAlg` (`arXiv:2112.08826v1`).

## Main declarations

- **Eventual Strong Accuracy**: `ct_always_correct_inf_often_rcv`,
  `ct_pair_eventualStrongAccuracy`, `ct_eventualStrongAccuracyLTL`,
  `ct_pair_strongAccuracy_admissible`, `ct_strongAccuracyLTL_admissible`,
  `ct_pair_eventualStrongAccuracy_admissible`, `ct_eventualStrongAccuracyLTL_admissible`.
- **Strong Completeness**: `ctHLFSC`, `ctSCGuard`, `ct_sc_safety_guard`,
  `ct_pair_strongCompleteness`, `ct_strongCompletenessLTL`,
  `ct_pair_strongCompleteness_admissible`, `ct_strongCompletenessLTL_admissible`.
- **Non-vacuity, sharpness, and synchrony**: `exists_ct_partialSync_run`,
  `exists_ct_small_timeout_violates_sa`, `exists_ct_unboundedDelay_violates_esa`,
  `exists_no_timeoutInit_indep_scGuard`, `ct_sync_strongCompleteness`,
  `ct_sync_strongCompleteness_admissible`.

## Source correspondence

- `preliminaries.tex`: Challenge 3/5/6 witnesses (`exists_ct_small_timeout_violates_sa`,
  `exists_ct_unboundedDelay_violates_esa`).
- `forte21/reduction.tex`: `\label{eq:esa1}`, `\label{eq:sc2}`.
- `forte21/experiments-unknown.tex`: Table of verified parametric invariants across arbitrary
  `timeoutInit`, `Δ`, `Φ`.

## Formalization Notes

In `forte21/reduction.tex` Section 8.2, the prose states that the Strong
Completeness safety guard `g'` depends only on `Δ` and `Φ`, which holds when `timeoutInit` is
fixed in terms of `(Δ, Φ)` (`\label{tab:exp-iinv-ivy}` row 3) but fails for unconstrained
`timeoutInit` (`\label{tab:exp-iinv-ivy}` rows 4–5), as established for arbitrary `Δ Φ : ℕ` by
`exists_no_timeoutInit_indep_scGuard`. Parameterizing `ctSCGuard (timeoutInit Δ Φ : ℕ)` on
`timeoutInit` as well yields `ct_sc_safety_guard` and unconditional `ct_strongCompletenessLTL`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

section StepHelpers
variable {t₀ N : ℕ}
section
variable {κ κ' : TimedConfig CTLoc Unit CTDatum N}
private lemma sched_lvar_eq (h : SchedStepT (chandraTouegAlg t₀) κ κ') (p q : Fin N) :
    (κ'.lstate p).lvar q = (κ.lstate p).lvar q :=
  (h.2.1 p).elim (fun s ↦ (templateStep_stutter_iff .. |>.mp s) ▸ rfl)
    fun c ↦ ((templateStep_crash_iff .. |>.mp c).2.2 q).2.symm
private lemma snd_not_enabled (h : SndStepT (chandraTouegAlg t₀) κ κ') {p : Fin N}
    (hn : ¬ ProcEnabled κ p (chandraTouegAlg t₀).locSnd) :
    κ'.lstate p = κ.lstate p ∧ ∀ r, κ'.buf p r = κ.buf p r :=
  let ⟨s, _, b⟩ := h.1 p hn; ⟨(templateStep_stutter_iff .. |>.mp s).symm, fun r ↦ (b r).symm⟩
private lemma snd_enabled (h : SndStepT (chandraTouegAlg t₀) κ κ') {p : Fin N}
    (he : ProcEnabled κ p (chandraTouegAlg t₀).locSnd) :
    (κ'.lstate p).pc = .rcvAlive ∧ (∀ r, κ'.buf p r = {((), 0)} ∪ κ.buf p r) ∧
      ∀ q, (κ'.lstate p).lvar q = ctNextVal .sendAlive ∅ ((κ.lstate p).lvar q) := by
  rcases h.2 p he with ⟨⟨⟨⟩, _, ha, ht⟩, _⟩
  rcases (templateStep_csnd_iff ..).mp ht with ⟨hpc, hpc', _, _, hl⟩
  rw [(by simpa using hpc : (κ.lstate p).pc = .sendAlive)] at hpc' hl
  exact ⟨by simpa using hpc', ha, hl⟩
private lemma rcv_not_enabled (h : RcvStepT (chandraTouegAlg t₀) κ κ') {p : Fin N}
    (hn : ¬ ProcEnabled κ p (chandraTouegAlg t₀).locRcv) :
    κ'.lstate p = κ.lstate p ∧ ∀ s, κ'.buf s p = κ.buf s p :=
  let ⟨s, _, b⟩ := h.1 p hn; ⟨(templateStep_stutter_iff .. |>.mp s).symm, fun s ↦ (b s).symm⟩
private lemma rcv_enabled (h : RcvStepT (chandraTouegAlg t₀) κ κ') {p : Fin N}
    (he : ProcEnabled κ p (chandraTouegAlg t₀).locRcv) :
    (κ'.lstate p).pc = .checkTimeout ∧ ∃ S : Fin N → Set (Unit × ℕ),
      ReceivingPredT (chandraTouegAlg t₀) κ κ' p S ∧ ∀ q, (κ'.lstate p).lvar q =
        ctNextVal .rcvAlive (detagMsgs (S q)) ((κ.lstate p).lvar q) := by
  rcases h.2 p he with ⟨⟨S, hd, hu, ht⟩, _⟩
  rcases (templateStep_crcv_iff ..).mp ht with ⟨hpc, hpc', _, _, hl⟩
  rw [(by simpa using hpc : (κ.lstate p).pc = .rcvAlive)] at hpc' hl
  exact ⟨by simpa using hpc', S, ⟨hd, hu, ht⟩, hl⟩
end
private lemma comp_not_enabled {B : Type*} {κ κ' : GlobalConfig CTLoc Unit B CTDatum N}
    (h : CompStep (chandraTouegAlg t₀) κ κ') {p : Fin N}
    (hn : ¬ ProcEnabled κ p (chandraTouegAlg t₀).locComp) : κ'.lstate p = κ.lstate p :=
  (templateStep_stutter_iff ..).mp (h.2.1 p hn).1 |>.symm
private lemma comp_enabled {B : Type*} {κ κ' : GlobalConfig CTLoc Unit B CTDatum N}
    (h : CompStep (chandraTouegAlg t₀) κ κ') {p : Fin N}
    (he : ProcEnabled κ p (chandraTouegAlg t₀).locComp) :
    (κ'.lstate p).pc = .sendAlive ∧
      ∀ q, (κ'.lstate p).lvar q = ctNextVal .checkTimeout ∅ ((κ.lstate p).lvar q) := by
  rcases (templateStep_comp_iff ..).mp (h.1 p he).1 with ⟨hpc, hpc', _, _, hl⟩
  rw [(by simpa using hpc : (κ.lstate p).pc = .checkTimeout)] at hpc' hl
  exact ⟨by simpa using hpc', hl⟩
private lemma ct_lvar_succ_cases {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hrun : IsTimedSubroundRun (chandraTouegAlg t₀) π) (p q : Fin N) (t : ℕ) :
    ((t % 4 = 2 → ¬ ProcEnabled (π t) p (chandraTouegAlg t₀).locRcv) ∧
        ((π (t + 1)).lstate p).lvar q = ((π t).lstate p).lvar q) ∨
      (t % 4 = 1 ∧ ((π (t + 1)).lstate p).lvar q =
        ctNextVal .sendAlive ∅ (((π t).lstate p).lvar q)) ∨
      (t % 4 = 2 ∧ ProcEnabled (π t) p (chandraTouegAlg t₀).locRcv ∧ ∃ S, ReceivingPredT
        (chandraTouegAlg t₀) (π t) (π (t + 1)) p S ∧ ((π (t + 1)).lstate p).lvar q =
          ctNextVal .rcvAlive (detagMsgs (S q)) (((π t).lstate p).lvar q)) ∨
      (t % 4 = 3 ∧ ((π (t + 1)).lstate p).lvar q =
        ctNextVal .checkTimeout ∅ (((π t).lstate p).lvar q)) := by
  classical
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, t = 4 * k ∨ t = 4 * k + 1 ∨
      t = 4 * k + 2 ∨ t = 4 * k + 3 := ⟨t / 4, by omega⟩
  all_goals have hk := hrun.2 k
  · exact Or.inl ⟨fun _ ↦ by omega, sched_lvar_eq hk.1 p q⟩
  · exact if he : ProcEnabled (π (4 * k + 1)) p (chandraTouegAlg t₀).locSnd
    then Or.inr (Or.inl ⟨by omega, (snd_enabled hk.2.1 he).2.2 q⟩)
    else Or.inl ⟨fun _ ↦ by omega, congrArg (·.lvar q) (snd_not_enabled hk.2.1 he).1⟩
  · exact if he : ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg t₀).locRcv
    then let ⟨_, S, hp, hl⟩ := rcv_enabled hk.2.2.1 he
      Or.inr (Or.inr (Or.inl ⟨by omega, he, S, hp, hl q⟩))
    else Or.inl ⟨fun _ ↦ he, congrArg (·.lvar q) (rcv_not_enabled hk.2.2.1 he).1⟩
  · exact if he : ProcEnabled (π (4 * k + 3)) p (chandraTouegAlg t₀).locComp
    then Or.inr (Or.inr (Or.inr ⟨by omega, (comp_enabled hk.2.2.2 he).2 q⟩))
    else Or.inl ⟨fun _ ↦ by omega, congrArg (·.lvar q) (comp_not_enabled hk.2.2.2 he)⟩
private lemma lift_ps {t₀ Δ Φ N : ℕ} {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
    (hadm : IsAdmissiblePartialSync (chandraTouegAlg t₀) Δ Φ π)
    {φ : LTL.Formula (GlobalConfig CTLoc Unit (Unit × ℕ) CTDatum N → Prop)} (hnf : IsNextFree φ)
    (h : ∀ π', IsTimedSubroundRun (chandraTouegAlg t₀) π' → HoldsPS1 (chandraTouegAlg t₀) Δ π' →
      HoldsPS2 (chandraTouegAlg t₀) Φ π' → LTL.Formula.Satisfies stateVal π' φ) :
    LTL.Formula.Satisfies stateVal π φ :=
  let ⟨_, _, hse, hr, h1, h2⟩ := hadm
  (hnf.satisfies_congr_of_stutterEquiv_trace stateVal hse).mpr (h _ hr h1 h2)
end StepHelpers

/-! ### Parametric Eventual Strong Accuracy (`eq:esa1`, `eq:esa2`, Table 4 row 2) -/

section EventualStrongAccuracyProof
variable {timeoutInit Δ Φ N : ℕ} {π : ℕ → TimedConfig CTLoc Unit CTDatum N}

/-- When `q` and `p` stay always correct under `(PS1)` and `(PS2)`, `p` delivers a nonempty
message set from `q` infinitely often. -/
theorem ct_always_correct_inf_often_rcv (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π) (p q : Fin N)
    (hall : ∀ t, IsCorrectProc (π t) q ∧ IsCorrectProc (π t) p) :
    ∀ t, ∃ t' ≥ t, t' % 4 = 2 ∧ ProcEnabled (π t') p (chandraTouegAlg timeoutInit).locRcv ∧
      ∃ S : Fin N → Set (Unit × ℕ), ReceivingPredT (chandraTouegAlg timeoutInit)
        (π t') (π (t' + 1)) p S ∧ (S q).Nonempty := by
  classical
  intro t
  obtain ⟨m_s, _, _, hsnd⟩ := (ct_window_executes_all_locs hrun hps2 (t / 4 + 1) q (hall _).1).1
  obtain ⟨m_r, _, _, hrcv⟩ :=
    (ct_window_executes_all_locs hrun hps2 (max (m_s + Δ) (m_s + 1)) p (hall _).2).2.1
  by_cases he : ∃ m, m_s ≤ m ∧ m < m_r ∧ ProcEnabled (π (4 * m + 2)) p
      (chandraTouegAlg timeoutInit).locRcv ∧ ∃ S, ReceivingPredT (chandraTouegAlg timeoutInit)
        (π (4 * m + 2)) (π (4 * m + 3)) p S ∧ (S q).Nonempty
  · obtain ⟨m, _, _, hen, S, hp, hS⟩ := he
    exact ⟨4 * m + 2, by omega, by omega, hen, S, hp, hS⟩
  · have hpers : ∀ d ≤ m_r - m_s, ((), d) ∈ (π (4 * (m_s + d) + 2)).buf q p := fun d hd ↦ by
      induction d with | zero => simp [(snd_enabled (hrun.2 m_s).2.1 hsnd).2.1 p] | succ d ih =>
        have hm := hrun.2 (m_s + d); have hm1 := hrun.2 (m_s + d + 1); have hp := ih (by omega)
        have hr' : ((), d) ∈ (π (4 * (m_s + d) + 3)).buf q p :=
          if hre : ProcEnabled (π (4 * (m_s + d) + 2)) p (chandraTouegAlg timeoutInit).locRcv
          then let ⟨_, S, hp', _⟩ := rcv_enabled hm.2.2.1 hre
            have hSq : S q = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hs ↦
              he ⟨m_s + d, by omega, by omega, hre, S, hp', hs⟩
            by have hu := hp'.2.1 q; rw [hSq, Set.union_empty] at hu; exact hu ▸ hp
          else (rcv_not_enabled hm.2.2.1 hre).2 q ▸ hp
        have hsch : ((), d + 1) ∈ (π (4 * (m_s + d + 1) + 1)).buf q p := by
          rw [hm1.1.2.2.2.1 q p (hall _).2, show 4 * (m_s + d + 1) = 4 * (m_s + d) + 4 by omega,
            ← hm.2.2.2.2.2 q p]; exact mem_incBufAges_of_mem hr'
        rw [show 4 * (m_s + (d + 1)) + 2 = 4 * (m_s + d + 1) + 2 by omega]
        exact if hs : ProcEnabled (π (4 * (m_s + d + 1) + 1)) q
            (chandraTouegAlg timeoutInit).locSnd
          then (snd_enabled hm1.2.1 hs).2.1 p ▸ Set.mem_union_right _ hsch
          else (snd_not_enabled hm1.2.1 hs).2 p ▸ hsch
    obtain ⟨_, S, hp, _⟩ := rcv_enabled (hrun.2 m_r).2.2.1 hrcv
    refine ⟨4 * m_r + 2, by omega, by omega, hrcv, S, hp, ⟨((), m_r - m_s), ?_⟩⟩
    refine ((hp.2.1 q).symm ▸ (show m_s + (m_r - m_s) = m_r by omega) ▸
      hpers (m_r - m_s) le_rfl).elim (fun hm ↦ False.elim ?_) id
    have hlt := hps1 p (m_r + 1) (Nat.succ_pos m_r)
      ((by omega : 4 * (m_r + 1) - 2 = 4 * m_r + 2) ▸ hrcv) q () (m_r - m_s)
      ((by omega : 4 * (m_r + 1) - 1 = 4 * m_r + 3) ▸ hm); omega
private lemma ct_esa_reduction_apply (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π) (p q : Fin N) :
    (∀ t, IsCorrectProc (π t) q → IsCorrectProc (π t) p →
        (((π t).lstate p).lvar q).timeout ≤ max timeoutInit (ctSafetyGuard Δ Φ)) ∧
      LTL.Formula.Satisfies stateVal π (pairESAFormula p q) := by
  let rcv₂₁ := fun t ↦ t % 4 = 2 ∧ ProcEnabled (π t) p (chandraTouegAlg timeoutInit).locRcv ∧
    ∃ S, ReceivingPredT (chandraTouegAlg timeoutInit) (π t) (π (t + 1)) p S ∧ (S q).Nonempty
  have hsusp : ∀ t, IsCorrectProc (π t) q → IsCorrectProc (π t) p →
      IsSuspected (π t) p q → ¬ rcv₂₁ t → IsSuspected (π (t + 1)) p q := fun t _ _ hs hnr ↦ by
    rw [isSuspected_iff] at hs ⊢
    rcases ct_lvar_succ_cases hrun p q t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h2, hen, S, hp, h⟩ | ⟨_, h⟩
    · exact h ▸ hs
    · simp [h, hs]
    · have hSq : S q = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hnr ⟨h2, hen, S, hp, hne⟩
      rw [h, hSq, detagMsgs_empty, ctNextVal_rcvAlive_empty]; exact hs
    · rw [h, ctNextVal_checkTimeout]; split_ifs <;> simp [hs]
  have hinc : ∀ t, rcv₂₁ t ∧ IsCorrectProc (π t) q ∧ IsCorrectProc (π t) p ∧
      IsSuspected (π t) p q →
      (((π (t + 1)).lstate p).lvar q).timeout = (((π t).lstate p).lvar q).timeout + 1 := by
    rintro t ⟨⟨_, _, S, ⟨_, _, ht⟩, ⟨⟨⟨⟩, _⟩, ha⟩⟩, _, _, hs⟩; rw [templateStep_crcv_iff] at ht
    have hl := ht.2.2.2.2 q; simp only [chandraTouegAlg_locRcv, chandraTouegAlg_nextVal] at ht hl
    rw [isSuspected_iff] at hs
    rw [hl, ht.1, ctNextVal_rcvAlive_of_nonempty ⟨(), mem_detagMsgs_of_mem ha⟩]; simp [hs]
  have hstable : ∀ t, IsCorrectProc (π t) q → IsCorrectProc (π t) p → ¬ IsSuspected (π t) p q →
      (((π (t + 1)).lstate p).lvar q).timeout = (((π t).lstate p).lvar q).timeout :=
    fun t _ _ hns ↦ by
    rw [isSuspected_iff] at hns
    rcases ct_lvar_succ_cases hrun p q t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, S, _, h⟩ | ⟨_, h⟩
    · exact congrArg CTDatum.timeout h
    · simp [h]
    · by_cases hS : (detagMsgs (S q)).Nonempty
      · simp [h, ctNextVal_rcvAlive_of_nonempty hS, hns]
      · simp [h, ctNextVal_rcvAlive_of_not_nonempty hS]
    · rw [h, ctNextVal_checkTimeout]; split_ifs <;> rfl
  have hres := esa_safety_implies_liveness (id : ℕ → ℕ) (fun t ↦ IsCorrectProc (π t) q)
    (fun t ↦ IsCorrectProc (π t) p) (fun t ↦ IsSuspected (π t) p q) rcv₂₁
    (fun t ↦ (((π t).lstate p).lvar q).timeout) (fun _ ↦ not_isCorrectProc_succ_timed hrun)
    (fun _ ↦ not_isCorrectProc_succ_timed hrun) (ct_always_correct_inf_often_rcv hrun hps1 hps2 p q)
    hsusp (fun t _ _ ↦ ct_timeout_mono_step hrun p q t) hinc (ctSafetyGuard Δ Φ) hstable
    ((satisfies_esaSafetyFormula_iff ..).mpr fun t hg h ↦
      ct_esa_safety_guard hrun hps1 hps2 p q t hg ⟨h.2, h.1⟩)
  refine ⟨fun t h1 h2 ↦ ?_, (satisfies_pairESAFormula_iff ..).mpr
    (((satisfies_esaFormula_iff id ..).mp hres.2).imp fun _ ht₀ t ht h ↦ ht₀ t ht ⟨h.2, h.1⟩)⟩
  simpa [hrun.1, globalInit_lstate, templateInit_lvar] using hres.1 t h1 h2

/-- Unconditional parametric pairwise Eventual Strong Accuracy (`eq:esa1`, `eq:esa2`). -/
theorem ct_pair_eventualStrongAccuracy (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairESAFormula p q) :=
  (ct_esa_reduction_apply hrun hps1 hps2 p q).2

/-- Global `N`-process Eventual Strong Accuracy (`Table 4` row 2) for all `timeoutInit Δ Φ N`. -/
theorem ct_eventualStrongAccuracyLTL (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π) :
    LTL.Formula.Satisfies stateVal π (eventualStrongAccuracyLTL (Unit × ℕ) N) :=
  (satisfies_eventualStrongAccuracyLTL_iff π).mpr fun p q ↦
    ct_pair_eventualStrongAccuracy hrun hps1 hps2 p q

/-- Pairwise Strong Accuracy lifted to stuttered `IsAdmissiblePartialSync` executions. -/
theorem ct_pair_strongAccuracy_admissible
    (hadm : IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π)
    (hto : ctSafetyGuard Δ Φ ≤ timeoutInit) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairSAFormula p q) :=
  lift_ps hadm (isNextFree_pairSAFormula p q)
    fun _ hr h1 h2 ↦ ct_pair_strongAccuracy hr h1 h2 hto p q

/-- Global `N`-process Strong Accuracy lifted to stuttered `IsAdmissiblePartialSync` runs. -/
theorem ct_strongAccuracyLTL_admissible
    (hadm : IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π)
    (hto : ctSafetyGuard Δ Φ ≤ timeoutInit) :
    LTL.Formula.Satisfies stateVal π (strongAccuracyLTL (Unit × ℕ) N) :=
  lift_ps hadm (isNextFree_strongAccuracyLTL _ N) fun _ hr h1 h2 ↦ ct_strongAccuracyLTL hr h1 h2 hto

/-- Pairwise Eventual Strong Accuracy lifted to stuttered `IsAdmissiblePartialSync` runs. -/
theorem ct_pair_eventualStrongAccuracy_admissible
    (hadm : IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairESAFormula p q) :=
  lift_ps hadm (isNextFree_pairESAFormula p q) fun _ hr h1 h2 ↦
    ct_pair_eventualStrongAccuracy hr h1 h2 p q

/-- Global Eventual Strong Accuracy lifted to stuttered `IsAdmissiblePartialSync` runs. -/
theorem ct_eventualStrongAccuracyLTL_admissible
    (hadm : IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π) :
    LTL.Formula.Satisfies stateVal π (eventualStrongAccuracyLTL (Unit × ℕ) N) :=
  lift_ps hadm (isNextFree_eventualStrongAccuracyLTL _ N) fun _ hr h1 h2 ↦
    ct_eventualStrongAccuracyLTL hr h1 h2
end EventualStrongAccuracyProof

/-! ### Parametric Strong Completeness (`eq:psi2`, `eq:sc1`, `eq:sc2`, Table 4 rows 3–5) -/

section StrongCompletenessProof

/-- Ghost crash-duration variable (`hLFSC`, `eq:psi2`): resets to `0` while `q` is correct and at
the step `q` crashes, increments by `1` on `psi2`, and stutters otherwise. -/
noncomputable def ctHLFSC {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) : ℕ → ℕ
  | 0 => 0
  | t + 1 => by
    classical
    exact if IsCorrectProc (π (t + 1)) q then 0 else if IsCorrectProc (π t) q then 0
      else if psi2 (fun κ ↦ IsCorrectProc κ q) (fun κ ↦ IsCorrectProc κ p)
          (fun κ ↦ IsSuspected κ p q) (π t) then ctHLFSC π p q t + 1 else ctHLFSC π p q t

/-- Definitional base case `ctHLFSC π p q 0 = 0`. -/
@[simp] lemma ctHLFSC_zero {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p q : Fin N) : ctHLFSC π p q 0 = 0 := rfl

section
variable {B : Type*} {N : ℕ} (π : ℕ → GlobalConfig CTLoc Unit B CTDatum N) (p q : Fin N)
private lemma ctHLFSC_of_crash {t : ℕ} (hc : IsCorrectProc (π t) q)
    (hnc : ¬ IsCorrectProc (π (t + 1)) q) : ctHLFSC π p q (t + 1) = 0 := by
  classical
  dsimp only [ctHLFSC]; simp [hc, hnc]
private lemma ctHLFSC_of_psi2 {t : ℕ} (hnc2 : ¬ IsCorrectProc (π (t + 1)) q)
    (hpsi : psi2 (fun κ ↦ IsCorrectProc κ q) (fun κ ↦ IsCorrectProc κ p)
      (fun κ ↦ IsSuspected κ p q) (π t)) : ctHLFSC π p q (t + 1) = ctHLFSC π p q t + 1 := by
  classical
  dsimp only [ctHLFSC]; simp [hnc2, hpsi, hpsi.1]
private lemma ctHLFSC_le_sub_of_zero {a t : ℕ} (ha : ctHLFSC π p q a = 0) (hle : a ≤ t) :
    ctHLFSC π p q t ≤ t - a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  suffices h : ctHLFSC π p q (a + d) ≤ d by omega
  induction d with | zero => simp [ha] | succ d _ =>
    classical
    rw [← Nat.add_assoc]; dsimp only [ctHLFSC]; split_ifs <;> omega
end

/-- Parametric Strong Completeness safety guard (`eq:sc2`) depending on `(timeoutInit, Δ, Φ)`. -/
def ctSCGuard (timeoutInit Δ Φ : ℕ) : ℕ :=
  4 * ((max timeoutInit (ctSafetyGuard Δ Φ) + 4 * Δ + 12 * (Φ + 1) + 4) * (Φ + 1) +
    Δ + 6 * (Φ + 1) + 2)

/-- Definitional unfolding of `ctSCGuard`. -/
lemma ctSCGuard_def (timeoutInit Δ Φ : ℕ) : ctSCGuard timeoutInit Δ Φ =
    4 * ((max timeoutInit (ctSafetyGuard Δ Φ) + 4 * Δ + 12 * (Φ + 1) + 4) * (Φ + 1) +
      Δ + 6 * (Φ + 1) + 2) := rfl

private lemma not_procEnabled_of_not_correct {B : Type*} {N : ℕ}
    {κ : GlobalConfig CTLoc Unit B CTDatum N} {q : Fin N} {L : Set CTLoc}
    (hnc : ¬ IsCorrectProc κ q) (hc : .crashed ∉ L) : ¬ ProcEnabled κ q L := fun hen ↦
  hc ((by rw [isCorrectProc_iff, not_not] at hnc; exact hnc : (κ.lstate q).pc = .crashed) ▸ hen.2)
section
variable {t₀ N : ℕ} {π : ℕ → TimedConfig CTLoc Unit CTDatum N}
private lemma ct_crash_round_of_not_correct (hrun : IsTimedSubroundRun (chandraTouegAlg t₀) π)
    {q : Fin N} {t : ℕ} (hnc : ¬ IsCorrectProc (π t) q) :
    ∃ k_c, IsCorrectProc (π (4 * k_c)) q ∧ ¬ IsCorrectProc (π (4 * k_c + 1)) q ∧ 4 * k_c < t := by
  classical
  have hex : ∃ k, ¬ IsCorrectProc (π (4 * k + 1)) q :=
    ⟨t / 4 + 1, not_isCorrectProc_of_le_timed hrun (by omega) hnc⟩
  have hc_kc : IsCorrectProc (π (4 * Nat.find hex)) q := by
    cases hk : Nat.find hex with | zero => simp [isCorrectProc_iff, hrun.1] | succ m =>
      have hm := by_contra fun h ↦ Nat.find_min hex (by omega : m < Nat.find hex) h
      have hrm := hrun.2 m; rw [show 4 * (m + 1) = 4 * m + 4 by omega, isCorrectProc_iff]
      have h2 : ((π (4 * m + 2)).lstate q).pc ≠ .crashed :=
        if he : ProcEnabled (π (4 * m + 1)) q (chandraTouegAlg t₀).locSnd
        then by simp [(snd_enabled hrm.2.1 he).1] else by rwa [(snd_not_enabled hrm.2.1 he).1]
      have h3 : ((π (4 * m + 3)).lstate q).pc ≠ .crashed :=
        if he : ProcEnabled (π (4 * m + 2)) q (chandraTouegAlg t₀).locRcv
        then by simp [(rcv_enabled hrm.2.2.1 he).1] else by rwa [(rcv_not_enabled hrm.2.2.1 he).1]
      exact if he : ProcEnabled (π (4 * m + 3)) q (chandraTouegAlg t₀).locComp
        then by simp [(comp_enabled hrm.2.2.2 he).1] else by rwa [comp_not_enabled hrm.2.2.2 he]
  exact ⟨Nat.find hex, hc_kc, Nat.find_spec hex,
    by_contra fun hle ↦ hnc (isCorrectProc_of_le_timed hrun (Nat.not_lt.mp hle) hc_kc)⟩
private lemma ct_crashed_buf_age_ge (hrun : IsTimedSubroundRun (chandraTouegAlg t₀) π)
    (p q : Fin N) (k_c : ℕ) (hcrash : ¬ IsCorrectProc (π (4 * k_c + 1)) q) :
    ∀ d, IsCorrectProc (π (4 * (k_c + d) + 1)) p →
      ∀ msg age, (msg, age) ∈ (π (4 * (k_c + d) + 2)).buf q p → d + 1 ≤ age := by
  classical
  have step_age (d : ℕ) (hcp : IsCorrectProc (π (4 * (k_c + d) + 1)) p) {msg age}
      (hm : (msg, age) ∈ (π (4 * (k_c + d) + 2)).buf q p) :
      ∃ age₀, (msg, age₀) ∈ (π (4 * (k_c + d))).buf q p ∧ age = age₀ + 1 := by
    have hkd := hrun.2 (k_c + d); have hns := not_procEnabled_of_not_correct
      (not_isCorrectProc_of_le_timed hrun (by omega : 4 * k_c + 1 ≤ 4 * (k_c + d) + 1) hcrash)
      (by simp : .crashed ∉ (chandraTouegAlg t₀).locSnd)
    have hcp' := (chandraTouegAlg_locCrash t₀).symm ▸ (isCorrectProc_iff ..).mp hcp
    rwa [(snd_not_enabled hkd.2.1 hns).2 p, hkd.1.2.2.2.1 q p hcp', mem_incBufAges_iff] at hm
  intro d; induction d with
  | zero => intro hcp _ _ hm; obtain ⟨_, _, rfl⟩ := step_age 0 hcp hm; omega
  | succ d ih =>
    intro hcp msg age hm; obtain ⟨age₀, hm₀, rfl⟩ := step_age (d + 1) hcp hm
    have hkm := hrun.2 (k_c + d)
    rw [show 4 * (k_c + (d + 1)) = 4 * (k_c + d) + 4 by omega, ← hkm.2.2.2.2.2 q p] at hm₀
    have hm₂ : (msg, age₀) ∈ (π (4 * (k_c + d) + 2)).buf q p :=
      if hr : ProcEnabled (π (4 * (k_c + d) + 2)) p (chandraTouegAlg t₀).locRcv
      then let ⟨_, S, hp, _⟩ := rcv_enabled hkm.2.2.1 hr; hp.2.1 q ▸ Or.inl hm₀
      else (rcv_not_enabled hkm.2.2.1 hr).2 q ▸ hm₀
    have hge := ih (isCorrectProc_of_le_timed hrun (by omega) hcp) msg age₀ hm₂; omega
private lemma ct_crashed_buf_empty_after (hrun : IsTimedSubroundRun (chandraTouegAlg t₀) π)
    (p q : Fin N) {s₀ : ℕ} (hcrash : ¬ IsCorrectProc (π s₀) q) (hemp : (π s₀).buf q p = ∅) :
    ∀ s ≥ s₀, (π s).buf q p = ∅ := by
  classical
  intro s hs; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs; clear hs
  induction d with | zero => simpa using hemp | succ d ih =>
    have hcs := not_isCorrectProc_of_le_timed hrun (Nat.le_add_right s₀ d) hcrash
    rw [← Nat.add_assoc]; obtain ⟨k, h | h | h | h⟩ : ∃ k, s₀ + d = 4 * k ∨
        s₀ + d = 4 * k + 1 ∨ s₀ + d = 4 * k + 2 ∨ s₀ + d = 4 * k + 3 := ⟨(s₀ + d) / 4, by omega⟩
    all_goals have hk := hrun.2 k; rw [h] at ih hcs ⊢
    · exact if hp : IsCorrectProc (π (4 * k + 1)) p then by
        rw [hk.1.2.2.2.1 q p ((chandraTouegAlg_locCrash t₀).symm ▸ (isCorrectProc_iff ..).mp hp),
          ih, incBufAges_empty]
      else hk.1.2.2.2.2 p (by rw [isCorrectProc_iff, not_not] at hp; simpa using hp) q
    · rw [(snd_not_enabled hk.2.1 (not_procEnabled_of_not_correct hcs (by simp))).2 p, ih]
    · exact if hr : ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg t₀).locRcv then
        let ⟨_, S, hp, _⟩ := rcv_enabled hk.2.2.1 hr
        Set.eq_empty_of_subset_empty ((ih ▸ hp.2.1 q) ▸ Set.subset_union_left)
      else (rcv_not_enabled hk.2.2.1 hr).2 q ▸ ih
    · rw [show 4 * k + 3 + 1 = 4 * k + 4 from rfl, ← hk.2.2.2.2.2 q p, ih]
private lemma ct_empty_buf_interval_props (hrun : IsTimedSubroundRun (chandraTouegAlg t₀) π)
    (p q : Fin N) {s₀ : ℕ} (hemp : ∀ s ≥ s₀, (π s).buf q p = ∅) {s₁ s₂ : ℕ}
    (hs1 : s₀ ≤ s₁) (hs12 : s₁ ≤ s₂) :
    (((π s₂).lstate p).lvar q).timeout = (((π s₁).lstate p).lvar q).timeout ∧
      (IsSuspected (π s₁) p q → IsSuspected (π s₂) p q) ∧
      (((π s₁).lstate p).lvar q).waitingTime ≤ (((π s₂).lstate p).lvar q).waitingTime := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs12; clear hs12
  induction d with | zero => exact ⟨rfl, id, le_rfl⟩ | succ d ih =>
    rw [← Nat.add_assoc]; rcases ih with ⟨ih1, ih2, ih3⟩
    rcases ct_lvar_succ_cases hrun p q (s₁ + d) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, S, hp, h⟩ | ⟨_, h⟩
    · exact ⟨h ▸ ih1, fun hs ↦ by simpa [isSuspected_iff, h] using ih2 hs, h ▸ ih3⟩
    · rw [h, ctNextVal_sendAlive]
      exact ⟨ih1, fun hs ↦ by simpa [isSuspected_iff, h] using ih2 hs, by dsimp; omega⟩
    · have hSq : S q = ∅ := Set.eq_empty_of_subset_empty
        (((hemp (s₁ + d) (by omega)) ▸ hp.2.1 q) ▸ Set.subset_union_right)
      rw [hSq, detagMsgs_empty, ctNextVal_rcvAlive_empty] at h
      exact ⟨h ▸ ih1, fun hs ↦ by simpa [isSuspected_iff, h] using ih2 hs, by rw [h]; dsimp; omega⟩
    · refine ⟨by rw [h, ctNextVal_checkTimeout]; split_ifs <;> exact ih1, fun hs ↦ ?_,
        by rw [h, ctNextVal_checkTimeout]; split_ifs <;> dsimp <;> omega⟩
      have hs' := (isSuspected_iff ..).mp (ih2 hs); rw [isSuspected_iff, h, ctNextVal_checkTimeout]
      split_ifs <;> simp [hs']
private lemma ct_empty_buf_active_round_wt (hrun : IsTimedSubroundRun (chandraTouegAlg t₀) π)
    (p q : Fin N) (m : ℕ) (hemp : (π (4 * m + 2)).buf q p = ∅)
    (ha : CTActiveInRound (timeoutInit := t₀) π p m) :
    (((π (4 * m)).lstate p).lvar q).waitingTime + 1 ≤
      (((π (4 * (m + 1))).lstate p).lvar q).waitingTime := by
  have hk := hrun.2 m; have hm1 := ct_round_at_most_one_step hrun m p
  have h1 := sched_lvar_eq hk.1 p q; rw [show 4 * (m + 1) = 4 * m + 4 by omega]
  rcases ha with hs | hr | hc
  · rw [comp_not_enabled hk.2.2.2 (hm1.1 hs).2, (rcv_not_enabled hk.2.2.1 (hm1.1 hs).1).1,
      (snd_enabled hk.2.1 hs).2.2 q, h1]; simp
  · obtain ⟨_, S, hp, hl⟩ := rcv_enabled hk.2.2.1 hr
    have hSq : S q = ∅ := Set.eq_empty_of_subset_empty ((hemp ▸ hp.2.1 q) ▸ Set.subset_union_right)
    rw [comp_not_enabled hk.2.2.2 (hm1.2 hr), hl q, hSq, detagMsgs_empty,
      ctNextVal_rcvAlive_empty, (snd_not_enabled hk.2.1 fun hs ↦ (hm1.1 hs).1 hr).1, h1]
  · rw [(comp_enabled hk.2.2.2 hc).2 q, (rcv_not_enabled hk.2.2.1 fun hr ↦ hm1.2 hr hc).1,
      (snd_not_enabled hk.2.1 fun hs ↦ (hm1.1 hs).2 hc).1, h1, ctNextVal_checkTimeout]
    split_ifs <;> simp
private lemma ct_timeout_add_le (hrun : IsTimedSubroundRun (chandraTouegAlg t₀) π)
    (p q : Fin N) (s d : ℕ) :
    (((π (s + d)).lstate p).lvar q).timeout ≤ (((π s).lstate p).lvar q).timeout + d := by
  induction d with | zero => simp | succ d ih =>
    rw [← Nat.add_assoc]
    rcases ct_lvar_succ_cases hrun p q (s + d) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, S, _, h⟩ | ⟨_, h⟩
    · rw [h]; omega
    · simp [h]; omega
    · rw [h]; by_cases hS : (detagMsgs (S q)).Nonempty
      · rw [ctNextVal_rcvAlive_of_nonempty hS]; split_ifs <;> dsimp <;> omega
      · rw [ctNextVal_rcvAlive_of_not_nonempty hS]; dsimp; omega
    · rw [h, ctNextVal_checkTimeout]; split_ifs <;> dsimp <;> omega
end

variable {timeoutInit Δ Φ N : ℕ} {π : ℕ → TimedConfig CTLoc Unit CTDatum N}

/-- Strong Completeness safety guard (`eq:sc2`): once `ctHLFSC π p q t` reaches `ctSCGuard`, any
correct `p` must suspect crashed `q`. -/
theorem ct_sc_safety_guard (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π) (p q : Fin N) (t : ℕ)
    (hguard : ctHLFSC π p q t = ctSCGuard timeoutInit Δ Φ)
    (hcorr : ¬ IsCorrectProc (π t) q ∧ IsCorrectProc (π t) p) : IsSuspected (π t) p q := by
  by_contra hns; obtain ⟨k_c, hc_kc, hnc_kc, hkct⟩ := ct_crash_round_of_not_correct hrun hcorr.1
  have hsub := ctHLFSC_le_sub_of_zero π p q (ctHLFSC_of_crash π p q hc_kc hnc_kc) hkct
  rw [hguard, ctSCGuard_def] at hsub; let K_drain := k_c + Δ + 3 * (Φ + 1)
  have hcp_drain := isCorrectProc_of_le_timed hrun (by omega : 4 * K_drain ≤ t) hcorr.2
  obtain ⟨m_r, _, _, hrcv⟩ := (ct_window_executes_all_locs hrun hps2 (k_c + Δ) p
    ((by omega : k_c + Δ + 3 * (Φ + 1) = K_drain) ▸ hcp_drain)).2.1
  have hdrained : (π (4 * m_r + 3)).buf q p = ∅ := by
    obtain ⟨_, S, hp, _⟩ := rcv_enabled (hrun.2 m_r).2.2.1 hrcv
    refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨msg, age⟩ hm ↦ ?_
    have hlt := hps1 p (m_r + 1) (Nat.succ_pos m_r)
      ((by omega : 4 * (m_r + 1) - 2 = 4 * m_r + 2) ▸ hrcv) q msg age
      ((by omega : 4 * (m_r + 1) - 1 = 4 * m_r + 3) ▸ hm)
    have hge := ct_crashed_buf_age_ge hrun p q k_c hnc_kc (m_r - k_c)
      (isCorrectProc_of_le_timed hrun (by omega : 4 * (k_c + (m_r - k_c)) + 1 ≤ 4 * K_drain)
        hcp_drain) msg age
      (by rw [show k_c + (m_r - k_c) = m_r by omega, ← hp.2.1 q]; exact .inl hm)
    omega
  have hemp_after := ct_crashed_buf_empty_after hrun p q
    (not_isCorrectProc_of_le_timed hrun (by omega : 4 * k_c + 1 ≤ 4 * m_r + 3) hnc_kc) hdrained
  have hto_kc := (ct_esa_reduction_apply hrun hps1 hps2 p q).1 (4 * k_c) hc_kc
    (isCorrectProc_of_le_timed hrun hkct.le hcorr.2)
  have hto_drain : (((π (4 * K_drain)).lstate p).lvar q).timeout ≤
      max timeoutInit (ctSafetyGuard Δ Φ) + 4 * Δ + 12 * (Φ + 1) := by
    have hle := ct_timeout_add_le hrun p q (4 * k_c) (4 * (Δ + 3 * (Φ + 1)))
    rw [show 4 * k_c + 4 * (Δ + 3 * (Φ + 1)) = 4 * K_drain by omega] at hle; omega
  let T := (((π (4 * K_drain)).lstate p).lvar q).timeout
  have hinv {s₁ s₂ : ℕ} (hs1 : 4 * K_drain ≤ s₁) (hs12 : s₁ ≤ s₂) :=
    ct_empty_buf_interval_props hrun p q hemp_after (by omega) hs12
  let K_reach := K_drain + (T + 1) * (Φ + 1)
  have hmul := Nat.mul_le_mul_right (Φ + 1)
    (by omega : T + 1 ≤ max timeoutInit (ctSafetyGuard Δ Φ) + 4 * Δ + 12 * (Φ + 1) + 4)
  have hwt_reach : T + 1 ≤ (((π (4 * K_reach)).lstate p).lvar q).waitingTime := by
    suffices h : ∀ j ≤ T + 1, j ≤ (((π (4 * (K_drain + j * (Φ + 1)))).lstate p).lvar q).waitingTime
      from h (T + 1) le_rfl
    intro j hj; induction j with | zero => exact Nat.zero_le _ | succ j ih =>
      have hj1 := Nat.succ_mul j (Φ + 1); have hjb := hj1 ▸ Nat.mul_le_mul_right (Φ + 1) hj
      obtain ⟨m, _, _, ha⟩ := ct_ps2_activeInRound hrun hps2 (K_drain + j * (Φ + 1)) p
        (isCorrectProc_of_le_timed hrun (by omega) hcorr.2)
      have hst := ct_empty_buf_active_round_wt hrun p q m (hemp_after (4 * m + 2) (by omega)) ha
      have hw1 := (hinv (s₁ := 4 * (K_drain + j * (Φ + 1))) (s₂ := 4 * m) (by omega) (by omega)).2.2
      have hw2 := (hinv (s₁ := 4 * (m + 1)) (s₂ := 4 * (K_drain + (j + 1) * (Φ + 1)))
        (by omega) (by rw [hj1]; omega)).2.2
      have ih' := ih (by omega); omega
  obtain ⟨m_chk, _, _, hcomp⟩ := (ct_window_executes_all_locs hrun hps2 K_reach p
    (isCorrectProc_of_le_timed hrun (by omega : 4 * (K_reach + 3 * (Φ + 1)) ≤ t) hcorr.2)).2.2
  have hwt_chk : (((π (4 * m_chk + 3)).lstate p).lvar q).timeout ≤
      (((π (4 * m_chk + 3)).lstate p).lvar q).waitingTime := by
    have h1 := (hinv (s₁ := 4 * K_drain) (s₂ := 4 * m_chk + 3) le_rfl (by omega)).1
    have h2 := le_trans hwt_reach
      (hinv (s₁ := 4 * K_reach) (s₂ := 4 * m_chk + 3) (by omega) (by omega)).2.2; omega
  have hsusp_chk : IsSuspected (π (4 * m_chk + 4)) p q := by
    rw [isSuspected_iff, (comp_enabled (hrun.2 m_chk).2.2.2 hcomp).2 q, ctNextVal_checkTimeout,
      decide_eq_true hwt_chk]; cases (((π (4 * m_chk + 3)).lstate p).lvar q).suspected <;> simp
  exact hns ((hinv (s₁ := 4 * m_chk + 4) (s₂ := t) (by omega) (by omega)).2.1 hsusp_chk)

/-- Unconditional parametric pairwise Strong Completeness (`eq:sc1`, `eq:sc2`). -/
theorem ct_pair_strongCompleteness (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairSCFormula p q) := by
  classical
  have hinit0 : IsCorrectProc (π 0) q := by rw [isCorrectProc_iff, hrun.1]; simp
  have hres := sc_safety_implies_liveness_zero_reset (id : ℕ → ℕ)
    (fun t ↦ IsCorrectProc (π t) q) (fun t ↦ IsCorrectProc (π t) p)
    (fun t ↦ IsSuspected (π t) p q) (ctHLFSC π p q)
    (fun _ ↦ not_isCorrectProc_succ_timed hrun) (fun _ ↦ not_isCorrectProc_succ_timed hrun)
    (fun t hp ↦ ctHLFSC_of_psi2 π p q (not_isCorrectProc_succ_timed hrun hp.1) hp)
    (ctSCGuard timeoutInit Δ Φ)
    (fun | 0, _ => rfl | t + 1, hc => by dsimp only [id, ctHLFSC] at hc ⊢; simp [hc])
    (fun h ↦ False.elim (h hinit0)) (fun _ hc hnc ↦ ctHLFSC_of_crash π p q hc hnc)
    (fun t hnc hnp ↦ by
      dsimp only [id, ctHLFSC] at hnc hnp ⊢; split_ifs with h1 h2
      · exact False.elim (not_isCorrectProc_succ_timed hrun hnc h1)
      · rw [psi2_def] at h2 hnp; exact False.elim (hnp h2)
      · rfl)
    ((satisfies_scSafetyFormula_iff ..).mpr
      fun t hg h ↦ ct_sc_safety_guard hrun hps1 hps2 p q t hg h)
  rw [satisfies_pairSCFormula_iff]
  exact ((satisfies_scFormula_iff id ..).mp hres.2).imp fun _ ht₀ t ht h ↦ ht₀ t ht ⟨h.2, h.1⟩

/-- Global `N`-process Strong Completeness (`Table 4` rows 3–5) for all `timeoutInit Δ Φ N`. -/
theorem ct_strongCompletenessLTL (hrun : IsTimedSubroundRun (chandraTouegAlg timeoutInit) π)
    (hps1 : HoldsPS1 (chandraTouegAlg timeoutInit) Δ π)
    (hps2 : HoldsPS2 (chandraTouegAlg timeoutInit) Φ π) :
    LTL.Formula.Satisfies stateVal π (strongCompletenessLTL (Unit × ℕ) N) :=
  (satisfies_strongCompletenessLTL_iff π).mpr fun p q ↦
    ct_pair_strongCompleteness hrun hps1 hps2 p q

/-- Pairwise Strong Completeness lifted to stuttered `IsAdmissiblePartialSync` executions. -/
theorem ct_pair_strongCompleteness_admissible
    (hadm : IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π) (p q : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairSCFormula p q) :=
  lift_ps hadm (isNextFree_pairSCFormula p q) fun _ hr h1 h2 ↦
    ct_pair_strongCompleteness hr h1 h2 p q

/-- Global Strong Completeness lifted to stuttered `IsAdmissiblePartialSync` executions. -/
theorem ct_strongCompletenessLTL_admissible
    (hadm : IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π) :
    LTL.Formula.Satisfies stateVal π (strongCompletenessLTL (Unit × ℕ) N) :=
  lift_ps hadm (isNextFree_strongCompletenessLTL _ N) fun _ hr h1 h2 ↦
    ct_strongCompletenessLTL hr h1 h2
end StrongCompletenessProof

/-! ### Non-vacuity, sharpness witnesses, and synchronous lockstep completeness -/

section WitnessesAndSync
section
variable {t₀ N : ℕ}
private def ctSchedStep (c a : Fin N → Bool) (κ : TimedConfig CTLoc Unit CTDatum N) :
    TimedConfig CTLoc Unit CTDatum N :=
  ⟨fun i ↦ if (κ.lstate i).pc ≠ .crashed ∧ c i = true then
      ⟨.crashed, (κ.lstate i).rcvd, (κ.lstate i).lvar⟩ else κ.lstate i,
   fun s r ↦ if (κ.lstate r).pc = .crashed ∨ c r = true then ∅ else incBufAges (κ.buf s r),
   fun i ↦ if (κ.lstate i).pc = .crashed ∨ c i = true then false else a i⟩
private noncomputable def ctSndStep (κ : TimedConfig CTLoc Unit CTDatum N) :
    TimedConfig CTLoc Unit CTDatum N :=
  ⟨fun i ↦ if κ.active i = true ∧ (κ.lstate i).pc = .sendAlive then ⟨.rcvAlive, (κ.lstate i).rcvd,
      fun s ↦ ctNextVal .sendAlive ∅ ((κ.lstate i).lvar s)⟩ else κ.lstate i,
   fun s r ↦ if κ.active s = true ∧ (κ.lstate s).pc = .sendAlive then {((), 0)} ∪ κ.buf s r
      else κ.buf s r,
   fun i ↦ if κ.active i = true ∧ (κ.lstate i).pc = .sendAlive then false else κ.active i⟩
private noncomputable def ctRcvStep (d : Fin N → Fin N → Set (Unit × ℕ))
    (κ : TimedConfig CTLoc Unit CTDatum N) : TimedConfig CTLoc Unit CTDatum N :=
  ⟨fun i ↦ if κ.active i = true ∧ (κ.lstate i).pc = .rcvAlive then ⟨.checkTimeout,
      fun s ↦ (κ.lstate i).rcvd s ∪ detagMsgs (d s i ∩ κ.buf s i),
      fun s ↦ ctNextVal .rcvAlive (detagMsgs (d s i ∩ κ.buf s i)) ((κ.lstate i).lvar s)⟩
      else κ.lstate i,
   fun s r ↦ if κ.active r = true ∧ (κ.lstate r).pc = .rcvAlive then κ.buf s r \ d s r
      else κ.buf s r,
   fun i ↦ if κ.active i = true ∧ (κ.lstate i).pc = .rcvAlive then false else κ.active i⟩
private noncomputable def ctCompStep (κ : TimedConfig CTLoc Unit CTDatum N) :
    TimedConfig CTLoc Unit CTDatum N :=
  ⟨fun i ↦ if κ.active i = true ∧ (κ.lstate i).pc = .checkTimeout then ⟨.sendAlive,
      (κ.lstate i).rcvd, fun s ↦ ctNextVal .checkTimeout ∅ ((κ.lstate i).lvar s)⟩ else κ.lstate i,
   κ.buf, fun i ↦ if κ.active i = true ∧ (κ.lstate i).pc = .checkTimeout then false else κ.active i⟩
private noncomputable def mkCTTrace (t₀ : ℕ) (cf af : ℕ → Fin N → Bool)
    (df : ℕ → Fin N → Fin N → Set (Unit × ℕ)) : ℕ → TimedConfig CTLoc Unit CTDatum N
  | 0 => globalInit (chandraTouegAlg t₀) N
  | t + 1 => match t % 4 with
    | 0 => ctSchedStep (cf (t / 4)) (af (t / 4)) (mkCTTrace t₀ cf af df t)
    | 1 => ctSndStep (mkCTTrace t₀ cf af df t)
    | 2 => ctRcvStep (df (t / 4)) (mkCTTrace t₀ cf af df t)
    | _ => ctCompStep (mkCTTrace t₀ cf af df t)
private lemma mkCTTrace_4k (cf af : ℕ → Fin N → Bool)
    (df : ℕ → Fin N → Fin N → Set (Unit × ℕ)) (k : ℕ) :
    mkCTTrace t₀ cf af df (4 * k + 1) = ctSchedStep (cf k) (af k) (mkCTTrace t₀ cf af df (4 * k)) ∧
    mkCTTrace t₀ cf af df (4 * k + 2) = ctSndStep (mkCTTrace t₀ cf af df (4 * k + 1)) ∧
    mkCTTrace t₀ cf af df (4 * k + 3) = ctRcvStep (df k) (mkCTTrace t₀ cf af df (4 * k + 2)) ∧
    mkCTTrace t₀ cf af df (4 * k + 4) = ctCompStep (mkCTTrace t₀ cf af df (4 * k + 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [mkCTTrace] <;> simp [show (4 * k) % 4 = 0 by omega,
    show (4 * k) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 2) % 4 = 2
    by omega, show (4 * k + 2) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega]
private lemma mkCTTrace_isTimedSubroundRun (cf af : ℕ → Fin N → Bool)
    (df : ℕ → Fin N → Fin N → Set (Unit × ℕ)) :
    IsTimedSubroundRun (chandraTouegAlg t₀) (mkCTTrace t₀ cf af df) := by
  have hact0 : ∀ k i, (mkCTTrace t₀ cf af df (4 * k)).active i = false := fun k i ↦ by
    cases k with | zero => rfl | succ k =>
      have hk := mkCTTrace_4k (t₀ := t₀) cf af df k
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, hk.2.2.2, hk.2.2.1, hk.2.1, hk.1]
      set κ₁ := ctSchedStep (cf k) (af k) (mkCTTrace t₀ cf af df (4 * k))
      by_cases ha : κ₁.active i = true
      · cases hpc : (κ₁.lstate i).pc
        case crashed => dsimp only [κ₁, ctSchedStep] at ha hpc; split_ifs at ha; simp_all
        all_goals dsimp only [ctCompStep, ctRcvStep, ctSndStep]; simp [ha, hpc]
      · dsimp only [ctCompStep, ctRcvStep, ctSndStep]; simp [Bool.eq_false_iff.mpr ha]
  refine ⟨rfl, fun k ↦ ?_⟩; have hk := mkCTTrace_4k (t₀ := t₀) cf af df k
  rw [hk.2.2.2, hk.2.2.1, hk.2.1, hk.1]; set κ₀ := mkCTTrace t₀ cf af df (4 * k)
  set κ₁ := ctSchedStep (cf k) (af k) κ₀; set κ₂ := ctSndStep κ₁; set κ₃ := ctRcvStep (df k) κ₂
  refine ⟨?_, ⟨fun i hn ↦ ?_, fun i he ↦ ?_⟩, ⟨fun i hn ↦ ?_, fun i he ↦ ?_⟩,
    ⟨fun i he ↦ ?_, fun i hn ↦ ?_, fun _ _ ↦ rfl⟩⟩
  · refine ⟨hact0 k, fun i ↦ ?_, fun i hi ↦ ?_, fun s r hr ↦ ?_, fun r hr s ↦ ?_⟩
    · dsimp only [κ₁, ctSchedStep]; split_ifs with hc
      exacts [Or.inr ⟨by simp [hc.1], by simp, fun _ ↦ ⟨rfl, rfl⟩⟩, Or.inl rfl]
    all_goals dsimp only [κ₁, ctSchedStep] at *; split_ifs at * <;> simp_all
  · have hn' : ¬ (κ₁.active i = true ∧ (κ₁.lstate i).pc = .sendAlive) :=
      fun h ↦ hn ⟨h.1, by simp [h.2]⟩
    refine ⟨?_, ?_, fun _ ↦ ?_⟩ <;> (dsimp only [κ₂, ctSndStep]; simp [hn'])
  · have he' : κ₁.active i = true ∧ (κ₁.lstate i).pc = .sendAlive := by
      simpa [procEnabled_def] using he
    refine ⟨⟨(), fun r hm ↦ ?_, fun r ↦ ?_, by simp [he'.2], ?_, by simp [he'.2],
      fun _ ↦ ?_, fun _ ↦ ?_⟩, by dsimp only [κ₂, ctSndStep]; simp [he']⟩
    · dsimp only [κ₁, ctSchedStep] at hm; split_ifs at hm <;> simp_all
    all_goals dsimp only [κ₂, ctSndStep]; simp [he']
  · have hn' : ¬ (κ₂.active i = true ∧ (κ₂.lstate i).pc = .rcvAlive) :=
      fun h ↦ hn ⟨h.1, by simp [h.2]⟩
    refine ⟨?_, ?_, fun _ ↦ ?_⟩ <;> (dsimp only [κ₃, ctRcvStep]; simp [hn'])
  · have he' : κ₂.active i = true ∧ (κ₂.lstate i).pc = .rcvAlive := by
      simpa [procEnabled_def] using he
    refine ⟨⟨fun s ↦ df k s i ∩ κ₂.buf s i, fun s ↦ ?_, fun s ↦ ?_, by simp [he'.2], ?_,
      by simp [he'.2], fun _ ↦ ?_, fun _ ↦ ?_⟩, by dsimp only [κ₃, ctRcvStep]; simp [he']⟩
    · ext x; dsimp only [κ₃, ctRcvStep]
      simp only [he', and_self, ↓reduceIte, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    · ext x; dsimp only [κ₃, ctRcvStep]
      simp only [he', and_self, ↓reduceIte, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    all_goals dsimp only [κ₃, ctRcvStep]; simp [he']
  · have he' : κ₃.active i = true ∧ (κ₃.lstate i).pc = .checkTimeout := by
      simpa [procEnabled_def] using he
    refine ⟨⟨by simp [he'.2], ?_, by simp [he'.2], fun _ ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
    all_goals dsimp only [ctCompStep]; simp [he']
  · have hn' : ¬ (κ₃.active i = true ∧ (κ₃.lstate i).pc = .checkTimeout) :=
      fun h ↦ hn ⟨h.1, by simp [h.2]⟩
    dsimp only [ctCompStep]; simp [hn']
private lemma mkCTTrace_enabled_of_active {cf af : ℕ → Fin N → Bool}
    {df : ℕ → Fin N → Fin N → Set (Unit × ℕ)} {m : ℕ} {i : Fin N}
    (hnc : ((mkCTTrace t₀ cf af df (4 * m + 1)).lstate i).pc ≠ .crashed) (hact : af m i = true) :
    ∃ t, 4 * m + 1 ≤ t ∧ t ≤ 4 * m + 3 ∧ (ProcEnabled (mkCTTrace t₀ cf af df t) i
      (chandraTouegAlg t₀).locSnd ∨ ProcEnabled (mkCTTrace t₀ cf af df t) i
      (chandraTouegAlg t₀).locRcv ∨ ProcEnabled (mkCTTrace t₀ cf af df t) i
      (chandraTouegAlg t₀).locComp) := by
  have hk := mkCTTrace_4k (t₀ := t₀) cf af df m
  have ha1 : (mkCTTrace t₀ cf af df (4 * m + 1)).active i = true := by
    rw [hk.1] at hnc ⊢; dsimp only [ctSchedStep] at hnc ⊢; split_ifs at hnc <;> simp_all
  cases hpc : ((mkCTTrace t₀ cf af df (4 * m + 1)).lstate i).pc with
  | crashed => exact False.elim (hnc hpc)
  | sendAlive => exact ⟨4 * m + 1, by omega, by omega, Or.inl ⟨ha1, by simp [hpc]⟩⟩
  | rcvAlive => refine ⟨4 * m + 2, by omega, by omega, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
                all_goals rw [hk.2.1]; dsimp only [ctSndStep]; simp [hpc, ha1]
  | checkTimeout =>
    refine ⟨4 * m + 3, by omega, by omega, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    all_goals rw [hk.2.2.1, hk.2.1]; dsimp only [ctRcvStep, ctSndStep]; simp [hpc, ha1]
private lemma mkCTTrace_holdsPS1_delivAll (Δ : ℕ) (cf af : ℕ → Fin N → Bool) :
    HoldsPS1 (chandraTouegAlg t₀) Δ (mkCTTrace t₀ cf af (fun _ _ _ ↦ Set.univ)) :=
  fun r k _ hen s m age hm ↦ by
  rw [show 4 * k - 2 = 4 * (k - 1) + 2 by omega] at hen
  rw [show 4 * k - 1 = 4 * (k - 1) + 3 by omega, (mkCTTrace_4k cf af _ (k - 1)).2.2.1] at hm
  have hpc := hen.2; simp only [chandraTouegAlg_locRcv, Set.mem_singleton_iff] at hpc
  dsimp only [ctRcvStep] at hm; simp [hen.1, hpc] at hm
private lemma mkCTTrace_holdsPS2_alwaysActive (Φ : ℕ) (cf : ℕ → Fin N → Bool)
    (df : ℕ → Fin N → Fin N → Set (Unit × ℕ)) :
    HoldsPS2 (chandraTouegAlg t₀) Φ (mkCTTrace t₀ cf (fun _ _ ↦ true) df) := fun i k _ hc ↦ by
  obtain ⟨t, _, _, hen⟩ := mkCTTrace_enabled_of_active (m := k - 1) (i := i)
    (by simpa using hc (4 * (k - 1) + 1) (by omega) (by omega)) rfl
  exact ⟨t, by omega, by omega, hen⟩
private lemma mkCTTrace_noCrash (cf af : ℕ → Fin N → Bool)
    (df : ℕ → Fin N → Fin N → Set (Unit × ℕ)) (i : Fin N) (hno : ∀ k, cf k i = false) :
    ∀ t, IsCorrectProc (mkCTTrace t₀ cf af df t) i := fun t ↦
  isCorrectProc_of_le_timed (mkCTTrace_isTimedSubroundRun cf af df) (by omega : t ≤ 4 * (t / 4 + 1))
    (by rw [isCorrectProc_iff]; induction t / 4 + 1 with | zero => simp [mkCTTrace] | succ k ih =>
        have hk := mkCTTrace_4k (t₀ := t₀) cf af df k
        rw [show 4 * (k + 1) = 4 * k + 4 by omega, hk.2.2.2, hk.2.2.1, hk.2.1, hk.1]
        set κ₁ := ctSchedStep (cf k) (af k) (mkCTTrace t₀ cf af df (4 * k))
        have h1 : (κ₁.lstate i).pc = ((mkCTTrace t₀ cf af df (4 * k)).lstate i).pc := by
          dsimp only [κ₁, ctSchedStep]; simp [hno k]
        cases hpc : ((mkCTTrace t₀ cf af df (4 * k)).lstate i).pc with
        | crashed => exact False.elim (ih hpc)
        | sendAlive | rcvAlive | checkTimeout =>
          by_cases ha : κ₁.active i = true <;> dsimp only [ctCompStep, ctRcvStep, ctSndStep] <;>
            simp [h1, hpc, ha])
private lemma mkCTTrace_round_step_lvar {cf af : ℕ → Fin N → Bool}
    {df : ℕ → Fin N → Fin N → Set (Unit × ℕ)} (k : ℕ) (p q : Fin N)
    (hnc : ((mkCTTrace t₀ cf af df (4 * k)).lstate p).pc ≠ .crashed)
    (hcr : cf k p = false) (hact : af k p = true)
    (hemp : ((mkCTTrace t₀ cf af df (4 * k)).lstate p).pc = .rcvAlive →
      df k q p ∩ (mkCTTrace t₀ cf af df (4 * k + 2)).buf q p = ∅) :
    ((mkCTTrace t₀ cf af df (4 * (k + 1))).lstate p).pc =
      ctNextLoc ((mkCTTrace t₀ cf af df (4 * k)).lstate p).pc ∧
    ((mkCTTrace t₀ cf af df (4 * (k + 1))).lstate p).lvar q =
      ctNextVal ((mkCTTrace t₀ cf af df (4 * k)).lstate p).pc ∅
        (((mkCTTrace t₀ cf af df (4 * k)).lstate p).lvar q) := by
  have hk := mkCTTrace_4k (t₀ := t₀) cf af df k; rw [hk.2.1, hk.1] at hemp
  rw [show 4 * (k + 1) = 4 * k + 4 by omega, hk.2.2.2, hk.2.2.1, hk.2.1, hk.1]
  set κ₀ := mkCTTrace t₀ cf af df (4 * k)
  have ⟨hl, ha⟩ : (ctSchedStep (cf k) (af k) κ₀).lstate p = κ₀.lstate p ∧
      (ctSchedStep (cf k) (af k) κ₀).active p = true := by
    dsimp only [ctSchedStep]; simp [hcr, hnc, hact]
  cases hpc : (κ₀.lstate p).pc
  case crashed => exact False.elim (hnc hpc)
  case rcvAlive =>
    have h2 : (ctSndStep (ctSchedStep (cf k) (af k) κ₀)).lstate p = κ₀.lstate p ∧
        (ctSndStep (ctSchedStep (cf k) (af k) κ₀)).active p = true := by
      dsimp only [ctSndStep]; simp [hl, ha, hpc]
    dsimp only [ctCompStep, ctRcvStep]; simp [h2, hpc, hemp hpc]
  all_goals dsimp only [ctCompStep, ctRcvStep, ctSndStep]; simp [hl, ha, hpc]
private lemma mkCTTrace_susp_of_pre {cf af : ℕ → Fin N → Bool}
    {df : ℕ → Fin N → Fin N → Set (Unit × ℕ)} (p q : Fin N)
    (hcr : ∀ k ≤ 3 * (t₀ / 3) + 2, cf k p = false) (hact : ∀ k ≤ 3 * (t₀ / 3) + 2, af k p = true)
    (hemp : ∀ k < 3 * (t₀ / 3) + 2, ((mkCTTrace t₀ cf af df (4 * k)).lstate p).pc = .rcvAlive →
      df k q p ∩ (mkCTTrace t₀ cf af df (4 * k + 2)).buf q p = ∅) :
    IsSuspected (mkCTTrace t₀ cf af df (4 * (3 * (t₀ / 3) + 3))) p q := by
  let K := 3 * (t₀ / 3) + 2
  suffices hpre : ∀ j ≤ K, ((mkCTTrace t₀ cf af df (4 * j)).lstate p).pc = (if j % 3 = 0 then
      .sendAlive else if j % 3 = 1 then .rcvAlive else .checkTimeout) ∧
      (((mkCTTrace t₀ cf af df (4 * j)).lstate p).lvar q).timeout = t₀ ∧
      (((mkCTTrace t₀ cf af df (4 * j)).lstate p).lvar q).waitingTime = j ∧
      (((mkCTTrace t₀ cf af df (4 * j)).lstate p).lvar q).suspected = false by
    obtain ⟨hpc, hto, hwt, hs⟩ := hpre K le_rfl
    have hpc2 : ((mkCTTrace t₀ cf af df (4 * K)).lstate p).pc = .checkTimeout := by
      simp [hpc, show K % 3 = 2 by omega]
    have hst := mkCTTrace_round_step_lvar (t₀ := t₀) (df := df) K p q (by rw [hpc2]; decide)
      (hcr K le_rfl) (hact K le_rfl) fun h ↦ by simp [hpc2] at h
    rw [show 3 * (t₀ / 3) + 3 = K + 1 by omega, isSuspected_iff, hst.2, hpc2,
      ctNextVal_checkTimeout, hto, hwt, decide_eq_true (by omega), hs]; simp
  intro j hj; induction j with | zero => simp [mkCTTrace] | succ k ih =>
    obtain ⟨hpc, hto, hwt, hs⟩ := ih (by omega)
    have hst := mkCTTrace_round_step_lvar k p q (by rw [hpc]; split_ifs <;> decide)
      (hcr k (by omega)) (hact k (by omega)) (hemp k (by omega)); rw [hst.1, hst.2]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hm | hm | hm
    · simp [hpc, hm, show (k + 1) % 3 = 1 by omega, hto, hwt, hs]
    · simp [hpc, hm, show (k + 1) % 3 = 2 by omega, hto, hwt, hs]
    · have hlt : k < t₀ := by dsimp only [K] at hj; omega
      simp [hpc, hm, show (k + 1) % 3 = 0 by omega, hto, hwt, hs,
        decide_eq_false (by omega : ¬ t₀ ≤ k)]
private lemma mkCTTrace_empty_step (cf af : ℕ → Fin N → Bool)
    (df : ℕ → Fin N → Fin N → Set (Unit × ℕ)) (k : ℕ) (s r : Fin N)
    (h0 : (mkCTTrace t₀ cf af df (4 * k)).buf s r = ∅) (ha : af k s = false) :
    (mkCTTrace t₀ cf af df (4 * k + 1)).buf s r = ∅ ∧
      (mkCTTrace t₀ cf af df (4 * k + 2)).buf s r = ∅ ∧
      (mkCTTrace t₀ cf af df (4 * (k + 1))).buf s r = ∅ := by
  have hk := mkCTTrace_4k (t₀ := t₀) cf af df k
  have ⟨h1, has⟩ : (mkCTTrace t₀ cf af df (4 * k + 1)).buf s r = ∅ ∧
      (mkCTTrace t₀ cf af df (4 * k + 1)).active s = false := by
    rw [hk.1]; dsimp only [ctSchedStep]; split_ifs <;> simp [h0, ha]
  have h2 : (mkCTTrace t₀ cf af df (4 * k + 2)).buf s r = ∅ := by
    rw [hk.2.1]; dsimp only [ctSndStep]; simp [has, h1]
  refine ⟨h1, h2, ?_⟩; rw [show 4 * (k + 1) = 4 * k + 4 by omega, hk.2.2.2, hk.2.2.1]
  dsimp only [ctCompStep, ctRcvStep]; split_ifs <;> simp [h2]
end

/-- Non-vacuity witness: for any `timeoutInit Δ Φ : ℕ` and `N ≥ 2`, there exists an admissible
partial-synchrony execution where `0` sends and crashes at round `1`, while `1` remains always
correct, delivers `()` from `0`, and eventually suspects `0`. -/
theorem exists_ct_partialSync_run (timeoutInit Δ Φ N : ℕ) (hN : 2 ≤ N) :
    ∃ π : ℕ → TimedConfig CTLoc Unit CTDatum N,
      IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π ∧
      (∀ t, IsCorrectProc (π t) ⟨1, by omega⟩) ∧ IsCorrectProc (π 4) ⟨0, by omega⟩ ∧
      ¬ IsCorrectProc (π 5) ⟨0, by omega⟩ ∧
      () ∈ ((π 7).lstate ⟨1, by omega⟩).rcvd ⟨0, by omega⟩ ∧
      ∃ t, IsSuspected (π t) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  let cf : ℕ → Fin N → Bool := fun k i ↦ decide (k = 1 ∧ i.val = 0)
  let af : ℕ → Fin N → Bool := fun _ _ ↦ true
  let df : ℕ → Fin N → Fin N → Set (Unit × ℕ) := fun _ _ _ ↦ Set.univ
  let π := mkCTTrace timeoutInit cf af df
  let p₀ : Fin N := ⟨0, by omega⟩; let p₁ : Fin N := ⟨1, by omega⟩
  have hrun := mkCTTrace_isTimedSubroundRun (t₀ := timeoutInit) cf af df
  have hps1 := mkCTTrace_holdsPS1_delivAll (t₀ := timeoutInit) Δ cf af
  have hps2 := mkCTTrace_holdsPS2_alwaysActive (t₀ := timeoutInit) Φ cf df
  have hc1 : ∀ t, IsCorrectProc (π t) p₁ := mkCTTrace_noCrash cf af df p₁ fun k ↦ by simp [cf, p₁]
  have hk0 := mkCTTrace_4k (t₀ := timeoutInit) cf af df 0
  have hk1 := mkCTTrace_4k (t₀ := timeoutInit) cf af df 1
  have hcf0 : ∀ i, cf 0 i = false := fun i ↦ by simp [cf]
  have hcf10 : cf 1 p₀ = true := by simp [cf, p₀]
  have hcf11 : cf 1 p₁ = false := by simp [cf, p₁]
  have h0 : π 0 = globalInit (chandraTouegAlg timeoutInit) N := hrun.1
  have h1 : ∀ i, ((π 1).lstate i).pc = .sendAlive ∧ (π 1).active i = true ∧
      (π 1).buf p₀ p₁ = ∅ := fun i ↦ by
    dsimp only [π] at *; rw [hk0.1]; dsimp only [ctSchedStep]; simp -zeta [h0, hcf0, af]
  have h2 : (∀ i, ((π 2).lstate i).pc = .rcvAlive ∧ (π 2).active i = false) ∧
      ((), 0) ∈ (π 2).buf p₀ p₁ := by
    dsimp only [π] at *; rw [hk0.2.1]; dsimp only [ctSndStep]
    exact ⟨fun i ↦ by simp -zeta [(h1 i).1, (h1 i).2.1], by simp -zeta [(h1 p₀).1, (h1 p₀).2.1]⟩
  have h4 : π 4 = π 2 := by
    dsimp only [π] at *; rw [hk0.2.2.2, hk0.2.2.1]
    ext i <;> simp -zeta [ctCompStep, ctRcvStep, (h2.1 _).2]
  have h5 : ((π 5).lstate p₀).pc = .crashed ∧ ((), 1) ∈ (π 5).buf p₀ p₁ ∧
      (π 5).active p₁ = true ∧ ((π 5).lstate p₁).pc = .rcvAlive := by
    dsimp only [π] at *; rw [hk1.1, h4]; dsimp only [ctSchedStep]
    simp -zeta [(h2.1 _).1, hcf10, hcf11, af, mem_incBufAges_of_mem h2.2]
  have hnc0_5 : ¬ IsCorrectProc (π 5) p₀ := by rw [isCorrectProc_iff, not_not]; exact h5.1
  have h6 : ((), 1) ∈ (π 6).buf p₀ p₁ ∧ (π 6).active p₁ = true ∧
      ((π 6).lstate p₁).pc = .rcvAlive := by
    dsimp only [π] at *
    rw [show (6 : ℕ) = 4 * 1 + 2 by rfl, hk1.2.1, show 4 * 1 + 1 = 5 by rfl]
    dsimp only [ctSndStep]; rw [h5.1, h5.2.2.2]
    simp [h5.2.1, h5.2.2.1, h5.2.2.2]
  have hrcvd7 : () ∈ ((π 7).lstate p₁).rcvd p₀ := by
    dsimp only [π] at *
    rw [show (7 : ℕ) = 4 * 1 + 3 by rfl, hk1.2.2.1, show 4 * 1 + 2 = 6 by rfl]
    dsimp only [ctRcvStep, df]; rw [h6.2.1, h6.2.2]
    simp only [and_self, ↓reduceIte, Set.univ_inter, Set.mem_union]
    exact Or.inr (mem_detagMsgs_of_mem h6.1)
  obtain ⟨t₀, ht₀⟩ :=
    (satisfies_pairSCFormula_iff π p₁ p₀).mp (ct_pair_strongCompleteness hrun hps1 hps2 p₁ p₀)
  exact ⟨π, isAdmissiblePartialSync_of_subround ⟨hrun, hps1, hps2⟩, hc1,
    by rw [isCorrectProc_iff, h4, (h2.1 p₀).1]; decide, hnc0_5, hrcvd7, max t₀ 5,
    ht₀ (max t₀ 5) (le_max_left _ _)
      ⟨hc1 _, not_isCorrectProc_of_le_timed hrun (le_max_right _ _) hnc0_5⟩⟩

/-- Sharpness of initial timeout (`Table 2`, `Δ = 2`, `Φ = 4`, `timeoutInit = 3 = Δ + 1`):
there exists an admissible partial-synchrony run where Strong Accuracy fails. -/
theorem exists_ct_small_timeout_violates_sa (N : ℕ) (hN : 2 ≤ N) :
    ∃ π : ℕ → TimedConfig CTLoc Unit CTDatum N,
      IsAdmissiblePartialSync (chandraTouegAlg 3) 2 4 π ∧
      ¬ LTL.Formula.Satisfies stateVal π (strongAccuracyLTL (Unit × ℕ) N) := by
  let af : ℕ → Fin N → Bool := fun k i ↦ if i.val = 0 then decide (k % 5 = 4) else true
  let df : ℕ → Fin N → Fin N → Set (Unit × ℕ) :=
    fun k s _ ↦ if k = 4 ∧ s.val = 0 then ∅ else Set.univ
  let π := mkCTTrace 3 (fun _ _ ↦ false) af df
  let p₀ : Fin N := ⟨0, by omega⟩; let p₁ : Fin N := ⟨1, by omega⟩
  have hrun := mkCTTrace_isTimedSubroundRun (t₀ := 3) (fun _ _ ↦ false) af df
  have hc := mkCTTrace_noCrash (t₀ := 3) (fun _ _ ↦ false) af df
  have hb4k : ∀ k ≤ 4, ∀ r, (π (4 * k)).buf p₀ r = ∅ := fun k hk r ↦ by
    induction k with | zero => dsimp only [π]; rw [Nat.mul_zero, hrun.1]; simp | succ k ih =>
      exact (mkCTTrace_empty_step (fun _ _ ↦ false) af df k p₀ r (ih (by omega))
        (by simp [af, p₀, show k % 5 ≠ 4 by omega])).2.2
  have hps1 : HoldsPS1 (chandraTouegAlg 3) 2 π := fun r k _ hen s m age hm ↦ by
    rw [show 4 * k - 2 = 4 * (k - 1) + 2 by omega] at hen; dsimp only [π] at hen hm
    rw [show 4 * k - 1 = 4 * (k - 1) + 3 by omega, (mkCTTrace_4k ..).2.2.1] at hm
    have hpc := hen.2; simp only [chandraTouegAlg_locRcv, Set.mem_singleton_iff] at hpc
    dsimp only [ctRcvStep] at hm; simp only [hen.1, hpc, and_self, ↓reduceIte, Set.mem_sdiff] at hm
    by_cases h4 : k - 1 = 4 ∧ s.val = 0
    · obtain ⟨hk4, hs0⟩ := h4
      have hb4 : (π (4 * 4 + 1)).buf p₀ r = ∅ := by
        have h0 := hb4k 4 le_rfl r; dsimp only [π] at h0 ⊢
        rw [(mkCTTrace_4k ..).1]; dsimp only [ctSchedStep]; split_ifs <;> simp [h0]
      dsimp only [π] at hb4; rw [hk4, (Fin.ext hs0 : s = p₀), (mkCTTrace_4k ..).2.1] at hm
      dsimp only [ctSndStep] at hm; split_ifs at hm with ha
      · rw [hb4, Set.union_empty, Set.mem_singleton_iff, Prod.mk.injEq] at hm; omega
      · rw [hb4] at hm; exact False.elim hm.1
    · exact False.elim (hm.2 (by dsimp only [df]; split_ifs; exact Set.mem_univ _))
  have hps2 : HoldsPS2 (chandraTouegAlg 3) 4 π := fun i k _ _ ↦ by
    have hnc : ∀ m, ((π (4 * m + 1)).lstate i).pc ≠ .crashed :=
      fun m ↦ by rw [← isCorrectProc_iff]; exact hc i (fun _ ↦ rfl) _
    by_cases hi0 : i.val = 0
    · let m := (k - 1) + (4 - (k - 1) % 5)
      obtain ⟨t, _, _, hen⟩ := mkCTTrace_enabled_of_active (m := m) (hnc m)
        (by simp [af, hi0, show m % 5 = 4 by omega]); exact ⟨t, by omega, by omega, hen⟩
    · obtain ⟨t, _, _, hen⟩ := mkCTTrace_enabled_of_active (m := k - 1) (hnc (k - 1))
        (by simp [af, hi0]); exact ⟨t, by omega, by omega, hen⟩
  have hsusp6 : IsSuspected (π (4 * (3 * (3 / 3) + 3))) p₁ p₀ := by
    refine mkCTTrace_susp_of_pre p₁ p₀ (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [af, p₁]) fun k hk _ ↦ ?_
    by_cases hk4 : k = 4
    · subst hk4; simp [df, p₀]
    · have hb := (mkCTTrace_empty_step (fun _ _ ↦ false) af df k p₀ p₁ (hb4k k (by omega) p₁)
        (by simp [af, p₀, show k % 5 ≠ 4 by omega])).2.1; rw [hb, Set.inter_empty]
  refine ⟨π, isAdmissiblePartialSync_of_subround ⟨hrun, hps1, hps2⟩, fun hsat ↦ ?_⟩
  rw [satisfies_strongAccuracyLTL_iff] at hsat
  exact ((satisfies_pairSAFormula_iff π p₁ p₀).mp (hsat p₁ p₀) (4 * (3 * (3 / 3) + 3))
    ⟨hc p₁ (fun _ ↦ rfl) _, hc p₀ (fun _ ↦ rfl) _⟩) hsusp6

/-- Sharpness of `(PS1)` (`preliminaries.tex`): under unbounded message delays (`HoldsPS2`
without `(PS1)`), Eventual Strong Accuracy fails for every `timeoutInit`, `Φ`, and `N ≥ 2`. -/
theorem exists_ct_unboundedDelay_violates_esa (timeoutInit Φ N : ℕ) (hN : 2 ≤ N) :
    ∃ π : ℕ → TimedConfig CTLoc Unit CTDatum N,
      IsTimedSubroundRun (chandraTouegAlg timeoutInit) π ∧
      HoldsPS2 (chandraTouegAlg timeoutInit) Φ π ∧
      ¬ LTL.Formula.Satisfies stateVal π (eventualStrongAccuracyLTL (Unit × ℕ) N) := by
  let cf : ℕ → Fin N → Bool := fun _ _ ↦ false; let af : ℕ → Fin N → Bool := fun _ _ ↦ true
  let df : ℕ → Fin N → Fin N → Set (Unit × ℕ) := fun _ _ _ ↦ ∅
  let π := mkCTTrace timeoutInit cf af df
  let p₀ : Fin N := ⟨0, by omega⟩; let p₁ : Fin N := ⟨1, by omega⟩
  have hrun := mkCTTrace_isTimedSubroundRun (t₀ := timeoutInit) cf af df
  have hps2 := mkCTTrace_holdsPS2_alwaysActive (t₀ := timeoutInit) Φ cf df
  have hc := mkCTTrace_noCrash (t₀ := timeoutInit) cf af df; let K1 := 3 * (timeoutInit / 3) + 3
  have hsusp0 : IsSuspected (π (4 * K1)) p₁ p₀ :=
    mkCTTrace_susp_of_pre p₁ p₀ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ _ ↦ by simp [df]
  have hsusp : ∀ k ≥ K1, (((π (4 * k)).lstate p₁).lvar p₀).suspected = true := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    induction d with | zero => exact (isSuspected_iff ..).mp hsusp0 | succ d ih =>
      have hst := mkCTTrace_round_step_lvar (t₀ := timeoutInit) (cf := cf) (af := af) (df := df)
        (K1 + d) p₁ p₀ ((isCorrectProc_iff ..).mp (hc p₁ (fun _ ↦ rfl) _)) rfl rfl
        fun _ ↦ by simp [df]
      rw [← Nat.add_assoc]; dsimp only [π] at ih ⊢; rw [hst.2]
      cases ((mkCTTrace timeoutInit cf af df (4 * (K1 + d))).lstate p₁).pc with
      | crashed | sendAlive | rcvAlive => simp [ih]
      | checkTimeout => simp only [ctNextVal_checkTimeout]; split_ifs <;> simp [ih]
  refine ⟨π, hrun, hps2, fun hsat ↦ ?_⟩; rw [satisfies_eventualStrongAccuracyLTL_iff] at hsat
  obtain ⟨t₀, ht₀⟩ := (satisfies_pairESAFormula_iff π p₁ p₀).mp (hsat p₁ p₀)
  exact ht₀ (4 * max t₀ K1) (by omega) ⟨hc p₁ (fun _ ↦ rfl) _, hc p₀ (fun _ ↦ rfl) _⟩
    ((isSuspected_iff ..).mpr (hsusp _ (le_max_right _ _)))

/-- Disproof of `timeoutInit`-independent Strong Completeness safety guards (`forte21/reduction.tex`
Section 8.2): for every `g' : ℕ → ℕ → ℕ` and every `Δ Φ : ℕ`, there exist an
initial timeout `timeoutInit : ℕ` and an admissible 2-process partial-synchrony run of
`chandraTouegAlg timeoutInit` with bounds `(Δ, Φ)` violating `scSafetyFormula ... (g' Δ Φ)`. -/
theorem exists_no_timeoutInit_indep_scGuard (g' : ℕ → ℕ → ℕ) (Δ Φ : ℕ) :
    ∃ (timeoutInit : ℕ) (π : ℕ → TimedConfig CTLoc Unit CTDatum 2),
      IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π ∧
      ¬ LTL.Formula.Satisfies stateVal (id : ℕ → ℕ) (scSafetyFormula (fun t ↦ IsCorrectProc (π t) 0)
        (fun t ↦ IsCorrectProc (π t) 1) (fun t ↦ IsSuspected (π t) 1 0)
        (ctHLFSC π 1 0) (g' Δ Φ)) := by
  let timeoutInit := g' Δ Φ + 10; let cf : ℕ → Fin 2 → Bool := fun k i ↦ decide (k = 0 ∧ i = 0)
  let af : ℕ → Fin 2 → Bool := fun _ _ ↦ true
  let df : ℕ → Fin 2 → Fin 2 → Set (Unit × ℕ) := fun _ _ _ ↦ Set.univ
  let π := mkCTTrace timeoutInit cf af df
  have hrun := mkCTTrace_isTimedSubroundRun (t₀ := timeoutInit) cf af df
  have hps1 := mkCTTrace_holdsPS1_delivAll (t₀ := timeoutInit) Δ cf af
  have hps2 := mkCTTrace_holdsPS2_alwaysActive (t₀ := timeoutInit) Φ cf df
  have hc0 : IsCorrectProc (π 0) 0 := by dsimp only [π]; rw [isCorrectProc_iff, hrun.1]; simp
  have hnc0 : ¬ IsCorrectProc (π 1) 0 := by
    change ¬ IsCorrectProc (π (4 * 0 + 1)) 0; dsimp only [π]
    rw [(mkCTTrace_4k ..).1, Nat.mul_zero, isCorrectProc_iff, not_not]
    dsimp only [ctSchedStep, mkCTTrace]; simp [cf]
  have hc1 : ∀ t, IsCorrectProc (π t) 1 := mkCTTrace_noCrash cf af df 1 fun k ↦ by simp [cf]
  have hemp : ∀ t ≥ 1, (π t).buf 0 1 = ∅ := ct_crashed_buf_empty_after hrun 1 0 hnc0 (by
    change (π (4 * 0 + 1)).buf 0 1 = ∅; dsimp only [π]; rw [(mkCTTrace_4k ..).1, Nat.mul_zero]
    dsimp only [ctSchedStep, mkCTTrace]; simp [cf])
  have hns_le : ∀ t ≤ timeoutInit, (((π t).lstate 1).lvar 0).timeout = timeoutInit ∧
      ¬ IsSuspected (π t) 1 0 ∧ (((π t).lstate 1).lvar 0).waitingTime ≤ t := fun t ht ↦ by
    induction t with | zero => dsimp only [π]; rw [isSuspected_iff, hrun.1]; simp | succ t ih =>
      obtain ⟨hto, hns, hwt⟩ := ih (by omega); dsimp only [π] at hto hns hwt ⊢
      rw [isSuspected_iff] at hns ⊢
      rcases ct_lvar_succ_cases hrun 1 0 t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, S, hp, h⟩ | ⟨_, h⟩
      · exact ⟨h ▸ hto, by rwa [h], by rw [h]; omega⟩
      · simp [h, hto, hns]; omega
      · have hS0 : S 0 = ∅ := Set.eq_empty_of_subset_empty
          (((hemp t (by omega)) ▸ hp.2.1 0) ▸ Set.subset_union_right)
        simp [h, hS0, hto, hns]; omega
      · rw [h, ctNextVal_checkTimeout, decide_eq_false (by omega)]; simp [hto, hns]; omega
  have hcnt : ∀ k ≤ g' Δ Φ, ctHLFSC π 1 0 (1 + k) = k := fun k hk ↦ by
    induction k with | zero => exact ctHLFSC_of_crash π 1 0 hc0 hnc0 | succ k ih =>
      have hnc_k := not_isCorrectProc_of_le_timed hrun (by omega : 1 ≤ 1 + k) hnc0
      rw [show 1 + (k + 1) = (1 + k) + 1 by rfl, ctHLFSC_of_psi2 π 1 0
        (not_isCorrectProc_succ_timed hrun hnc_k)
        ⟨hnc_k, hc1 _, (hns_le (1 + k) (by dsimp only [timeoutInit]; omega)).2.1⟩, ih (by omega)]
  refine ⟨timeoutInit, π, isAdmissiblePartialSync_of_subround ⟨hrun, hps1, hps2⟩, fun hsat ↦ ?_⟩
  rw [satisfies_scSafetyFormula_iff] at hsat
  exact (hns_le (1 + g' Δ Φ) (by dsimp only [timeoutInit]; omega)).2.1
    (hsat (1 + g' Δ Φ) (hcnt (g' Δ Φ) le_rfl)
      ⟨not_isCorrectProc_of_le_timed hrun (by omega : 1 ≤ 1 + g' Δ Φ) hnc0, hc1 _⟩)

section
variable {t₀ N : ℕ} {π : ℕ → UntimedConfig CTLoc Unit CTDatum N}
private lemma untimed_crashed_buf_empty_after (hrun : IsUntimedSubroundRun (chandraTouegAlg t₀) π)
    (p q : Fin N) {s₀ : ℕ} (hcrash : ¬ IsCorrectProc (π s₀) q) (hemp : (π s₀).buf q p = ∅) :
    ∀ s ≥ s₀, (π s).buf q p = ∅ := by
  classical
  intro s hs; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs; clear hs
  induction d with | zero => simpa using hemp | succ d ih =>
    have hcs := not_isCorrectProc_of_le_untimed hrun (Nat.le_add_right s₀ d) hcrash
    rw [← Nat.add_assoc]; obtain ⟨k, h | h | h | h⟩ : ∃ k, s₀ + d = 4 * k ∨
        s₀ + d = 4 * k + 1 ∨ s₀ + d = 4 * k + 2 ∨ s₀ + d = 4 * k + 3 := ⟨(s₀ + d) / 4, by omega⟩
    all_goals have hk := hrun.2 k; rw [h] at ih hcs ⊢
    · exact if hp : IsCorrectProc (π (4 * k + 1)) p then
        (hk.1.2.2.2.1 q p ((chandraTouegAlg_locCrash t₀).symm ▸ (isCorrectProc_iff ..).mp hp)) ▸ ih
      else hk.1.2.2.2.2 p (by rw [isCorrectProc_iff, not_not] at hp; simpa using hp) q
    · rw [← (hk.2.1.1 q (not_procEnabled_of_not_correct hcs (by simp))).2.2 p, ih]
    · exact if hr : ProcEnabled (π (4 * k + 2)) p (chandraTouegAlg t₀).locRcv then
        let ⟨⟨S, _, hu, _⟩, _⟩ := hk.2.2.1.2 p hr
        Set.eq_empty_of_subset_empty ((ih ▸ hu q) ▸ Set.subset_union_left)
      else (hk.2.2.1.1 p hr).2.2 q ▸ ih
    · rw [show 4 * k + 3 + 1 = 4 * k + 4 from rfl, ← hk.2.2.2.2.2 q p, ih]
private lemma untimed_suspected_mono (hrun : IsUntimedSubroundRun (chandraTouegAlg t₀) π)
    (p q : Fin N) (hc : ∀ t, IsCorrectProc (π t) p) {K₀ : ℕ}
    (hno : ∀ m ≥ K₀, ProcEnabled (π (4 * m + 2)) p (chandraTouegAlg t₀).locRcv →
      ∀ S, ReceivingPred (chandraTouegAlg t₀) (π (4 * m + 2)) (π (4 * m + 3)) p S → S q = ∅) :
    ∀ s ≥ 4 * K₀, IsSuspected (π s) p q → IsSuspected (π (s + 1)) p q := by
  intro s hs hsu; obtain ⟨m, rfl | rfl | rfl | rfl⟩ : ∃ m, s = 4 * m ∨
      s = 4 * m + 1 ∨ s = 4 * m + 2 ∨ s = 4 * m + 3 := ⟨s / 4, by omega⟩
  all_goals have hk := hrun.2 m; rw [isSuspected_iff] at hsu ⊢
  · rcases hk.1.2.1 p with hst | hcr
    · exact (templateStep_stutter_iff ..).mp hst ▸ hsu
    · rw [templateStep_crash_iff] at hcr
      exact False.elim (hc (4 * m + 1) (by simpa [isCorrectProc_iff] using hcr.2.1))
  · by_cases he : ProcEnabled (π (4 * m + 1)) p (chandraTouegAlg t₀).locSnd
    · obtain ⟨⟨_, _, _, ht⟩, _⟩ := hk.2.1.2 p he
      rcases (templateStep_csnd_iff ..).mp ht with ⟨hpc, _, _, _, hl⟩
      rw [hl q, (by simpa using hpc : ((π (4 * m + 1)).lstate p).pc = .sendAlive),
        chandraTouegAlg_nextVal, ctNextVal_sendAlive]; exact hsu
    · rwa [← (templateStep_stutter_iff ..).mp (hk.2.1.1 p he).1]
  · by_cases he : ProcEnabled (π (4 * m + 2)) p (chandraTouegAlg t₀).locRcv
    · obtain ⟨⟨S, hp⟩, _⟩ := hk.2.2.1.2 p he
      rcases (templateStep_crcv_iff ..).mp hp.2.2 with ⟨hpc, _, _, _, hl⟩
      rw [hl q, (by simpa using hpc : ((π (4 * m + 2)).lstate p).pc = .rcvAlive),
        hno m (by omega) he S hp, chandraTouegAlg_nextVal, ctNextVal_rcvAlive_empty]; exact hsu
    · rwa [← (templateStep_stutter_iff ..).mp (hk.2.2.1.1 p he).1]
  · by_cases he : ProcEnabled (π (4 * m + 3)) p (chandraTouegAlg t₀).locComp
    · rw [(comp_enabled hk.2.2.2 he).2 q, ctNextVal_checkTimeout]; split_ifs <;> simp [hsu]
    · rwa [comp_not_enabled hk.2.2.2 he]
private lemma ct_sync_round_step (hrun : IsSyncSubroundRun (chandraTouegAlg t₀) π) (p q : Fin N)
    (m : ℕ) (hc : IsCorrectProc (π (4 * (m + 1))) p)
    (hno : ProcEnabled (π (4 * m + 2)) p (chandraTouegAlg t₀).locRcv →
      ∀ S, ReceivingPred (chandraTouegAlg t₀) (π (4 * m + 2)) (π (4 * m + 3)) p S → S q = ∅) :
    ((π (4 * (m + 1))).lstate p).pc = ctNextLoc ((π (4 * m)).lstate p).pc ∧
      ((π (4 * (m + 1))).lstate p).lvar q =
        ctNextVal ((π (4 * m)).lstate p).pc ∅ (((π (4 * m)).lstate p).lvar q) := by
  have hk := hrun.1.2 m; have hc0 := isCorrectProc_of_le_untimed hrun.1 (t := 4 * m) (by omega) hc
  have hc1 := isCorrectProc_of_le_untimed hrun.1 (t := 4 * m + 1) (by omega) hc
  have ha1 : (π (4 * m + 1)).active p = true :=
    hrun.2 m p ((chandraTouegAlg_locCrash t₀).symm ▸ (isCorrectProc_iff ..).mp hc1)
  have hl1 : (π (4 * m + 1)).lstate p = (π (4 * m)).lstate p :=
    (hk.1.2.1 p).elim (fun h ↦ ((templateStep_stutter_iff ..).mp h).symm) fun h ↦ by
      rw [templateStep_crash_iff] at h
      exact False.elim (hc1 (by simpa [isCorrectProc_iff] using h.2.1))
  have h_snd (hne : ((π (4 * m)).lstate p).pc ≠ .sendAlive) :
      (π (4 * m + 2)).lstate p = (π (4 * m)).lstate p ∧ (π (4 * m + 2)).active p = true := by
    have hs := hk.2.1.1 p fun e ↦ hne (by simpa [procEnabled_def, hl1] using e.2)
    exact ⟨((templateStep_stutter_iff ..).mp hs.1).symm.trans hl1, hs.2.1 ▸ ha1⟩
  rw [show 4 * (m + 1) = 4 * m + 4 by omega]
  cases hpc0 : ((π (4 * m)).lstate p).pc with
  | crashed => exact False.elim (hc0 hpc0)
  | sendAlive =>
    obtain ⟨⟨_, _, _, ht⟩, ha2⟩ := hk.2.1.2 p ⟨ha1, by simp [hl1, hpc0]⟩
    rcases (templateStep_csnd_iff ..).mp ht with ⟨_, hpc2, _, _, hl2⟩
    have h2 := hk.2.2.1.1 p fun h ↦ by simp [procEnabled_def, ha2] at h
    have hs2 := ((templateStep_stutter_iff ..).mp h2.1).symm
    have h3 := comp_not_enabled hk.2.2.2 (p := p)
      fun h ↦ by simp [procEnabled_def, h2.2.1.symm.trans ha2] at h
    exact ⟨by rw [h3, hs2, hpc2, hl1, hpc0]; rfl, by rw [h3, hs2, hl2 q, hl1, hpc0]; rfl⟩
  | rcvAlive =>
    obtain ⟨hs2, ha2⟩ := h_snd (by rw [hpc0]; decide)
    obtain ⟨⟨S, hp⟩, ha3⟩ := hk.2.2.1.2 p ⟨ha2, by simp [hs2, hpc0]⟩
    rcases (templateStep_crcv_iff ..).mp hp.2.2 with ⟨_, hpc3, _, _, hl3⟩
    have h3 := comp_not_enabled hk.2.2.2 (p := p) fun h ↦ by simp [procEnabled_def, ha3] at h
    exact ⟨by rw [h3, hpc3, hs2, hpc0]; rfl,
      by rw [h3, hl3 q, hno ⟨ha2, by simp [hs2, hpc0]⟩ S hp, hs2, hpc0]; rfl⟩
  | checkTimeout =>
    obtain ⟨hs2, ha2⟩ := h_snd (by rw [hpc0]; decide)
    have h2 := hk.2.2.1.1 p fun h ↦ by simp [procEnabled_def, hs2, hpc0] at h
    have hs3 := ((templateStep_stutter_iff ..).mp h2.1).symm.trans hs2
    have hce := comp_enabled hk.2.2.2 ⟨h2.2.1 ▸ ha2, by simp [hs3, hpc0]⟩
    exact ⟨hce.1, hs3 ▸ hce.2 q⟩
end

/-- Under synchronous lockstep execution (`IsSyncSubroundRun`), `chandraTouegAlg timeoutInit`
satisfies Strong Completeness for all `timeoutInit` and `N` (without `(PS1)`). -/
theorem ct_sync_strongCompleteness {timeoutInit N : ℕ}
    {π : ℕ → UntimedConfig CTLoc Unit CTDatum N}
    (hrun : IsSyncSubroundRun (chandraTouegAlg timeoutInit) π) :
    LTL.Formula.Satisfies stateVal π (strongCompletenessLTL Unit N) := by
  rw [satisfies_strongCompletenessLTL_iff]; intro p q; rw [satisfies_pairSCFormula_iff]
  by_cases hcp : ∀ t, IsCorrectProc (π t) p
  · by_cases hcq : ∀ t, IsCorrectProc (π t) q
    · exact ⟨0, fun t _ ⟨_, hnc⟩ ↦ False.elim (hnc (hcq t))⟩
    · push Not at hcq; obtain ⟨t₂, ht₂⟩ := hcq
      have hkc := not_isCorrectProc_of_le_untimed hrun.1 (by omega : t₂ ≤ 4 * (t₂ / 4 + 1) + 1) ht₂
      obtain ⟨K₀, hno⟩ : ∃ K₀, ∀ m ≥ K₀, ProcEnabled (π (4 * m + 2)) p
          (chandraTouegAlg timeoutInit).locRcv → ∀ S, ReceivingPred (chandraTouegAlg timeoutInit)
            (π (4 * m + 2)) (π (4 * m + 3)) p S → S q = ∅ := by
        by_cases hex : ∃ m ≥ t₂ / 4 + 1, ProcEnabled (π (4 * m + 2)) p
            (chandraTouegAlg timeoutInit).locRcv ∧ ∃ S, ReceivingPred (chandraTouegAlg timeoutInit)
              (π (4 * m + 2)) (π (4 * m + 3)) p S ∧ (S q).Nonempty
        · obtain ⟨m₀, _, _, S₀, hp₀, ⟨⟨⟩, hm₀⟩⟩ := hex
          have hemp := untimed_crashed_buf_empty_after hrun.1 p q (s₀ := 4 * m₀ + 3)
            (not_isCorrectProc_of_le_untimed hrun.1 (by omega) hkc)
            (Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ hb ↦
              Set.eq_empty_iff_forall_notMem.mp (hp₀.1 q) () ⟨hm₀, hb⟩)
          refine ⟨m₀ + 1, fun m hm _ S hp ↦ Set.eq_empty_of_subset_empty
            ((hemp (4 * m + 2) (by omega)) ▸ Set.subset_union_right.trans (hp.2.1 q).subset)⟩
        · exact ⟨t₂ / 4 + 1, fun m hm hen S hp ↦
            Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hex ⟨m, hm, hen, S, hp, hne⟩⟩
      let T := (((π (4 * K₀)).lstate p).lvar q).timeout
      let W := (((π (4 * K₀)).lstate p).lvar q).waitingTime
      have hlin : ∀ j, (((π (4 * (K₀ + j))).lstate p).lvar q).timeout = T ∧
          (((π (4 * (K₀ + j))).lstate p).lvar q).waitingTime = W + j := fun j ↦ by
        induction j with | zero => simp [T, W] | succ j ih =>
          have hst := ct_sync_round_step hrun p q (K₀ + j) (hcp _) (hno _ (by omega))
          rw [show K₀ + (j + 1) = K₀ + j + 1 by omega, hst.2]
          cases hpc : ((π (4 * (K₀ + j))).lstate p).pc with
          | crashed => exact False.elim (hcp _ hpc)
          | sendAlive | rcvAlive => simp [ctNextVal_sendAlive, ctNextVal_rcvAlive_empty, ih]; omega
          | checkTimeout => simp only [ctNextVal_checkTimeout]; split_ifs <;> simp [ih] <;> omega
      have hm_chk : ∃ m ≥ K₀ + T, ((π (4 * m)).lstate p).pc = .checkTimeout := by
        have hst0 := (ct_sync_round_step hrun p q (K₀ + T) (hcp _) (hno _ (by omega))).1
        have hst1 := (ct_sync_round_step hrun p q (K₀ + T + 1) (hcp _) (hno _ (by omega))).1
        cases hpc0 : ((π (4 * (K₀ + T))).lstate p).pc with
        | crashed => exact False.elim (hcp _ hpc0) | checkTimeout => exact ⟨K₀ + T, le_rfl, hpc0⟩
        | rcvAlive => exact ⟨K₀ + T + 1, by omega, by rw [hst0, hpc0, ctNextLoc_rcvAlive]⟩
        | sendAlive => exact ⟨K₀ + T + 2, by omega, by
            rw [show K₀ + T + 2 = K₀ + T + 1 + 1 by rfl, hst1, hst0, hpc0]; rfl⟩
      obtain ⟨m, hm, hpc_m⟩ := hm_chk; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
      have hlin_m := hlin (T + d); rw [← Nat.add_assoc, ← hd] at hlin_m
      have hsusp_m : IsSuspected (π (4 * (m + 1))) p q := by
        rw [isSuspected_iff, (ct_sync_round_step hrun p q m (hcp _) (hno _ (by omega))).2, hpc_m,
          ctNextVal_checkTimeout, decide_eq_true (by omega : (((π (4 * m)).lstate p).lvar q).timeout
            ≤ (((π (4 * m)).lstate p).lvar q).waitingTime)]
        cases (((π (4 * m)).lstate p).lvar q).suspected <;> simp
      have hmono : ∀ k, IsSuspected (π (4 * (m + 1) + k)) p q := fun k ↦ by
        induction k with | zero => simpa using hsusp_m | succ k ih =>
          rw [← Nat.add_assoc]
          exact untimed_suspected_mono hrun.1 p q hcp hno (4 * (m + 1) + k) (by omega) ih
      exact ⟨4 * (m + 1), fun t ht _ ↦
        by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hmono k⟩
  · push Not at hcp; obtain ⟨t₁, ht₁⟩ := hcp
    exact ⟨t₁, fun t ht ⟨hp, _⟩ ↦ False.elim (not_isCorrectProc_of_le_untimed hrun.1 ht ht₁ hp)⟩

/-- Synchronous Strong Completeness lifted to stuttered `IsAdmissibleSync` executions. -/
theorem ct_sync_strongCompleteness_admissible {timeoutInit N : ℕ}
    {π : ℕ → UntimedConfig CTLoc Unit CTDatum N}
    (hadm : IsAdmissibleSync (chandraTouegAlg timeoutInit) π) :
    LTL.Formula.Satisfies stateVal π (strongCompletenessLTL Unit N) :=
  ((isNextFree_strongCompletenessLTL Unit N).satisfies_congr_of_stutterEquiv_trace
    stateVal hadm.2.choose_spec.1).mpr (ct_sync_strongCompleteness hadm.2.choose_spec.2)
end WitnessesAndSync

end Papers.arxiv_2112_08826
