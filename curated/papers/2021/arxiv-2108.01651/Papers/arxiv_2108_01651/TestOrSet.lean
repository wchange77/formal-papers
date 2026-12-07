module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Yu Cheng Chan, Vassos Hadzilacos,
   Xing Hu, Sam Toueg, "An Impossibility Result on Strong Linearizability in Message-Passing
   Systems", arXiv:2108.01651, https://arxiv.org/abs/2108.01651. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01651.TestOrSetAlg
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Impossibility of 1-Resilient Lock-Free Strongly Linearizable Test-or-Set

Formalizes Theorem 1 (`thm:ToS`) and all supporting observations and claims in Section 3.1 of
Chan, Hadzilacos, Hu, and Toueg (`arXiv:2108.01651`):
* Observations `obs:ToSVal`, `obs:ToSBoV`, `obs:ToSBiV`;
* Claims `thm:ToSInit`, `thm:ToSCompleteMeansUni`, `thm:ToSNoDeli`;
* Theorem `thm:ToS`: for all `n ≥ 2`, there is no 1-resilient lock-free strongly linearizable
  implementation of Test-or-Set in an asynchronous message-passing system of `n` processes.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

section ToSProof

variable {P M S : Type*} [DecidableEq P] [DecidableEq M]

/-- **Observation `obs:ToSVal`** (`main.tex:979-988`):
If the `test` operation has returned some value `v ∈ {0, 1}` in a reachable configuration `c`,
then `c` is `v`-valent. -/
theorem obs_tos_val {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    {c : AsyncConfig P M (ToSWrapState S)} {v : Bool}
    (hout : tosOutcome p₀ c = some v) :
    (tosAlg I p₀ p₁).IsValent (tosOutcome p₀) c v :=
  AsyncSystem.isValent_of_outcome_stable (fun hmtr h => tosOutcome_stable hmtr h) hout

private lemma tos_fair_completes_op [Fintype P] {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (tosCanInvoke p₀ p₁))
    {c : AsyncConfig P M (ToSWrapState S)} {ps : Finset P} {q : P}
    (hr : (tosAlg I p₀ p₁).Reachable c) (hq_mem : q ∈ ps) (hq_client : q = p₀ ∨ q = p₁)
    (hcrash : (psᶜ : Set P).ncard ≤ 1) :
    ∃ xs c', (∀ e ∈ xs, e.proc ∈ ps) ∧ (tosAlg I p₀ p₁).lts.MTr c xs c' ∧ tosCompleted c' := by
  obtain ⟨ss, xs, h0, homega, hps, hcorr, hrel⟩ :=
    (tosAlg I p₀ p₁).exists_fair_exec_on ⟨q, hq_mem⟩ c
  obtain ⟨t₁, _, ht₁⟩ := hcorr q hq_mem 0
  have hr_t1 : (tosAlg I p₀ p₁).Reachable (ss (t₁ + 1)) := by
    have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1)); rw [h0] at hm; exact hr.trans ⟨_, hm⟩
  by_cases hcomp1 : tosCompleted (ss (t₁ + 1))
  · have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1)); rw [h0] at hm
    refine ⟨xs.extract 0 (t₁ + 1), ss (t₁ + 1), ?_, hm, hcomp1⟩
    intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [ωSequence.get_extract (by rw [ωSequence.length_extract] at hj; omega)]
    exact hps _
  · have hinv_t1 := tosInv_of_reachable hne hr_t1
    have hcomp_q0 : ((ss (t₁ + 1)).proc q).ist.completed = 0 := by
      have h0le : Impl.totalCompleted (tosProjectConfig (ss (t₁ + 1))) = 0 :=
        Nat.eq_zero_of_not_pos hcomp1
      have hle := Finset.single_le_sum (f := fun p => ((ss (t₁ + 1)).proc p).ist.completed)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      have hle' : ((ss (t₁ + 1)).proc q).ist.completed ≤
          Impl.totalCompleted (tosProjectConfig (ss (t₁ + 1))) := hle
      omega
    have hinv_ne : ((ss (t₁ + 1)).proc q).ist.invoked ≠ [] := by
      have h := tos_invoked_ne_nil_after_step hne (homega t₁) (ht₁ ▸ hq_client)
      rwa [ht₁] at h
    have hpend_q : ((tosProjectConfig (ss (t₁ + 1))).proc q).pending.isSome = true := by
      rcases hq_client with rfl | rfl
      · rcases hinv_t1.inv_p₀ with ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc1, _⟩
        · exact absurd hi hinv_ne
        · simp [hp]
        · omega
      · rcases hinv_t1.inv_p₁ with ⟨hi, _, _⟩ | ⟨_, hp, _⟩ | ⟨_, _, hc1⟩
        · exact absurd hi hinv_ne
        · simp [hp]
        · omega
    have hcrash_xs : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1 := by
      have hsub : {p : P | ¬ AsyncCorrect p xs} ⊆ (psᶜ : Set P) := fun p hp hpin =>
        hp (hcorr p hpin)
      exact (Set.ncard_le_ncard hsub).trans hcrash
    obtain ⟨k, hk⟩ := tos_suffix_inc_completed hne hlf hr_t1 homega hrel hcrash_xs
      (hcorr q hq_mem) hpend_q
    have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1 + k)); rw [h0] at hm
    refine ⟨xs.extract 0 (t₁ + 1 + k), ss (t₁ + 1 + k), ?_, hm, lt_of_le_of_lt (Nat.zero_le _) hk⟩
    intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [ωSequence.get_extract (by rw [ωSequence.length_extract] at hj; omega)]
    exact hps _

private lemma tos_eventually_test_completes [Fintype P] {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (tosCanInvoke p₀ p₁))
    {c : AsyncConfig P M (ToSWrapState S)} (hr : (tosAlg I p₀ p₁).Reachable c) :
    ∃ xs c', (tosAlg I p₀ p₁).lts.MTr c xs c' ∧ (c'.proc p₀).ist.completed = 1 := by
  obtain ⟨ss, xs, h0, homega, _, hcorr, hrel⟩ :=
    (tosAlg I p₀ p₁).exists_fair_exec_on (Finset.univ_nonempty_iff.mpr ⟨p₀⟩) c
  have hr_at : ∀ k, (tosAlg I p₀ p₁).Reachable (ss k) := fun k => by
    have hm := homega.extract_mTr (Nat.zero_le k); rw [h0] at hm; exact hr.trans ⟨_, hm⟩
  by_contra hnever
  have hnot1 : ∀ k, ((ss k).proc p₀).ist.completed = 0 := fun k => by
    rcases (tosInv_of_reachable hne (hr_at k)).inv_p₀ with
      ⟨_, _, hc0, _⟩ | ⟨_, _, hc0, _⟩ | ⟨_, _, hc1, _⟩
    · exact hc0
    · exact hc0
    · have hm := homega.extract_mTr (Nat.zero_le k); rw [h0] at hm
      exact False.elim (hnever ⟨xs.extract 0 k, ss k, hm, hc1⟩)
  obtain ⟨t₁, _, ht₁⟩ := hcorr p₀ (Finset.mem_univ p₀) 0
  have hinv_t1_ne : ((ss (t₁ + 1)).proc p₀).ist.invoked ≠ [] := by
    have h := tos_invoked_ne_nil_after_step hne (homega t₁) (Or.inl ht₁)
    rwa [ht₁] at h
  have hpend_all : ∀ t ≥ t₁ + 1, ((tosProjectConfig (ss t)).proc p₀).pending.isSome = true := by
    intro t ht
    have hne_t : ((ss t).proc p₀).ist.invoked ≠ [] :=
      tos_invoked_ne_nil_stable (homega.extract_mTr ht) hinv_t1_ne
    rcases (tosInv_of_reachable hne (hr_at t)).inv_p₀ with
      ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc1, _⟩
    · exact absurd hi hne_t
    · simp [hp]
    · have := hnot1 t; omega
  have hcrash_xs : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1 := by
    have hempty : {p : P | ¬ AsyncCorrect p xs} = ∅ := by
      ext p; simp [hcorr p (Finset.mem_univ p)]
    simp [hempty]
  have hbound : ∀ t, Impl.totalCompleted (tosProjectConfig (ss t)) ≤ 1 := by
    intro t
    have hsum : Impl.totalCompleted (tosProjectConfig (ss t)) = ((ss t).proc p₁).ist.completed := by
      rw [Impl.totalCompleted_eq_sum]
      simp only [tosProjectConfig_proc]
      rw [Finset.sum_eq_single p₁]
      · intro q _ hqp1
        by_cases hqp0 : q = p₀
        · subst hqp0; exact hnot1 t
        · exact ((tosInv_of_reachable hne (hr_at t)).inv_other q hqp0 hqp1).2.2
      · intro h; exact absurd (Finset.mem_univ p₁) h
    rw [hsum]
    rcases (tosInv_of_reachable hne (hr_at t)).inv_p₁ with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      omega
  obtain ⟨k₁, hlt1⟩ := tos_suffix_inc_completed hne hlf (hr_at (t₁ + 1)) homega hrel hcrash_xs
    (hcorr p₀ (Finset.mem_univ p₀)) (hpend_all (t₁ + 1) le_rfl)
  obtain ⟨k₂, hlt2⟩ := tos_suffix_inc_completed hne hlf (hr_at (t₁ + 1 + k₁)) homega hrel hcrash_xs
    (hcorr p₀ (Finset.mem_univ p₀)) (hpend_all (t₁ + 1 + k₁) (by omega))
  have hb := hbound (t₁ + 1 + k₁ + k₂)
  omega

/-- **Observation `obs:ToSBoV`** (`main.tex:990-1013`):
A reachable configuration `c` cannot be both `0`-valent and `1`-valent. -/
theorem obs_tos_not_both_valent [Fintype P] {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (tosCanInvoke p₀ p₁))
    (hlin : I.IsLinearizableImpl (tosCanInvoke p₀ p₁) (tosSpec P))
    {c : AsyncConfig P M (ToSWrapState S)} (hr : (tosAlg I p₀ p₁).Reachable c) :
    ¬ ((tosAlg I p₀ p₁).IsValent (tosOutcome p₀) c false ∧
      (tosAlg I p₀ p₁).IsValent (tosOutcome p₀) c true) := by
  obtain ⟨xs, c', hmtr, hcomp⟩ := tos_eventually_test_completes hne hlf hr
  obtain ⟨v, hv⟩ := tosOutcome_isSome_of_completed hne hlin (hr.trans ⟨xs, hmtr⟩) hcomp
  exact AsyncSystem.not_both_valent_of_exists_outcome ⟨xs, c', v, hmtr, hv⟩

/-- **Observation `obs:ToSBiV`** (`main.tex:1015-1028`):
If `c` is a reachable bivalent configuration, then for each `v ∈ {0, 1}` there exists a finite
history `H_v` such that `H_v(c)` is `v`-valent. -/
theorem obs_tos_bivalent_reaches_valent {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    {c : AsyncConfig P M (ToSWrapState S)}
    (hbi : (tosAlg I p₀ p₁).IsBivalent (tosOutcome p₀) c) (v : Bool) :
    ∃ xs c', (tosAlg I p₀ p₁).lts.MTr c xs c' ∧
      (tosAlg I p₀ p₁).IsValent (tosOutcome p₀) c' v :=
  AsyncSystem.bivalent_reaches_valent (fun hmtr h => tosOutcome_stable hmtr h) hbi v

/-- **Claim `thm:ToSInit`** (`main.tex:1030-1050`):
The initial configuration `C_init` (before any operation is invoked) is bivalent. -/
theorem claim_tos_init_bivalent [Fintype P] {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (tosCanInvoke p₀ p₁))
    (hlin : I.IsLinearizableImpl (tosCanInvoke p₀ p₁) (tosSpec P)) :
    (tosAlg I p₀ p₁).IsBivalent (tosOutcome p₀) (tosAlg I p₀ p₁).initConfig := by
  have hinit_r : (tosAlg I p₀ p₁).Reachable (tosAlg I p₀ p₁).initConfig :=
    (tosAlg I p₀ p₁).reachable_init
  obtain ⟨f, hf⟩ := hlin
  constructor
  · -- Show `C_init` is not `0`-valent: `p₁` completes `set` without `p₀`, then `p₀` runs `test`.
    intro h0val
    let ps1 : Finset P := Finset.univ.erase p₀
    have hp1_in : p₁ ∈ ps1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p₁⟩
    have hcrash1 : (ps1ᶜ : Set P).ncard ≤ 1 := by
      have hsub : (ps1ᶜ : Set P) ⊆ {p₀} := fun q hq => by
        simp only [Set.mem_compl_iff, Finset.mem_coe, ps1, Finset.mem_erase, Finset.mem_univ,
          and_true, not_not] at hq
        exact hq
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    obtain ⟨xs₁, c₁, hps1, hmtr₁, hcomp₁⟩ :=
      tos_fair_completes_op hne hlf hinit_r hp1_in (Or.inr rfl) hcrash1
    have hinv₁ := tosInv_mTr hne (tosInv_init I p₀ p₁) hmtr₁
    have hp₀_unmoved : c₁.proc p₀ = (tosAlg I p₀ p₁).initConfig.proc p₀ :=
      tos_proc_eq_of_not_step (fun e he => (Finset.mem_erase.mp (hps1 e he)).1) hmtr₁
    have hp₁_done : (c₁.proc p₁).ist.completed = 1 := by
      have hsum : Impl.totalCompleted (tosProjectConfig c₁) = (c₁.proc p₁).ist.completed := by
        rw [Impl.totalCompleted_eq_sum]
        simp only [tosProjectConfig_proc]
        rw [Finset.sum_eq_single p₁]
        · intro q _ hqp1
          by_cases hqp0 : q = p₀
          · subst hqp0; rw [hp₀_unmoved]; rfl
          · exact (hinv₁.inv_other q hqp0 hqp1).2.2
        · intro h; exact absurd (Finset.mem_univ p₁) h
      rw [tosCompleted_iff, hsum] at hcomp₁
      rcases hinv₁.inv_p₁ with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    obtain ⟨xs₂, c₂, hmtr₂, hp₀_done⟩ := tos_eventually_test_completes hne hlf ⟨xs₁, hmtr₁⟩
    obtain ⟨v, hv⟩ := tosOutcome_isSome_of_completed hne ⟨f, hf⟩
      ⟨xs₁ ++ xs₂, LTS.MTr.comp _ hmtr₁ hmtr₂⟩ hp₀_done
    have hv_true : v = true := by
      have hmtr12 := LTS.MTr.comp _ hmtr₁ hmtr₂
      let H₁ := tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig xs₁
      let H₂ := tosProjectHist I p₀ p₁ c₁ xs₂
      have hpmtr₁ : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig H₁ (tosProjectConfig c₁) := by
        rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
        exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) hmtr₁
      have hpmtr₂ := tosProjectHist_mTr hne hinv₁ hmtr₂
      have hpmtr12 := LTS.MTr.comp _ hpmtr₁ hpmtr₂
      have hflin := hf (H₁ ++ H₂) ⟨tosProjectConfig c₂, hpmtr12⟩
      obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, hSeq, hMem, hEq, hPrec⟩ := hflin
      obtain ⟨calls, hcalls⟩ := Impl.exists_calls_of_isLinearizationOf
        ⟨I.objHistory (H₁ ++ H₂) ++ R, ⟨R, hR, rfl, hwf'⟩, hSeq, hMem, hEq, hPrec⟩
      have hobj_app : I.objHistory (H₁ ++ H₂) =
          I.objHistory H₁ ++ I.objHistoryFrom (tosProjectConfig c₁) H₂ :=
        Impl.objHistoryFrom_append hpmtr₁ hpmtr₂
      have hdec_p1_1 := Impl.objHistory_proc_decomp hpmtr₁ p₁
      have hdec_p0_1 := Impl.objHistory_proc_decomp hpmtr₁ p₀
      have hp1_pend1 : (c₁.proc p₁).ist.pending = none := by
        rcases hinv₁.inv_p₁ with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hp, _⟩
        · omega
        · omega
        · exact hp
      have hp0_pend1 : (c₁.proc p₀).ist.pending = none := by rw [hp₀_unmoved]; rfl
      have hp0_comp1 : (c₁.proc p₀).ist.completed = 0 := by rw [hp₀_unmoved]; rfl
      simp only [tosProjectConfig_proc] at hdec_p1_1 hdec_p0_1
      rw [hp1_pend1, hp₁_done] at hdec_p1_1
      rw [hp0_pend1, hp0_comp1] at hdec_p0_1
      obtain ⟨calls1, hcalls1, hlen1⟩ := hdec_p1_1
      obtain ⟨calls0, hcalls0, hlen0⟩ := hdec_p0_1
      have hp0_nil1 : History.procSubhistory (I.objHistory H₁) p₀ = [] := by
        cases calls0 with
        | nil => exact hcalls0
        | cons _ _ => simp at hlen0
      have hp1_len1 : 1 < (History.procSubhistory (I.objHistory H₁) p₁).length := by
        rw [hcalls1, History.length_flatMap_toEvents, hlen1]; omega
      obtain ⟨r₁, hr₁_H1⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff p₁ (I.objHistory H₁) 1).mpr hp1_len1)
      have hr₁_lt : r₁ < (I.objHistory H₁).length := (History.nthProcPos_lt_length hr₁_H1).1
      have hr₁_H' : History.respPos (I.objHistory (H₁ ++ H₂) ++ R) ⟨p₁, 0⟩ = some r₁ := by
        rw [hobj_app, List.append_assoc]
        exact (History.nthProcPos_append_left _ hp1_len1).trans hr₁_H1
      have hinv₂ := tosInv_mTr hne hinv₁ hmtr₂
      have hp0_resp : ∃ r, (c₂.proc p₀).testResp = some r := by
        rcases hinv₂.inv_p₀ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, _, _, hs⟩ <;> try omega
        exact Option.isSome_iff_exists.mp hs
      obtain ⟨r0, hr0⟩ := hp0_resp
      have hp0_sub12 : History.procSubhistory (I.objHistory (H₁ ++ H₂)) p₀ =
          [.inv p₀ () .test, .resp p₀ () r0] := by
        rw [← tosProjectHist_append hmtr₁ hmtr₂]
        exact tosTestResp_eq_objHistory hne hmtr12 r0 hr0
      have hr0_eq : r0 = .testVal v :=
        Option.some.inj (hr0.symm.trans (tosOutcome_eq_some_iff.mp hv))
      have hp0_len12 : 0 < (History.procSubhistory (I.objHistory (H₁ ++ H₂) ++ R) p₀).length := by
        rw [History.procSubhistory_append, hp0_sub12]; simp
      obtain ⟨i₀, hi₀_H'⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff p₀ (I.objHistory (H₁ ++ H₂) ++ R) 0).mpr hp0_len12)
      have hi₀_ge : (I.objHistory H₁).length ≤ i₀ := by
        rw [hobj_app, List.append_assoc] at hi₀_H'
        have hge : (History.procSubhistory (I.objHistory H₁) p₀).length ≤ 0 := by
          rw [hp0_nil1]; exact le_rfl
        rw [History.nthProcPos_append_right _ _ hge] at hi₀_H'
        obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hi₀_H'
        omega
      have hc1_H' : History.IsCompletedOp (I.objHistory (H₁ ++ H₂) ++ R) ⟨p₁, 0⟩ := by
        simp [History.IsCompletedOp, hr₁_H']
      have hc0_H' : History.IsCompletedOp (I.objHistory (H₁ ++ H₂) ++ R) ⟨p₀, 0⟩ := by
        rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, hp0_sub12]; simp
      have hprec_S : History.prec (f (H₁ ++ H₂)) ⟨p₁, 0⟩ ⟨p₀, 0⟩ :=
        hPrec ⟨p₁, 0⟩ ⟨p₀, 0⟩ hc1_H' hc0_H' ⟨r₁, i₀, hr₁_H', hi₀_H', by omega⟩
      have hS_c1 : History.IsCompletedOp (f (H₁ ++ H₂)) ⟨p₁, 0⟩ := by
        rw [← hEq.isCompletedOp_iff, History.isCompletedOp_complete_iff hwf']; exact hc1_H'
      have hS_c0 : History.IsCompletedOp (f (H₁ ++ H₂)) ⟨p₀, 0⟩ := by
        rw [← hEq.isCompletedOp_iff, History.isCompletedOp_complete_iff hwf']; exact hc0_H'
      have hcnt1 : 0 < countProcCalls p₁ calls := by
        rw [History.isCompletedOp_iff_lt_length, hcalls, History.procSubhistory_flatMap_toEvents,
          History.length_flatMap_toEvents, length_filter_proc_eq_countProcCalls] at hS_c1
        simp only [Nat.mul_zero, Nat.zero_add] at hS_c1
        omega
      have hcnt0 : 0 < countProcCalls p₀ calls := by
        rw [History.isCompletedOp_iff_lt_length, hcalls, History.procSubhistory_flatMap_toEvents,
          History.length_flatMap_toEvents, length_filter_proc_eq_countProcCalls] at hS_c0
        simp only [Nat.mul_zero, Nat.zero_add] at hS_c0
        omega
      obtain ⟨j₁, hj₁, hop1⟩ := exists_opIdAt_of_lt_countProcCalls calls ⟨p₁, 0⟩ hcnt1
      obtain ⟨j₀, hj₀, hop0⟩ := exists_opIdAt_of_lt_countProcCalls calls ⟨p₀, 0⟩ hcnt0
      have hj_lt : j₁ < j₀ := by
        rw [hcalls, ← hop1, ← hop0, prec_flatMap_toEvents_opIdAt_iff] at hprec_S
        exact hprec_S
      have hp1_op : calls[j₁].op = .set := by
        have hinv_p1 := (invPos_respPos_opIdAt calls j₁ hj₁).1
        rw [hop1] at hinv_p1
        have hget := History.nthProcPos_getElem? hinv_p1
        rw [flatMap_toEvents_getElem?_even calls j₁ hj₁, ← hcalls, ← hEq p₁,
          History.procSubhistory_complete] at hget
        have hmem_c : Event.inv calls[j₁].proc calls[j₁].obj calls[j₁].op ∈
            History.complete (History.procSubhistory (I.objHistory (H₁ ++ H₂) ++ R) p₁) :=
          List.mem_of_getElem? hget.symm
        have hmem_H' := History.mem_of_mem_complete hmem_c
        rw [History.procSubhistory_append] at hmem_H'
        rcases List.mem_append.mp hmem_H' with hm_H | hm_R
        · have hp_eq : calls[j₁].proc = p₁ := by
            have h := congrArg OpId.proc hop1; simpa [opIdAt] using h
          exact tos_p1_inv_eq_set hne hpmtr12 _ (List.mem_filter.mp hm_H).1 _
            (by cases calls[j₁].obj; rw [hp_eq])
        · have := hR _ (List.mem_filter.mp hm_R).1; simp at this
      have hp0_op_res : calls[j₀].op = .test ∧ calls[j₀].res = .testVal v := by
        have hpre0 := Impl.procSubhistory_prefix_of_isLinearizationOf
          ⟨I.objHistory (H₁ ++ H₂) ++ R, ⟨R, hR, rfl, hwf'⟩, hSeq, hMem, hEq, hPrec⟩ p₀
        rw [History.procSubhistory_complete, hp0_sub12, hr0_eq] at hpre0
        have hcomp_eq : History.complete
            ([.inv p₀ () .test, .resp p₀ () (.testVal v)] : SingleObjHist P ToSOp ToSResp) =
            [.inv p₀ () .test, .resp p₀ () (.testVal v)] := by simp [History.complete]
        rw [hcomp_eq] at hpre0
        have hget0 := History.nthProcPos_getElem? (invPos_respPos_opIdAt calls j₀ hj₀).1
        have hget1 := History.nthProcPos_getElem? (invPos_respPos_opIdAt calls j₀ hj₀).2
        rw [hop0] at hget0 hget1
        rw [flatMap_toEvents_getElem?_even calls j₀ hj₀] at hget0
        rw [flatMap_toEvents_getElem?_odd calls j₀ hj₀] at hget1
        rw [← hcalls] at hget0 hget1
        obtain ⟨t, ht⟩ := hpre0
        rw [← ht] at hget0 hget1
        simp only [List.cons_append, Nat.mul_zero, Nat.zero_add,
          List.getElem?_cons_zero, List.getElem?_cons_succ] at hget0 hget1
        have h0' := Option.some.inj hget0
        have h1' := Option.some.inj hget1
        exact ⟨by injection h0', by injection h1'⟩
      rw [hcalls, mem_tosSpec_flatMap_iff] at hMem
      have hspec0 := hMem j₀ hj₀
      rw [hp0_op_res.1, hp0_op_res.2] at hspec0
      have hany : (calls.take j₀).any (fun c => decide (c.op = .set)) = true := by
        refine List.any_eq_true.mpr ⟨calls[j₁], ?_, by simp [hp1_op]⟩
        rw [List.mem_iff_getElem]
        exact ⟨j₁, by simp; omega, by simp [List.getElem_take]⟩
      rw [hany] at hspec0
      injection hspec0
    rw [hv_true] at hv
    exact h0val (xs₁ ++ xs₂) c₂ (LTS.MTr.comp _ hmtr₁ hmtr₂) hv
  · -- Show `C_init` is not `1`-valent: `p₀` completes `test` without `p₁` taking any steps!
    intro h1val
    let ps0 : Finset P := Finset.univ.erase p₁
    have hp0_in : p₀ ∈ ps0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p₀⟩
    have hcrash0 : (ps0ᶜ : Set P).ncard ≤ 1 := by
      have hsub : (ps0ᶜ : Set P) ⊆ {p₁} := fun q hq => by
        simp only [Set.mem_compl_iff, Finset.mem_coe, ps0, Finset.mem_erase, Finset.mem_univ,
          and_true, not_not] at hq
        exact hq
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    obtain ⟨xs₀, c₀, hps0, hmtr₀, hcomp₀⟩ :=
      tos_fair_completes_op hne hlf hinit_r hp0_in (Or.inl rfl) hcrash0
    have hinv₀ := tosInv_mTr hne (tosInv_init I p₀ p₁) hmtr₀
    have hp₁_unmoved : c₀.proc p₁ = (tosAlg I p₀ p₁).initConfig.proc p₁ :=
      tos_proc_eq_of_not_step (fun e he => (Finset.mem_erase.mp (hps0 e he)).1) hmtr₀
    have hp₀_done : (c₀.proc p₀).ist.completed = 1 := by
      have hsum : Impl.totalCompleted (tosProjectConfig c₀) = (c₀.proc p₀).ist.completed := by
        rw [Impl.totalCompleted_eq_sum]
        simp only [tosProjectConfig_proc]
        rw [Finset.sum_eq_single p₀]
        · intro q _ hqp0
          by_cases hqp1 : q = p₁
          · subst hqp1; rw [hp₁_unmoved]; rfl
          · exact (hinv₀.inv_other q hqp0 hqp1).2.2
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [tosCompleted_iff, hsum] at hcomp₀
      rcases hinv₀.inv_p₀ with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
    obtain ⟨v, hv⟩ := tosOutcome_isSome_of_completed hne ⟨f, hf⟩ ⟨xs₀, hmtr₀⟩ hp₀_done
    have hv_false : v = false := by
      let H₀ := tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig xs₀
      have hpmtr₀ : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig H₀ (tosProjectConfig c₀) := by
        rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
        exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) hmtr₀
      have hflin := hf H₀ ⟨tosProjectConfig c₀, hpmtr₀⟩
      obtain ⟨calls, hcalls⟩ := Impl.exists_calls_of_isLinearizationOf hflin
      have hsub_p0 : History.procSubhistory (I.objHistory H₀) p₀ =
          [.inv p₀ () .test, .resp p₀ () (.testVal v)] := by
        exact tosTestResp_eq_objHistory hne hmtr₀ (.testVal v) (tosOutcome_eq_some_iff.mp hv)
      have hno_set : ∀ c ∈ calls, c.op ≠ .set := by
        intro c hc hop
        have hproc_ne : c.proc ≠ p₀ := by
          intro hcp0
          have hmem_S : Event.inv p₀ () .set ∈ History.procSubhistory (f H₀) p₀ := by
            refine List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩
            rw [hcalls, List.mem_flatMap]
            exact ⟨c, hc, by cases c.obj; rw [← hcp0, ← hop]; simp [OpCall.toEvents]⟩
          obtain ⟨H', ⟨R, hR, rfl, _⟩, _, _, hEq, _⟩ := hflin
          rw [← hEq p₀, History.procSubhistory_complete, History.procSubhistory_append,
            hsub_p0] at hmem_S
          rcases List.mem_append.mp (History.mem_of_mem_complete hmem_S) with h1 | h2
          · simp at h1
          · have := hR _ (List.mem_filter.mp h2).1; simp at this
        have hnil_c : History.procSubhistory (I.objHistory H₀) c.proc = [] := by
          have hdec := Impl.objHistory_proc_decomp hpmtr₀ c.proc
          have hst : (c₀.proc c.proc).ist.pending = none ∧ (c₀.proc c.proc).ist.completed = 0 := by
            by_cases hcp1 : c.proc = p₁
            · rw [hcp1, hp₁_unmoved]; exact ⟨rfl, rfl⟩
            · have := hinv₀.inv_other c.proc hproc_ne hcp1; exact ⟨this.2.1, this.2.2⟩
          rw [tosProjectConfig_proc, hst.1, hst.2] at hdec
          obtain ⟨cs, hcs, hlen⟩ := hdec
          cases cs with
          | nil => exact hcs
          | cons _ _ => simp at hlen
        have hS_nil := Impl.procSubhistory_eq_nil_of_isLinearizationOf hflin hnil_c
        have hmem_S : Event.inv c.proc c.obj c.op ∈ History.procSubhistory (f H₀) c.proc := by
          refine List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩
          rw [hcalls, List.mem_flatMap]
          exact ⟨c, hc, by simp [OpCall.toEvents]⟩
        rw [hS_nil] at hmem_S; cases hmem_S
      have hpre := Impl.procSubhistory_prefix_of_isLinearizationOf hflin p₀
      rw [History.procSubhistory_complete, hsub_p0, hcalls,
        History.procSubhistory_flatMap_toEvents] at hpre
      have hcomp_eq : History.complete
          ([.inv p₀ () .test, .resp p₀ () (.testVal v)] : SingleObjHist P ToSOp ToSResp) =
          [.inv p₀ () .test, .resp p₀ () (.testVal v)] := by simp [History.complete]
      rw [hcomp_eq] at hpre
      obtain ⟨c0, _, hflt, _, hop, hres⟩ := extract_first_proc_call hpre
      have hc0_mem : c0 ∈ calls := (List.mem_filter.mp (hflt ▸ List.mem_cons_self)).1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc0_mem
      obtain ⟨_, _, _, hMem, _, _⟩ := hflin
      rw [hcalls, mem_tosSpec_flatMap_iff] at hMem
      have hspec_i := hMem i hi
      rw [hop, hres] at hspec_i
      have hnone_set : (calls.take i).any (fun c => decide (c.op = .set)) = false := by
        refine List.any_eq_false.mpr fun c hc => ?_
        simp [hno_set c (List.mem_of_mem_take hc)]
      rw [hnone_set] at hspec_i
      injection hspec_i
    rw [hv_false] at hv
    exact h1val xs₀ c₀ hmtr₀ hv

/-- **Claim `thm:ToSCompleteMeansUni`** (`main.tex:1052-1096`):
If `c` is a reachable bivalent configuration of Algorithm `A`, then no operation has completed
in `c`. -/
theorem claim_tos_bivalent_no_completed [Fintype P] {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hsl : IsStronglyLinearizableToS I p₀ p₁)
    {c : AsyncConfig P M (ToSWrapState S)}
    (hr : (tosAlg I p₀ p₁).Reachable c)
    (hbi : (tosAlg I p₀ p₁).IsBivalent (tosOutcome p₀) c) :
    ¬ tosCompleted c := by
  intro hcomp
  obtain ⟨f, hflin, hfpre⟩ := hsl
  obtain ⟨xs, hmtr⟩ := hr
  have hinv := tosInv_mTr hne (tosInv_init I p₀ p₁) hmtr
  have hp0_zero : (c.proc p₀).ist.completed = 0 := by
    rcases hinv.inv_p₀ with ⟨_, _, hc0, _⟩ | ⟨_, _, hc0, _⟩ | ⟨_, _, hc1, _⟩
    · exact hc0
    · exact hc0
    · obtain ⟨v, hv⟩ := tosOutcome_isSome_of_completed hne ⟨f, hflin⟩ ⟨xs, hmtr⟩ hc1
      have hval := obs_tos_val (I := I) (p₁ := p₁) hv
      cases v
      · exact absurd hval hbi.1
      · exact absurd hval hbi.2
  have hp1_one : (c.proc p₁).ist.completed = 1 := by
    have hsum : Impl.totalCompleted (tosProjectConfig c) = (c.proc p₁).ist.completed := by
      rw [Impl.totalCompleted_eq_sum]
      simp only [tosProjectConfig_proc]
      rw [Finset.sum_eq_single p₁]
      · intro q _ hqp1
        by_cases hqp0 : q = p₀
        · subst hqp0; exact hp0_zero
        · exact (hinv.inv_other q hqp0 hqp1).2.2
      · intro h; exact absurd (Finset.mem_univ p₁) h
    rw [tosCompleted_iff, hsum] at hcomp
    rcases hinv.inv_p₁ with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hex_ext : ∀ v : Bool, ∃ xs_v c_v,
      (tosAlg I p₀ p₁).lts.MTr c xs_v c_v ∧ tosOutcome p₀ c_v = some v := by
    intro v
    have hnv : ¬ (tosAlg I p₀ p₁).IsValent (tosOutcome p₀) c (!v) := by
      cases v
      · exact hbi.2
      · exact hbi.1
    rw [AsyncSystem.not_isValent_iff] at hnv
    obtain ⟨ys, c', hm, ho⟩ := hnv
    rw [Bool.not_not] at ho
    exact ⟨ys, c', hm, ho⟩
  obtain ⟨xs₀, c₀, hmtr₀, ho₀⟩ := hex_ext false
  obtain ⟨xs₁, c₁, hmtr₁, ho₁⟩ := hex_ext true
  let H := tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig xs
  let H'₀ := tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig (xs ++ xs₀)
  let H'₁ := tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig (xs ++ xs₁)
  have hpmtr : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig H (tosProjectConfig c) := by
    rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) hmtr
  have hpmtr₀ : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig H'₀ (tosProjectConfig c₀) := by
    rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) (LTS.MTr.comp _ hmtr hmtr₀)
  have hpmtr₁ : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig H'₁ (tosProjectConfig c₁) := by
    rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) (LTS.MTr.comp _ hmtr hmtr₁)
  have hf_pre₀ : f H <+: f H'₀ := hfpre H H'₀ ⟨_, hpmtr⟩ ⟨_, hpmtr₀⟩ (by
    rw [show H'₀ = H ++ tosProjectHist I p₀ p₁ c xs₀ from tosProjectHist_append hmtr hmtr₀]
    exact List.prefix_append _ _)
  have hf_pre₁ : f H <+: f H'₁ := hfpre H H'₁ ⟨_, hpmtr⟩ ⟨_, hpmtr₁⟩ (by
    rw [show H'₁ = H ++ tosProjectHist I p₀ p₁ c xs₁ from tosProjectHist_append hmtr hmtr₁]
    exact List.prefix_append _ _)
  have hfH_ne : f H ≠ [] := by
    have hpre_p1 := Impl.procSubhistory_prefix_of_isLinearizationOf (hflin H ⟨_, hpmtr⟩) p₁
    have hdec1 := Impl.objHistory_proc_decomp hpmtr p₁
    have hp1_pend : (c.proc p₁).ist.pending = none := by
      rcases hinv.inv_p₁ with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hp, _⟩
      · omega
      · omega
      · exact hp
    rw [tosProjectConfig_proc, hp1_pend, hp1_one] at hdec1
    obtain ⟨cs1, hcs1, hlen1⟩ := hdec1
    rw [History.procSubhistory_complete, hcs1,
      History.complete_eq_self_of_isSequential_even (History.isSequential_flatMap_toEvents _)
        (by rw [History.length_flatMap_toEvents]; omega)] at hpre_p1
    intro hnil
    rw [hnil, History.procSubhistory_nil] at hpre_p1
    have hlen_le := hpre_p1.length_le
    rw [History.length_flatMap_toEvents, hlen1] at hlen_le
    simp at hlen_le
  have hhead_info : ∀ (v : Bool) (ys : List (AsyncStep P M))
      (cv : AsyncConfig P M (ToSWrapState S)),
      (tosAlg I p₀ p₁).lts.MTr c ys cv → tosOutcome p₀ cv = some v →
      ∃ a b : OpCall P (fun _ : Unit => ToSOp) (fun _ : Unit => ToSResp),
        f (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig (xs ++ ys)) =
          [a, b].flatMap OpCall.toEvents ∧
        (v = false → a.proc = p₀) ∧
        (v = true → a.proc = p₁) := by
    intro v ys cv hmv hov
    let Hv := tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig (xs ++ ys)
    have hm12 := LTS.MTr.comp _ hmtr hmv
    have hpmtrv : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig Hv (tosProjectConfig cv) := by
      rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
      exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) hm12
    have hlinv := hflin Hv ⟨_, hpmtrv⟩
    obtain ⟨calls, hcalls⟩ := Impl.exists_calls_of_isLinearizationOf hlinv
    have hinvv := tosInv_mTr hne hinv hmv
    have hp0_resp : (cv.proc p₀).testResp = some (.testVal v) :=
      tosOutcome_eq_some_iff.mp hov
    have hp0_sub := tosTestResp_eq_objHistory hne hm12 (.testVal v) hp0_resp
    have hp1_done_v : (cv.proc p₁).ist.completed = 1 := by
      have hle := impl_mTr_completed_le (tosProjectHist_mTr hne hinv hmv) p₁
      simp only [tosProjectConfig_proc] at hle
      rcases hinvv.inv_p₁ with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> omega
    have hp1_pend_v : (cv.proc p₁).ist.pending = none := by
      rcases hinvv.inv_p₁ with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hp, _⟩
      · omega
      · omega
      · exact hp
    have hcount_p0 : (calls.filter fun c => decide (c.proc = p₀)).length = 1 := by
      obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, _, _, hEq, _⟩ := hlinv
      have hRp0 : History.procSubhistory R p₀ = [] := by
        have hseq' := hwf' p₀
        rw [History.procSubhistory_append, hp0_sub] at hseq'
        exact History.isRespList_eq_nil_of_isSequential_even
          (History.isSequential_flatMap_toEvents [⟨p₀, (), .test, .testVal v⟩])
          (by simp [OpCall.toEvents]) (fun e he => hR e (List.mem_filter.mp he).1) hseq'
      have hS0 := hEq p₀
      rw [hcalls, History.procSubhistory_flatMap_toEvents, History.procSubhistory_complete,
        History.procSubhistory_append, hp0_sub, hRp0, List.append_nil] at hS0
      have hlen := congrArg List.length hS0
      rw [History.length_flatMap_toEvents] at hlen
      simp [History.complete] at hlen
      omega
    have hcount_p1 : (calls.filter fun c => decide (c.proc = p₁)).length = 1 := by
      obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, _, _, hEq, _⟩ := hlinv
      have hdec1 := Impl.objHistory_proc_decomp hpmtrv p₁
      rw [tosProjectConfig_proc, hp1_pend_v, hp1_done_v] at hdec1
      obtain ⟨cs1, hcs1, hlen1⟩ := hdec1
      have hRp1 : History.procSubhistory R p₁ = [] := by
        have hseq' := hwf' p₁
        rw [History.procSubhistory_append, hcs1] at hseq'
        exact History.isRespList_eq_nil_of_isSequential_even
          (History.isSequential_flatMap_toEvents cs1)
          (by rw [History.length_flatMap_toEvents]; omega)
          (fun e he => hR e (List.mem_filter.mp he).1) hseq'
      have hS1 := hEq p₁
      rw [hcalls, History.procSubhistory_flatMap_toEvents, History.procSubhistory_complete,
        History.procSubhistory_append, hcs1, hRp1, List.append_nil,
        History.complete_eq_self_of_isSequential_even (History.isSequential_flatMap_toEvents cs1)
          (by rw [History.length_flatMap_toEvents]; omega)] at hS1
      have hlen := congrArg List.length hS1
      rw [History.length_flatMap_toEvents, History.length_flatMap_toEvents, hlen1] at hlen
      omega
    have honly_01 : ∀ c ∈ calls, c.proc = p₀ ∨ c.proc = p₁ := by
      intro c hc
      by_contra hnot
      push Not at hnot
      have hnil_c : History.procSubhistory (I.objHistory Hv) c.proc = [] := by
        have hdec := Impl.objHistory_proc_decomp hpmtrv c.proc
        obtain ⟨_, hp_c, hc_c⟩ := hinvv.inv_other c.proc hnot.1 hnot.2
        rw [tosProjectConfig_proc, hp_c, hc_c] at hdec
        obtain ⟨cs, hcs, hlen⟩ := hdec
        cases cs with
        | nil => exact hcs
        | cons _ _ => simp at hlen
      have hS_nil := Impl.procSubhistory_eq_nil_of_isLinearizationOf hlinv hnil_c
      have hmem : Event.inv c.proc c.obj c.op ∈ History.procSubhistory (f Hv) c.proc := by
        refine List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩
        rw [hcalls, List.mem_flatMap]
        exact ⟨c, hc, by simp [OpCall.toEvents]⟩
      rw [hS_nil] at hmem; cases hmem
    have hlen2 : calls.length = 2 := by
      have hsplit : ∀ l : List (OpCall P (fun _ : Unit => ToSOp) (fun _ : Unit => ToSResp)),
          (∀ c ∈ l, c.proc = p₀ ∨ c.proc = p₁) →
          l.length = (l.filter fun c => decide (c.proc = p₀)).length +
            (l.filter fun c => decide (c.proc = p₁)).length := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a rest ih =>
          have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
          rcases hl a List.mem_cons_self with h0 | h1
          · simp [List.filter, h0, hne, ih']; omega
          · simp [List.filter, h1, hne.symm, ih']; omega
      rw [hsplit calls honly_01, hcount_p0, hcount_p1]
    rcases calls with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
    have hab_cases : (a.proc = p₀ ∧ b.proc = p₁) ∨ (a.proc = p₁ ∧ b.proc = p₀) := by
      rcases honly_01 a List.mem_cons_self with ha0 | ha1 <;>
        rcases honly_01 b (List.mem_cons_of_mem _ List.mem_cons_self) with hb0 | hb1
      · simp [List.filter, ha0, hb0] at hcount_p0
      · exact Or.inl ⟨ha0, hb1⟩
      · exact Or.inr ⟨ha1, hb0⟩
      · simp [List.filter, ha1, hb1, hne.symm] at hcount_p0
    have hp0_call : ∀ x ∈ [a, b], x.proc = p₀ → x.op = .test ∧ x.res = .testVal v := by
      intro x hx hxp0
      have hpre0 := Impl.procSubhistory_prefix_of_isLinearizationOf hlinv p₀
      rw [History.procSubhistory_complete, hp0_sub, hcalls,
        History.procSubhistory_flatMap_toEvents] at hpre0
      have hcomp_eq : History.complete
          ([.inv p₀ () .test, .resp p₀ () (.testVal v)] : SingleObjHist P ToSOp ToSResp) =
          [.inv p₀ () .test, .resp p₀ () (.testVal v)] := by simp [History.complete]
      rw [hcomp_eq] at hpre0
      obtain ⟨c0, rest0, hflt, _, hop, hres⟩ := extract_first_proc_call hpre0
      rcases hab_cases with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
      · have hx_eq : x = a := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · rw [List.mem_singleton.mp hx'] at hxp0; exact absurd (hxp0.symm.trans hb1) hne
        subst hx_eq
        have hflt' : [x] = c0 :: rest0 := by simpa [List.filter, ha0, hb1, hne.symm] using hflt
        injection hflt' with hca _
        exact hca ▸ ⟨hop, hres⟩
      · have hx_eq : x = b := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd (hxp0.symm.trans ha1) hne
          · exact List.mem_singleton.mp hx'
        subst hx_eq
        have hflt' : [x] = c0 :: rest0 := by simpa [List.filter, ha1, hb0, hne.symm] using hflt
        injection hflt' with hcb _
        exact hcb ▸ ⟨hop, hres⟩
    have hp1_call : ∀ x ∈ [a, b], x.proc = p₁ → x.op = .set := by
      intro x hx hxp1
      obtain ⟨H', ⟨R, hR, rfl, _⟩, _, _, hEq, _⟩ := hlinv
      have hmem_S : Event.inv p₁ () x.op ∈ History.procSubhistory (f Hv) p₁ := by
        refine List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩
        rw [hcalls, List.mem_flatMap]
        exact ⟨x, hx, by cases x.obj; simp [OpCall.toEvents, hxp1]⟩
      rw [← hEq p₁, History.procSubhistory_complete, History.procSubhistory_append] at hmem_S
      rcases List.mem_append.mp (History.mem_of_mem_complete hmem_S) with hm_H | hm_R
      · exact tos_p1_inv_eq_set hne hpmtrv _ (List.mem_filter.mp hm_H).1 _ rfl
      · have := hR _ (List.mem_filter.mp hm_R).1; simp at this
    obtain ⟨_, _, _, hMem, _, _⟩ := hlinv
    rw [hcalls, mem_tosSpec_flatMap_iff] at hMem
    refine ⟨a, b, hcalls, ?_, ?_⟩
    · intro hv0
      rcases hab_cases with ⟨ha0, _⟩ | ⟨ha1, hb0⟩
      · exact ha0
      · have ha_set := hp1_call a List.mem_cons_self ha1
        have hb_test := hp0_call b (List.mem_cons_of_mem _ List.mem_cons_self) hb0
        have hs1 := hMem 1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, List.any_cons, List.any_nil, Bool.or_false, hb_test.1, hb_test.2,
          ha_set, decide_true, hv0] at hs1
        cases hs1
    · intro hv1
      rcases hab_cases with ⟨ha0, _⟩ | ⟨ha1, _⟩
      · have ha_test := hp0_call a List.mem_cons_self ha0
        have hs0 := hMem 0 (by simp)
        simp only [List.getElem_cons_zero, List.take_zero, List.any_nil, ha_test.1, ha_test.2,
          hv1] at hs0
        cases hs0
      · exact ha1
  obtain ⟨a₀, b₀, hcs₀, hhead₀, _⟩ := hhead_info false xs₀ c₀ hmtr₀ ho₀
  obtain ⟨a₁, b₁, hcs₁, _, hhead₁⟩ := hhead_info true xs₁ c₁ hmtr₁ ho₁
  cases hfH : f H with
  | nil => exact hfH_ne hfH
  | cons ev rest =>
    rw [hfH, hcs₀] at hf_pre₀
    rw [hfH, hcs₁] at hf_pre₁
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append,
      List.nil_append] at hf_pre₀ hf_pre₁
    obtain ⟨t₀, ht₀⟩ := hf_pre₀
    obtain ⟨t₁, ht₁⟩ := hf_pre₁
    simp only [List.cons_append] at ht₀ ht₁
    injection ht₀ with hev₀ _
    injection ht₁ with hev₁ _
    have hp_eq : a₀.proc = a₁.proc := by
      have h := hev₀.symm.trans hev₁
      injection h
    exact hne ((hhead₀ rfl).symm.trans (hp_eq.trans (hhead₁ rfl)))

/-- **Claim `thm:ToSNoDeli`** (`main.tex:1098-1167`):
For any reachable bivalent configuration `c` and any step `e` applicable to `c`, the set
`D = e(C_{-e})` contains a bivalent configuration. -/
theorem claim_tos_no_deli [Fintype P] {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    (hlf : I.IsOneResilientLockFree (tosCanInvoke p₀ p₁))
    (hsl : IsStronglyLinearizableToS I p₀ p₁)
    {c : AsyncConfig P M (ToSWrapState S)} {e : AsyncStep P M}
    (hr : (tosAlg I p₀ p₁).Reachable c)
    (hbi : (tosAlg I p₀ p₁).IsBivalent (tosOutcome p₀) c)
    (he : AsyncSystem.Enabled e c) :
    ∃ E', (tosAlg I p₀ p₁).IsInD c e E' ∧ (tosAlg I p₀ p₁).IsBivalent (tosOutcome p₀) E' := by
  refine AsyncSystem.bivalent_in_D (fun hmtr h => tosOutcome_stable hmtr h)
    (fun d hd => obs_tos_not_both_valent hne hlf hsl.isLinearizableImpl hd)
    (fun d hd hdbi => claim_tos_bivalent_no_completed hne hsl hd hdbi)
    (fun d p hd => ?_) hr hbi he
  let ps : Finset P := Finset.univ.erase p
  have hcrash : (psᶜ : Set P).ncard ≤ 1 := by
    have hsub : (psᶜ : Set P) ⊆ {p} := fun x hx => by
      simp only [Set.mem_compl_iff, Finset.mem_coe, ps, Finset.mem_erase, Finset.mem_univ,
        and_true, not_not] at hx
      exact hx
    exact (Set.ncard_le_ncard hsub).trans (by simp)
  by_cases hp0 : p = p₀
  · have hp1_in : p₁ ∈ ps := Finset.mem_erase.mpr ⟨hp0 ▸ hne.symm, Finset.mem_univ p₁⟩
    obtain ⟨xs, E, hps, hmtr, hcomp⟩ := tos_fair_completes_op hne hlf hd hp1_in (Or.inr rfl) hcrash
    exact ⟨xs, E, fun s hs => (Finset.mem_erase.mp (hps s hs)).1, hmtr, hcomp⟩
  · have hp0_in : p₀ ∈ ps := Finset.mem_erase.mpr ⟨Ne.symm hp0, Finset.mem_univ p₀⟩
    obtain ⟨xs, E, hps, hmtr, hcomp⟩ := tos_fair_completes_op hne hlf hd hp0_in (Or.inl rfl) hcrash
    exact ⟨xs, E, fun s hs => (Finset.mem_erase.mp (hps s hs)).1, hmtr, hcomp⟩

/-- **Theorem `thm:ToS`** (`main.tex:925-1196`, general process type `P` with distinct `p₀ ≠ p₁`):
There is no 1-resilient lock-free strongly linearizable implementation of the Test-or-Set object
in an asynchronous message-passing system with distinct processes `p₀ ≠ p₁`. -/
theorem no_oneResilient_lockFree_stronglyLinearizable_tos [Fintype P]
    {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁) :
    ¬ (I.IsOneResilientLockFree (tosCanInvoke p₀ p₁) ∧ IsStronglyLinearizableToS I p₀ p₁) := by
  rintro ⟨hlf, hsl⟩
  have _ : Nonempty P := ⟨p₀⟩
  have hinit_bi := claim_tos_init_bivalent hne hlf hsl.isLinearizableImpl
  have hstep_bi : ∀ c e, (tosAlg I p₀ p₁).Reachable c →
      (tosAlg I p₀ p₁).IsBivalent (tosOutcome p₀) c → AsyncSystem.Enabled e c →
      ∃ xs c', (tosAlg I p₀ p₁).lts.MTr c xs c' ∧ e ∈ xs ∧
        (tosAlg I p₀ p₁).IsBivalent (tosOutcome p₀) c' := by
    intro c e hr hbi he
    obtain ⟨E', ⟨E, ⟨pre, _, hpre⟩, htr_e⟩, hbi'⟩ := claim_tos_no_deli hne hlf hsl hr hbi he
    exact ⟨pre ++ [e], E', LTS.MTr.stepR _ hpre htr_e,
      List.mem_append_right _ List.mem_cons_self, hbi'⟩
  obtain ⟨ss, xs, h0, homega, hcorr, hrel, hall_bi⟩ :=
    (tosAlg I p₀ p₁).exists_fair_bivalent_exec (tosOutcome p₀) hinit_bi hstep_bi
  have hno_comp : ∀ k, ¬ tosCompleted (ss k) := fun k => by
    have hm := homega.extract_mTr (Nat.zero_le k); rw [h0] at hm
    exact claim_tos_bivalent_no_completed hne hsl ⟨_, hm⟩ (hall_bi k)
  obtain ⟨t₁, _, ht₁⟩ := hcorr p₀ 0
  have hr_t1 : (tosAlg I p₀ p₁).Reachable (ss (t₁ + 1)) := by
    have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1)); rw [h0] at hm; exact ⟨_, hm⟩
  have hpend_p0 : ((tosProjectConfig (ss (t₁ + 1))).proc p₀).pending.isSome = true := by
    have hcomp0 : ((ss (t₁ + 1)).proc p₀).ist.completed = 0 := by
      have h0le : Impl.totalCompleted (tosProjectConfig (ss (t₁ + 1))) = 0 :=
        Nat.eq_zero_of_not_pos (hno_comp (t₁ + 1))
      have hle := Finset.single_le_sum (f := fun p => ((ss (t₁ + 1)).proc p).ist.completed)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₀)
      have hle' : ((ss (t₁ + 1)).proc p₀).ist.completed ≤
          Impl.totalCompleted (tosProjectConfig (ss (t₁ + 1))) := hle
      omega
    have hinv_ne : ((ss (t₁ + 1)).proc p₀).ist.invoked ≠ [] := by
      have h := tos_invoked_ne_nil_after_step hne (homega t₁) (Or.inl ht₁)
      rwa [ht₁] at h
    rcases (tosInv_of_reachable hne hr_t1).inv_p₀ with
      ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc1, _⟩
    · exact absurd hi hinv_ne
    · simp [hp]
    · omega
  have hcrash : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1 := by
    have hempty : {p : P | ¬ AsyncCorrect p xs} = ∅ := by ext p; simp [hcorr p]
    simp [hempty]
  obtain ⟨k, hk⟩ := tos_suffix_inc_completed hne hlf hr_t1 homega hrel hcrash (hcorr p₀) hpend_p0
  exact hno_comp (t₁ + 1 + k) (lt_of_le_of_lt (Nat.zero_le _) hk)

/-- **Theorem `thm:ToS`** (`main.tex:925-930`, `Fin n` specialization for all `n ≥ 2`). -/
theorem no_oneResilient_lockFree_stronglyLinearizable_tos_fin {n : ℕ} (hn : 2 ≤ n)
    (I : Impl (Fin n) M S ToSOp ToSResp) :
    ¬ (I.IsOneResilientLockFree (tosCanInvoke ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
      IsStronglyLinearizableToS I ⟨0, by omega⟩ ⟨1, by omega⟩) :=
  no_oneResilient_lockFree_stronglyLinearizable_tos (I := I) (by simp)

end ToSProof

end Papers.arxiv_2108_01651
