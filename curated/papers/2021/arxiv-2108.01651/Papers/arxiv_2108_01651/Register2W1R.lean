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

public import Papers.arxiv_2108_01651.Register2W1RHist
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Impossibility of 1-Resilient Lock-Free Write Strongly-Linearizable 2W1R Registers

Formalizes Theorem 2 (`thm:2W1R`) and all supporting observations, claims, and subclaims in
Section 3.2 of Chan, Hadzilacos, Hu, and Toueg (`arXiv:2108.01651`):
* Observations `obs:Val`, `obs:BoV`, `obs:BiV`;
* Claims `thm:2W1RInit`, `thm:2W1RCompleteMeansUni`, Subclaim `scm:Hv`, Claim `thm:2W1RNoDeli`;
* Theorem `thm:2W1R`: for all `n ≥ 2`, there is no 1-resilient lock-free write strongly-linearizable
  implementation of a 2W1R register in an asynchronous message-passing system of `n` processes.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

section Reg2W1RProof

variable {P M S : Type*} [DecidableEq P] [DecidableEq M]

/-- **Observation `obs:Val`** (`main.tex:1303-1311`):
If the `read` operation has returned some value `v ∈ {0, 1}` in a reachable configuration `c`,
then `c` is `v`-valent. -/
theorem obs_reg2w1r_val {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {v : Bool}
    (hout : reg2w1rOutcome p₀ c = some v) :
    (reg2w1rAlg I p₀ p₁).IsValent (reg2w1rOutcome p₀) c v :=
  AsyncSystem.isValent_of_outcome_stable (fun hmtr h => reg2w1rOutcome_stable hmtr h) hout

omit [DecidableEq P] [DecidableEq M] in
private lemma reg2w1r_totalCompleted_eq [Fintype P] {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} (hinv : Reg2W1RInv p₀ p₁ c) :
    Impl.totalCompleted (reg2w1rProjectConfig c) =
      (c.proc p₀).ist.completed + (c.proc p₁).ist.completed := by
  classical
  rw [Impl.totalCompleted_eq_sum]
  simp only [reg2w1rProjectConfig_proc]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p₁⟩)]
  have hzero : ∑ q ∈ (Finset.univ.erase p₀).erase p₁, (c.proc q).ist.completed = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq1 := (Finset.mem_erase.mp hq).1
    have hq0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    exact (hinv.inv_other q hq0 hq1).2.2
  omega

omit [DecidableEq P] [DecidableEq M] in
private lemma reg2w1r_totalCompleted_le_three [Fintype P] {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} (hinv : Reg2W1RInv p₀ p₁ c) :
    Impl.totalCompleted (reg2w1rProjectConfig c) ≤ 3 := by
  rw [reg2w1r_totalCompleted_eq hne hinv]
  have hp0 : (c.proc p₀).ist.completed ≤ 2 := by
    rcases hinv.inv_p₀ with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
      ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
  have hp1 : (c.proc p₁).ist.completed ≤ 1 := by
    rcases hinv.inv_p₁ with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
  omega

private lemma reg2w1r_fair_completes_op [Fintype P] {I : Impl P M S (RegOp Bool) (RegResp Bool)}
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (reg2w1rCanInvoke p₀ p₁))
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {ps : Finset P} {q : P}
    (hr : (reg2w1rAlg I p₀ p₁).Reachable c) (hq_mem : q ∈ ps) (hq_client : q = p₀ ∨ q = p₁)
    (hcrash : (psᶜ : Set P).ncard ≤ 1) :
    ∃ xs c', (∀ e ∈ xs, e.proc ∈ ps) ∧ (reg2w1rAlg I p₀ p₁).lts.MTr c xs c' ∧
      reg2w1rCompleted c' := by
  obtain ⟨ss, xs, h0, homega, hps, hcorr, hrel⟩ :=
    (reg2w1rAlg I p₀ p₁).exists_fair_exec_on ⟨q, hq_mem⟩ c
  obtain ⟨t₁, _, ht₁⟩ := hcorr q hq_mem 0
  have hr_t1 : (reg2w1rAlg I p₀ p₁).Reachable (ss (t₁ + 1)) := by
    have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1)); rw [h0] at hm; exact hr.trans ⟨_, hm⟩
  by_cases hcomp1 : reg2w1rCompleted (ss (t₁ + 1))
  · have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1)); rw [h0] at hm
    refine ⟨xs.extract 0 (t₁ + 1), ss (t₁ + 1), ?_, hm, hcomp1⟩
    intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [ωSequence.get_extract (by rw [ωSequence.length_extract] at hj; omega)]
    exact hps _
  · have hinv_t1 := reg2w1rInv_of_reachable hne hr_t1
    have hcomp_q0 : ((ss (t₁ + 1)).proc q).ist.completed = 0 := by
      have h0le : Impl.totalCompleted (reg2w1rProjectConfig (ss (t₁ + 1))) = 0 :=
        Nat.eq_zero_of_not_pos hcomp1
      have hle := Finset.single_le_sum (f := fun p => ((ss (t₁ + 1)).proc p).ist.completed)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      have hle' : ((ss (t₁ + 1)).proc q).ist.completed ≤
          Impl.totalCompleted (reg2w1rProjectConfig (ss (t₁ + 1))) := hle
      omega
    have hinv_ne : ((ss (t₁ + 1)).proc q).ist.invoked ≠ [] := by
      have h := reg2w1r_invoked_ne_nil_after_step hne (homega t₁) (ht₁ ▸ hq_client)
      rwa [ht₁] at h
    have hpend_q : ((reg2w1rProjectConfig (ss (t₁ + 1))).proc q).pending.isSome = true := by
      rcases hq_client with rfl | rfl
      · rcases hinv_t1.inv_p₀ with ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc1, _⟩ |
          ⟨_, _, hc1, _⟩ | ⟨_, _, hc2, _⟩
        · exact absurd hi hinv_ne
        · simp [hp]
        · omega
        · omega
        · omega
      · rcases hinv_t1.inv_p₁ with ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc1, _⟩
        · exact absurd hi hinv_ne
        · simp [hp]
        · omega
    have hcrash_xs : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1 := by
      have hsub : {p : P | ¬ AsyncCorrect p xs} ⊆ (psᶜ : Set P) := fun p hp hpin =>
        hp (hcorr p hpin)
      exact (Set.ncard_le_ncard hsub).trans hcrash
    obtain ⟨k, hk⟩ := reg2w1r_suffix_inc_completed hne hlf hr_t1 homega hrel hcrash_xs
      (hcorr q hq_mem) hpend_q
    have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1 + k)); rw [h0] at hm
    refine ⟨xs.extract 0 (t₁ + 1 + k), ss (t₁ + 1 + k), ?_, hm, lt_of_le_of_lt (Nat.zero_le _) hk⟩
    intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [ωSequence.get_extract (by rw [ωSequence.length_extract] at hj; omega)]
    exact hps _

private lemma reg2w1r_eventually_read_completes [Fintype P]
    {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    (hlf : I.IsOneResilientLockFree (reg2w1rCanInvoke p₀ p₁))
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (hr : (reg2w1rAlg I p₀ p₁).Reachable c) :
    ∃ xs c', (reg2w1rAlg I p₀ p₁).lts.MTr c xs c' ∧ (c'.proc p₀).ist.completed = 2 := by
  obtain ⟨ss, xs, h0, homega, _, hcorr, hrel⟩ :=
    (reg2w1rAlg I p₀ p₁).exists_fair_exec_on (Finset.univ_nonempty_iff.mpr ⟨p₀⟩) c
  have hr_at : ∀ k, (reg2w1rAlg I p₀ p₁).Reachable (ss k) := fun k => by
    have hm := homega.extract_mTr (Nat.zero_le k); rw [h0] at hm; exact hr.trans ⟨_, hm⟩
  have hcrash_xs : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1 := by
    have hempty : {p : P | ¬ AsyncCorrect p xs} = ∅ := by
      ext p; simp [hcorr p (Finset.mem_univ p)]
    simp [hempty]
  have hnot_forever_pend : ∀ (q : P) (t₀ : ℕ),
      ∃ t ≥ t₀, ((ss t).proc q).ist.pending = none := by
    intro q t₀
    by_contra hall
    push Not at hall
    have hpend : ∀ t ≥ t₀, ((reg2w1rProjectConfig (ss t)).proc q).pending.isSome = true := by
      intro t ht
      exact Option.isSome_iff_ne_none.mpr (hall t ht)
    obtain ⟨k₁, h1⟩ := reg2w1r_suffix_inc_completed hne hlf (hr_at t₀) homega hrel hcrash_xs
      (hcorr q (Finset.mem_univ q)) (hpend t₀ le_rfl)
    obtain ⟨k₂, h2⟩ := reg2w1r_suffix_inc_completed hne hlf (hr_at (t₀ + k₁)) homega hrel hcrash_xs
      (hcorr q (Finset.mem_univ q)) (hpend (t₀ + k₁) (by omega))
    obtain ⟨k₃, h3⟩ := reg2w1r_suffix_inc_completed hne hlf (hr_at (t₀ + k₁ + k₂)) homega hrel
      hcrash_xs (hcorr q (Finset.mem_univ q)) (hpend (t₀ + k₁ + k₂) (by omega))
    obtain ⟨k₄, h4⟩ := reg2w1r_suffix_inc_completed hne hlf (hr_at (t₀ + k₁ + k₂ + k₃)) homega hrel
      hcrash_xs (hcorr q (Finset.mem_univ q)) (hpend (t₀ + k₁ + k₂ + k₃) (by omega))
    have hb := reg2w1r_totalCompleted_le_three hne
      (reg2w1rInv_of_reachable hne (hr_at (t₀ + k₁ + k₂ + k₃ + k₄)))
    omega
  -- Stage 1: `p₁` completes `write true` and sends `"OK"`.
  obtain ⟨s₁, _, hs₁⟩ := hcorr p₁ (Finset.mem_univ p₁) 0
  have hp1_inv_ne : ((ss (s₁ + 1)).proc p₁).ist.invoked ≠ [] := by
    have h := reg2w1r_invoked_ne_nil_after_step hne (homega s₁) (Or.inr hs₁)
    rwa [hs₁] at h
  obtain ⟨t₁, ht₁_ge, hp1_pend⟩ := hnot_forever_pend p₁ (s₁ + 1)
  have hp1_sent : ((ss t₁).proc p₁).sentOK = true := by
    have hne_t1 := reg2w1r_invoked_ne_nil_stable (homega.extract_mTr ht₁_ge) hp1_inv_ne
    rcases (reg2w1rInv_of_reachable hne (hr_at t₁)).inv_p₁ with
      ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, _, hs⟩
    · exact absurd hi hne_t1
    · rw [hp1_pend] at hp; cases hp
    · exact hs
  -- Stage 2: `p₀` receives `"OK"` (`gotOK = true`).
  have hex_ok : ∃ t_ok, ((ss t_ok).proc p₀).gotOK = true := by
    rcases (reg2w1rInv_of_reachable hne (hr_at t₁)).inv_sent hp1_sent with hg | hmsg
    · exact ⟨t₁, hg⟩
    · obtain ⟨j, _, hj⟩ := hrel ⟨p₀, .inr ()⟩ t₁ hmsg (hcorr p₀ (Finset.mem_univ p₀))
      exact ⟨j + 1, reg2w1r_gotOK_after_recv_ok (hj ▸ homega j)⟩
  obtain ⟨t_ok, hgot_ok⟩ := hex_ok
  -- Stage 3: `p₀` completes `write false` (`1 ≤ completed`).
  obtain ⟨s₀, _, hs₀⟩ := hcorr p₀ (Finset.mem_univ p₀) 0
  have hp0_inv_ne : ((ss (s₀ + 1)).proc p₀).ist.invoked ≠ [] := by
    have h := reg2w1r_invoked_ne_nil_after_step hne (homega s₀) (Or.inl hs₀)
    rwa [hs₀] at h
  obtain ⟨t₂, ht₂_ge, hp0_pend⟩ := hnot_forever_pend p₀ (s₀ + 1)
  have hp0_comp1 : 1 ≤ ((ss t₂).proc p₀).ist.completed := by
    have hne_t2 := reg2w1r_invoked_ne_nil_stable (homega.extract_mTr ht₂_ge) hp0_inv_ne
    rcases (reg2w1rInv_of_reachable hne (hr_at t₂)).inv_p₀ with
      ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc, _⟩
    · exact absurd hi hne_t2
    · rw [hp0_pend] at hp; cases hp
    · omega
    · rw [hp0_pend] at hp; cases hp
    · omega
  -- Stage 4: once both `gotOK = true` and `1 ≤ completed`, `p₀` invokes and completes `read`.
  let t₃ := max t_ok t₂
  obtain ⟨s_r, hs_r_ge, hs_r_p⟩ := hcorr p₀ (Finset.mem_univ p₀) t₃
  have hgot_sr : ((ss s_r).proc p₀).gotOK = true :=
    reg2w1rGotOK_stable (homega.extract_mTr (le_trans (le_max_left _ _) hs_r_ge)) hgot_ok
  have hcomp_sr : 1 ≤ ((ss s_r).proc p₀).ist.completed := by
    have hle := impl_mTr_completed_le (reg2w1rProjectHist_mTr hne
      (reg2w1rInv_of_reachable hne (hr_at t₂))
      (homega.extract_mTr (le_trans (le_max_right _ _) hs_r_ge))) p₀
    simp only [reg2w1rProjectConfig_proc] at hle
    omega
  have hex_read_inv : ∃ t_r, ((ss t_r).proc p₀).ist.invoked = [.write false, .read] := by
    rcases (reg2w1rInv_of_reachable hne (hr_at s_r)).inv_p₀ with
      ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨hi, hp, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
    · omega
    · omega
    · exact ⟨s_r + 1, reg2w1r_invokes_read_of_gotOK (homega s_r) hs_r_p hi hp hgot_sr⟩
    · exact ⟨s_r, hi⟩
    · exact ⟨s_r, hi⟩
  obtain ⟨t_r, hread_inv⟩ := hex_read_inv
  obtain ⟨t_fin, ht_fin_ge, hp0_fin_pend⟩ := hnot_forever_pend p₀ t_r
  have hread_fin := reg2w1r_read_invoked_stable hne (reg2w1rInv_of_reachable hne (hr_at t_r))
    (homega.extract_mTr ht_fin_ge) hread_inv
  have hcomp_fin : ((ss t_fin).proc p₀).ist.completed = 2 := by
    rcases (reg2w1rInv_of_reachable hne (hr_at t_fin)).inv_p₀ with
      ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc, _⟩
    · rw [hread_fin] at hi; cases hi
    · rw [hread_fin] at hi; cases hi
    · rw [hread_fin] at hi; cases hi
    · rw [hp0_fin_pend] at hp; cases hp
    · exact hc
  have hm := homega.extract_mTr (Nat.zero_le t_fin); rw [h0] at hm
  exact ⟨xs.extract 0 t_fin, ss t_fin, hm, hcomp_fin⟩

/-- **Observation `obs:BoV`** (`main.tex:1314-1334`):
A reachable configuration `c` cannot be both `0`-valent and `1`-valent. -/
theorem obs_reg2w1r_not_both_valent [Fintype P] {I : Impl P M S (RegOp Bool) (RegResp Bool)}
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (reg2w1rCanInvoke p₀ p₁))
    (hlin : I.IsLinearizableImpl (reg2w1rCanInvoke p₀ p₁) (regSpec P Bool false))
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} (hr : (reg2w1rAlg I p₀ p₁).Reachable c) :
    ¬ ((reg2w1rAlg I p₀ p₁).IsValent (reg2w1rOutcome p₀) c false ∧
      (reg2w1rAlg I p₀ p₁).IsValent (reg2w1rOutcome p₀) c true) := by
  obtain ⟨xs, c', hmtr, hcomp⟩ := reg2w1r_eventually_read_completes hne hlf hr
  obtain ⟨v, hv⟩ := reg2w1rOutcome_isSome_of_completed hne hlin (hr.trans ⟨xs, hmtr⟩) hcomp
  exact AsyncSystem.not_both_valent_of_exists_outcome ⟨xs, c', v, hmtr, hv⟩

/-- **Observation `obs:BiV`** (`main.tex:1337-1350`):
If `c` is a reachable bivalent configuration, then for each `v ∈ {0, 1}` there exists a finite
history `H_v` such that `H_v(c)` is `v`-valent. -/
theorem obs_reg2w1r_bivalent_reaches_valent {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (hbi : (reg2w1rAlg I p₀ p₁).IsBivalent (reg2w1rOutcome p₀) c) (v : Bool) :
    ∃ xs c', (reg2w1rAlg I p₀ p₁).lts.MTr c xs c' ∧
      (reg2w1rAlg I p₀ p₁).IsValent (reg2w1rOutcome p₀) c' v :=
  AsyncSystem.bivalent_reaches_valent (fun hmtr h => reg2w1rOutcome_stable hmtr h) hbi v

/-- **Subclaim `scm:Hv`** (`main.tex:1403-1423`):
In any reachable execution `xs` of Algorithm `A` in which `p₀`'s `read` operation returns `v`,
every linearization `f H` places both writes before the read, with `write (!v)` occurring before
`write v`. -/
theorem subclaim_reg2w1r_write_order {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁)
    {f : List (ImplAction P M (RegOp Bool)) → SingleObjHist P (RegOp Bool) (RegResp Bool)}
    (hflin : I.IsLinearizationFn (reg2w1rCanInvoke p₀ p₁) (regSpec P Bool false) f)
    {xs : List (AsyncStep P (M ⊕ Unit))} {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {v : Bool}
    (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr (reg2w1rAlg I p₀ p₁).initConfig xs c)
    (hout : reg2w1rOutcome p₀ c = some v) :
    let H := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig xs
    ∃ a b d : OpCall P (fun _ : Unit => RegOp Bool) (fun _ : Unit => RegResp Bool),
      f H = [a, b, d].flatMap OpCall.toEvents ∧
      writeSubhistory (f H) = [a, b].flatMap OpCall.toEvents ∧
      a.op = .write (!v) ∧ b.op = .write v ∧ d.proc = p₀ ∧ d.op = .read ∧ d.res = .readVal v ∧
      (v = false → a.proc = p₁ ∧ b.proc = p₀) ∧
      (v = true → a.proc = p₀ ∧ b.proc = p₁) := by
  dsimp only
  set H := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig xs
  have hinv := reg2w1rInv_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr
  have hpmtr : (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr I.initConfig H (reg2w1rProjectConfig c) := by
    rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr
  have hp0_resp : (c.proc p₀).readResp = some (.readVal v) :=
    reg2w1rOutcome_eq_some_iff.mp hout
  have hp0_inv : (c.proc p₀).ist.invoked = [.write false, .read] := by
    rcases hinv.inv_p₀ with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ |
      ⟨_, _, _, hr⟩ | ⟨hi, _, _, _⟩
    · rw [hp0_resp] at hr; cases hr
    · rw [hp0_resp] at hr; cases hr
    · rw [hp0_resp] at hr; cases hr
    · rw [hp0_resp] at hr; cases hr
    · exact hi
  have hfacts := reg2w1r_history_facts hne hmtr
  obtain ⟨r₀, hp0_sub⟩ := hfacts.2.2.2.2.1 (.readVal v) hp0_resp
  obtain ⟨hprec_00_01, hprec_10_01⟩ := hfacts.2.2.2.2.2.2.2.2 hp0_inv
  have hp1_sub : ∃ r₁, History.procSubhistory (I.objHistory H) p₁ =
      [.inv p₁ () (.write true), .resp p₁ () r₁] := by
    obtain ⟨r1_pos, _, hr1_pos, _, _⟩ := hprec_10_01
    change History.nthProcPos p₁ (I.objHistory H) 1 = some r1_pos at hr1_pos
    have hlen1 : 1 < (History.procSubhistory (I.objHistory H) p₁).length :=
      (History.nthProcPos_isSome_iff p₁ (I.objHistory H) 1).mp (by rw [hr1_pos]; rfl)
    rcases hinv.inv_p₁ with ⟨hi, _, _, _⟩ | ⟨hi, hp, _, _⟩ | ⟨hi, hp, _, _⟩
    · rw [hfacts.2.2.2.2.2.1 hi] at hlen1; simp at hlen1
    · rw [hfacts.2.2.2.2.2.2.1 hi hp] at hlen1; simp at hlen1
    · exact hfacts.2.2.2.2.2.2.2.1 hi hp
  obtain ⟨r₁, hp1_sub⟩ := hp1_sub
  have hlin := hflin H ⟨reg2w1rProjectConfig c, hpmtr⟩
  obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, hSeq, hMem, hEq, hPrec⟩ := hlin
  obtain ⟨calls, hcalls⟩ := Impl.exists_calls_of_isLinearizationOf
    ⟨I.objHistory H ++ R, ⟨R, hR, rfl, hwf'⟩, hSeq, hMem, hEq, hPrec⟩
  have hRp0 : History.procSubhistory R p₀ = [] := by
    have hseq' := hwf' p₀
    rw [History.procSubhistory_append, hp0_sub] at hseq'
    exact History.isRespList_eq_nil_of_isSequential_even
      (History.isSequential_flatMap_toEvents
        [⟨p₀, (), .write false, r₀⟩, ⟨p₀, (), .read, .readVal v⟩])
      (by simp [OpCall.toEvents]) (fun e he => hR e (List.mem_filter.mp he).1) hseq'
  have hRp1 : History.procSubhistory R p₁ = [] := by
    have hseq' := hwf' p₁
    rw [History.procSubhistory_append, hp1_sub] at hseq'
    exact History.isRespList_eq_nil_of_isSequential_even
      (History.isSequential_flatMap_toEvents [⟨p₁, (), .write true, r₁⟩])
      (by simp [OpCall.toEvents]) (fun e he => hR e (List.mem_filter.mp he).1) hseq'
  have hflt0_ev : (calls.filter fun x => decide (x.proc = p₀)).flatMap OpCall.toEvents =
      [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read, .resp p₀ () (.readVal v)] := by
    have hS0 := hEq p₀
    rw [hcalls, History.procSubhistory_flatMap_toEvents, History.procSubhistory_complete,
      History.procSubhistory_append, hp0_sub, hRp0, List.append_nil] at hS0
    simpa [History.complete] using hS0.symm
  have hflt1_ev : (calls.filter fun x => decide (x.proc = p₁)).flatMap OpCall.toEvents =
      [.inv p₁ () (.write true), .resp p₁ () r₁] := by
    have hS1 := hEq p₁
    rw [hcalls, History.procSubhistory_flatMap_toEvents, History.procSubhistory_complete,
      History.procSubhistory_append, hp1_sub, hRp1, List.append_nil] at hS1
    simpa [History.complete] using hS1.symm
  have hcount_p0 : (calls.filter fun x => decide (x.proc = p₀)).length = 2 := by
    have hlen := congrArg List.length hflt0_ev
    rw [History.length_flatMap_toEvents] at hlen; simp at hlen; omega
  have hcount_p1 : (calls.filter fun x => decide (x.proc = p₁)).length = 1 := by
    have hlen := congrArg List.length hflt1_ev
    rw [History.length_flatMap_toEvents] at hlen; simp at hlen; omega
  have honly_01 : ∀ x ∈ calls, x.proc = p₀ ∨ x.proc = p₁ := by
    intro x hx
    by_contra hnot
    push Not at hnot
    have hnil_x : History.procSubhistory (I.objHistory H) x.proc = [] := by
      have hdec := Impl.objHistory_proc_decomp hpmtr x.proc
      obtain ⟨_, hp_x, hc_x⟩ := hinv.inv_other x.proc hnot.1 hnot.2
      rw [reg2w1rProjectConfig_proc, hp_x, hc_x] at hdec
      obtain ⟨cs, hcs, hlen⟩ := hdec
      cases cs with
      | nil => exact hcs
      | cons _ _ => simp at hlen
    have hS_nil := Impl.procSubhistory_eq_nil_of_isLinearizationOf
      ⟨I.objHistory H ++ R, ⟨R, hR, rfl, hwf'⟩, hSeq, hMem, hEq, hPrec⟩ hnil_x
    have hmem : Event.inv x.proc x.obj x.op ∈ History.procSubhistory (f H) x.proc := by
      refine List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩
      rw [hcalls, List.mem_flatMap]
      exact ⟨x, hx, by simp [OpCall.toEvents]⟩
    rw [hS_nil] at hmem; cases hmem
  have hlen3 : calls.length = 3 := by
    have hsplit : ∀ l : List (OpCall P (fun _ : Unit => RegOp Bool) (fun _ : Unit => RegResp Bool)),
        (∀ x ∈ l, x.proc = p₀ ∨ x.proc = p₁) →
        l.length = (l.filter fun x => decide (x.proc = p₀)).length +
          (l.filter fun x => decide (x.proc = p₁)).length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        rcases hl hd List.mem_cons_self with h0 | h1
        · simp [List.filter, h0, hne, ih']; omega
        · simp [List.filter, h1, hne.symm, ih']; omega
    rw [hsplit calls honly_01, hcount_p0, hcount_p1]
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d, calls = [a, b, d] := by
    rcases calls with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩
    · simp at hlen3
    · simp at hlen3
    · simp at hlen3
    · exact ⟨a, b, d, rfl⟩
    · simp at hlen3
  have hprec_append_R : ∀ u w : OpId P,
      History.prec (I.objHistory H) u w → History.prec (I.objHistory H ++ R) u w := by
    intro u w ⟨r, i, hr, hi, hlt⟩
    dsimp only [History.respPos, History.invPos] at hr hi
    have hlr := (History.nthProcPos_isSome_iff u.proc (I.objHistory H) (2 * u.idx + 1)).mp
      (by rw [hr]; rfl)
    have hli := (History.nthProcPos_isSome_iff w.proc (I.objHistory H) (2 * w.idx)).mp
      (by rw [hi]; rfl)
    exact ⟨r, i, (History.nthProcPos_append_left R hlr).trans hr,
      (History.nthProcPos_append_left R hli).trans hi, hlt⟩
  have hcomp_H'_00 : History.IsCompletedOp (I.objHistory H ++ R) ⟨p₀, 0⟩ := by
    rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, hp0_sub]; simp
  have hcomp_H'_01 : History.IsCompletedOp (I.objHistory H ++ R) ⟨p₀, 1⟩ := by
    rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, hp0_sub]; simp
  have hcomp_H'_10 : History.IsCompletedOp (I.objHistory H ++ R) ⟨p₁, 0⟩ := by
    rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, hp1_sub]; simp
  have hprecS_10_01 : History.prec ([a, b, d].flatMap OpCall.toEvents) ⟨p₁, 0⟩ ⟨p₀, 1⟩ := by
    rw [← hcalls]
    exact hPrec ⟨p₁, 0⟩ ⟨p₀, 1⟩ hcomp_H'_10 hcomp_H'_01 (hprec_append_R _ _ hprec_10_01)
  have hp_cases :
      (a.proc = p₀ ∧ b.proc = p₁ ∧ d.proc = p₀) ∨
      (a.proc = p₁ ∧ b.proc = p₀ ∧ d.proc = p₀) := by
    rcases honly_01 a List.mem_cons_self with ha | ha <;>
      rcases honly_01 b (List.mem_cons_of_mem _ List.mem_cons_self) with hb | hb <;>
      rcases honly_01 d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        with hd | hd
    · simp [List.filter, ha, hb, hd] at hcount_p0
    · exfalso
      have h10 : opIdAt [a, b, d] 2 (by simp) = ⟨p₁, 0⟩ := by
        simp [opIdAt, countProcCalls, ha, hb, hd, hne]
      have h01 : opIdAt [a, b, d] 1 (by simp) = ⟨p₀, 1⟩ := by
        simp [opIdAt, countProcCalls, ha, hb]
      rw [← h10, ← h01, prec_flatMap_toEvents_opIdAt_iff] at hprecS_10_01
      omega
    · exact Or.inl ⟨ha, hb, hd⟩
    · simp [List.filter, ha, hb, hd, hne.symm] at hcount_p0
    · exact Or.inr ⟨ha, hb, hd⟩
    · simp [List.filter, ha, hb, hd, hne.symm] at hcount_p0
    · simp [List.filter, ha, hb, hd, hne.symm] at hcount_p0
    · simp [List.filter, ha, hb, hd, hne.symm] at hcount_p0
  rw [hcalls, mem_regSpec_flatMap_iff] at hMem
  rcases hp_cases with ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩
  · have hflt0' : ([a, d] : List _).flatMap OpCall.toEvents =
        [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read,
          .resp p₀ () (.readVal v)] := by
      simpa [List.filter, ha, hb, hd, hne.symm] using hflt0_ev
    have hflt1' : ([b] : List _).flatMap OpCall.toEvents =
        [.inv p₁ () (.write true), .resp p₁ () r₁] := by
      simpa [List.filter, ha, hb, hd, hne] using hflt1_ev
    simp only [List.flatMap_cons, List.flatMap_nil, OpCall.toEvents, List.cons_append,
      List.nil_append] at hflt0' hflt1'
    injection hflt0' with ha_inv hrest0
    injection hrest0 with _ hrest1
    injection hrest1 with hd_inv hrest2
    injection hrest2 with hd_resp _
    injection hflt1' with hb_inv _
    injection ha_inv with _ _ ha_op
    injection hd_inv with _ _ hd_op
    injection hd_resp with _ _ hd_res
    injection hb_inv with _ _ hb_op
    have ha_ack : a.res = .writeAck := by
      have hm := hMem 0 (by simp); simpa [ha_op] using hm
    have hb_ack : b.res = .writeAck := by
      have hm := hMem 1 (by simp); simpa [hb_op] using hm
    have hv_true : v = true := by
      have hm := hMem 2 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, hd_op, hd_res, regValAfter_cons, regValAfter_nil, hb_op,
        regStep_write] at hm
      injection hm
    have hwsub : writeSubhistory (f H) = [a, b].flatMap OpCall.toEvents := by
      rw [hcalls]
      simp only [List.flatMap_cons, List.flatMap_nil, OpCall.toEvents, List.cons_append,
        List.nil_append, ha_op, ha_ack, hb_op, hb_ack, hd_op, hd_res]
      rfl
    refine ⟨a, b, d, hcalls, hwsub, ?_, ?_, hd, hd_op, hd_res,
      fun hv0 => absurd (hv0.symm.trans hv_true) Bool.false_ne_true, fun _ => ⟨ha, hb⟩⟩
    · rw [hv_true]; exact ha_op
    · rw [hv_true]; exact hb_op
  · have hflt0' : ([b, d] : List _).flatMap OpCall.toEvents =
        [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read,
          .resp p₀ () (.readVal v)] := by
      simpa [List.filter, ha, hb, hd, hne.symm] using hflt0_ev
    have hflt1' : ([a] : List _).flatMap OpCall.toEvents =
        [.inv p₁ () (.write true), .resp p₁ () r₁] := by
      simpa [List.filter, ha, hb, hd, hne] using hflt1_ev
    simp only [List.flatMap_cons, List.flatMap_nil, OpCall.toEvents, List.cons_append,
      List.nil_append] at hflt0' hflt1'
    injection hflt0' with hb_inv hrest0
    injection hrest0 with _ hrest1
    injection hrest1 with hd_inv hrest2
    injection hrest2 with hd_resp _
    injection hflt1' with ha_inv _
    injection hb_inv with _ _ hb_op
    injection hd_inv with _ _ hd_op
    injection hd_resp with _ _ hd_res
    injection ha_inv with _ _ ha_op
    have ha_ack : a.res = .writeAck := by
      have hm := hMem 0 (by simp); simpa [ha_op] using hm
    have hb_ack : b.res = .writeAck := by
      have hm := hMem 1 (by simp); simpa [hb_op] using hm
    have hv_false : v = false := by
      have hm := hMem 2 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, hd_op, hd_res, regValAfter_cons, regValAfter_nil, hb_op,
        regStep_write] at hm
      injection hm
    have hwsub : writeSubhistory (f H) = [a, b].flatMap OpCall.toEvents := by
      rw [hcalls]
      simp only [List.flatMap_cons, List.flatMap_nil, OpCall.toEvents, List.cons_append,
        List.nil_append, ha_op, ha_ack, hb_op, hb_ack, hd_op, hd_res]
      rfl
    refine ⟨a, b, d, hcalls, hwsub, ?_, ?_, hd, hd_op, hd_res,
      fun _ => ⟨ha, hb⟩, fun hv1 => absurd (hv_false.symm.trans hv1) Bool.false_ne_true⟩
    · rw [hv_false]; exact ha_op
    · rw [hv_false]; exact hb_op

/-- **Claim `thm:2W1RInit`** (`main.tex:1352-1375`):
The initial configuration `C_init` (before any operation is invoked) is bivalent. -/
theorem claim_reg2w1r_init_bivalent [Fintype P] {I : Impl P M S (RegOp Bool) (RegResp Bool)}
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (reg2w1rCanInvoke p₀ p₁))
    (hlin : I.IsLinearizableImpl (reg2w1rCanInvoke p₀ p₁) (regSpec P Bool false)) :
    (reg2w1rAlg I p₀ p₁).IsBivalent (reg2w1rOutcome p₀) (reg2w1rAlg I p₀ p₁).initConfig := by
  have hinit_r : (reg2w1rAlg I p₀ p₁).Reachable (reg2w1rAlg I p₀ p₁).initConfig :=
    (reg2w1rAlg I p₀ p₁).reachable_init
  obtain ⟨f, hf⟩ := hlin
  constructor
  · -- Not `0`-valent: `p₀` finishes `write false` without `p₁`, then all run until `read` finishes.
    intro h0val
    let ps0 : Finset P := Finset.univ.erase p₁
    have hp0_in : p₀ ∈ ps0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p₀⟩
    have hcrash0 : (ps0ᶜ : Set P).ncard ≤ 1 := by
      have hsub : (ps0ᶜ : Set P) ⊆ {p₁} := fun q hq => by
        simp only [Set.mem_compl_iff, Finset.mem_coe, ps0, Finset.mem_erase, Finset.mem_univ,
          and_true, not_not] at hq
        exact hq
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    obtain ⟨xs₁, c₁, hps0, hmtr₁, hcomp₁⟩ :=
      reg2w1r_fair_completes_op hne hlf hinit_r hp0_in (Or.inl rfl) hcrash0
    have hinv₁ := reg2w1rInv_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr₁
    have hp₁_unmoved : c₁.proc p₁ = (reg2w1rAlg I p₀ p₁).initConfig.proc p₁ :=
      reg2w1r_proc_eq_of_not_step (fun e he => (Finset.mem_erase.mp (hps0 e he)).1) hmtr₁
    have hp₁_comp0 : (c₁.proc p₁).ist.completed = 0 := by rw [hp₁_unmoved]; rfl
    have hp₀_comp_pos : 0 < (c₁.proc p₀).ist.completed := by
      rw [reg2w1rCompleted_iff, reg2w1r_totalCompleted_eq hne hinv₁, hp₁_comp0] at hcomp₁
      omega
    obtain ⟨xs₂, c₂, hmtr₂, hp₀_done⟩ := reg2w1r_eventually_read_completes hne hlf ⟨xs₁, hmtr₁⟩
    have hmtr12 := LTS.MTr.comp _ hmtr₁ hmtr₂
    obtain ⟨v, hv⟩ := reg2w1rOutcome_isSome_of_completed hne ⟨f, hf⟩ ⟨xs₁ ++ xs₂, hmtr12⟩ hp₀_done
    have hv_true : v = true := by
      by_contra hnv
      have hv_false : v = false := by cases v <;> simp_all
      subst hv_false
      obtain ⟨a, b, d, hcalls, _, _, _, hd_p, _, _, h0ab, _⟩ :=
        subclaim_reg2w1r_write_order hne hf hmtr12 hv
      obtain ⟨ha_p, hb_p⟩ := h0ab rfl
      let H₁ := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig xs₁
      let H₂ := reg2w1rProjectHist I p₀ p₁ c₁ xs₂
      have hH12 : reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig (xs₁ ++ xs₂) =
          H₁ ++ H₂ := reg2w1rProjectHist_append hmtr₁ hmtr₂
      have hpmtr₁ : (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr I.initConfig H₁
          (reg2w1rProjectConfig c₁) := by
        rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
        exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr₁
      have hpmtr₂ := reg2w1rProjectHist_mTr hne hinv₁ hmtr₂
      have hpmtr12 := LTS.MTr.comp _ hpmtr₁ hpmtr₂
      have hobj_app : I.objHistory (H₁ ++ H₂) =
          I.objHistory H₁ ++ I.objHistoryFrom (reg2w1rProjectConfig c₁) H₂ :=
        Impl.objHistoryFrom_append hpmtr₁ hpmtr₂
      have hfacts₁ := reg2w1r_history_facts hne hmtr₁
      have hp1_nil1 : History.procSubhistory (I.objHistory H₁) p₁ = [] :=
        hfacts₁.2.2.2.2.2.1 (by rw [hp₁_unmoved]; rfl)
      have hp0_len1 : 1 < (History.procSubhistory (I.objHistory H₁) p₀).length := by
        rcases hinv₁.inv_p₀ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨hi, hp, _, _⟩ |
          ⟨hi, hp, _, _⟩ | ⟨_, _, _, hs⟩
        · omega
        · omega
        · obtain ⟨r₀, hr₀⟩ := hfacts₁.2.2.1 hi hp; rw [hr₀]; simp
        · obtain ⟨r₀, hr₀⟩ := hfacts₁.2.2.2.1 hi hp; rw [hr₀]; simp
        · obtain ⟨rr, hrr⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨r₀, hr₀⟩ := hfacts₁.2.2.2.2.1 rr hrr; rw [hr₀]; simp
      obtain ⟨r₀_pos, hr₀_H1⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff p₀ (I.objHistory H₁) 1).mpr hp0_len1)
      have hr₀_lt : r₀_pos < (I.objHistory H₁).length := (History.nthProcPos_lt_length hr₀_H1).1
      obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, _, _, _, hPrec⟩ := hf (H₁ ++ H₂) ⟨_, hpmtr12⟩
      have hr₀_H' : History.respPos (I.objHistory (H₁ ++ H₂) ++ R) ⟨p₀, 0⟩ = some r₀_pos := by
        rw [hobj_app, List.append_assoc]
        exact (History.nthProcPos_append_left _ hp0_len1).trans hr₀_H1
      have hfacts12 := reg2w1r_history_facts hne hmtr12
      have hinv₂ := reg2w1rInv_mTr hne hinv₁ hmtr₂
      have hp0_inv2 : (c₂.proc p₀).ist.invoked = [.write false, .read] := by
        rcases hinv₂.inv_p₀ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ |
          ⟨_, _, hc, _⟩ | ⟨hi, _, _, _⟩
        · omega
        · omega
        · omega
        · omega
        · exact hi
      have hp1_done12 : 1 < (History.procSubhistory (I.objHistory (H₁ ++ H₂)) p₁).length := by
        rw [← hH12]
        obtain ⟨r1p, _, hr1p, _, _⟩ := (hfacts12.2.2.2.2.2.2.2.2 hp0_inv2).2
        change History.nthProcPos p₁ _ 1 = some r1p at hr1p
        exact (History.nthProcPos_isSome_iff p₁ _ 1).mp (by rw [hr1p]; rfl)
      have hp1_len12 : 0 < (History.procSubhistory (I.objHistory (H₁ ++ H₂) ++ R) p₁).length := by
        rw [History.procSubhistory_append, List.length_append]; omega
      obtain ⟨i₁, hi₁_H'⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff p₁ (I.objHistory (H₁ ++ H₂) ++ R) 0).mpr hp1_len12)
      have hi₁_ge : (I.objHistory H₁).length ≤ i₁ := by
        rw [hobj_app, List.append_assoc] at hi₁_H'
        have hge : (History.procSubhistory (I.objHistory H₁) p₁).length ≤ 0 := by
          rw [hp1_nil1]; exact le_rfl
        rw [History.nthProcPos_append_right _ _ hge] at hi₁_H'
        obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hi₁_H'
        omega
      have hc0_H' : History.IsCompletedOp (I.objHistory (H₁ ++ H₂) ++ R) ⟨p₀, 0⟩ := by
        simp [History.IsCompletedOp, hr₀_H']
      have hc1_H' : History.IsCompletedOp (I.objHistory (H₁ ++ H₂) ++ R) ⟨p₁, 0⟩ := by
        rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, List.length_append]
        dsimp only
        omega
      have hprec_S : History.prec (f (H₁ ++ H₂)) ⟨p₀, 0⟩ ⟨p₁, 0⟩ :=
        hPrec ⟨p₀, 0⟩ ⟨p₁, 0⟩ hc0_H' hc1_H' ⟨r₀_pos, i₁, hr₀_H', hi₁_H', by omega⟩
      rw [← hH12, hcalls] at hprec_S
      have h00 : opIdAt [a, b, d] 1 (by simp) = ⟨p₀, 0⟩ := by
        simp [opIdAt, countProcCalls, ha_p, hb_p, hne.symm]
      have h10 : opIdAt [a, b, d] 0 (by simp) = ⟨p₁, 0⟩ := by
        simp [opIdAt, countProcCalls, ha_p]
      rw [← h00, ← h10, prec_flatMap_toEvents_opIdAt_iff] at hprec_S
      omega
    rw [hv_true] at hv
    exact h0val (xs₁ ++ xs₂) c₂ hmtr12 hv
  · -- Not `1`-valent: `p₁` finishes `write true` without `p₀`, then all run until `read` finishes.
    intro h1val
    let ps1 : Finset P := Finset.univ.erase p₀
    have hp1_in : p₁ ∈ ps1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p₁⟩
    have hcrash1 : (ps1ᶜ : Set P).ncard ≤ 1 := by
      have hsub : (ps1ᶜ : Set P) ⊆ {p₀} := fun q hq => by
        simp only [Set.mem_compl_iff, Finset.mem_coe, ps1, Finset.mem_erase, Finset.mem_univ,
          and_true, not_not] at hq
        exact hq
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    obtain ⟨xs₁, c₁, hps1, hmtr₁, hcomp₁⟩ :=
      reg2w1r_fair_completes_op hne hlf hinit_r hp1_in (Or.inr rfl) hcrash1
    have hinv₁ := reg2w1rInv_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr₁
    have hp₀_unmoved : c₁.proc p₀ = (reg2w1rAlg I p₀ p₁).initConfig.proc p₀ :=
      reg2w1r_proc_eq_of_not_step (fun e he => (Finset.mem_erase.mp (hps1 e he)).1) hmtr₁
    have hp₀_comp0 : (c₁.proc p₀).ist.completed = 0 := by rw [hp₀_unmoved]; rfl
    have hp₁_comp1 : (c₁.proc p₁).ist.completed = 1 := by
      rw [reg2w1rCompleted_iff, reg2w1r_totalCompleted_eq hne hinv₁, hp₀_comp0] at hcomp₁
      rcases hinv₁.inv_p₁ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ <;> omega
    obtain ⟨xs₂, c₂, hmtr₂, hp₀_done⟩ := reg2w1r_eventually_read_completes hne hlf ⟨xs₁, hmtr₁⟩
    have hmtr12 := LTS.MTr.comp _ hmtr₁ hmtr₂
    obtain ⟨v, hv⟩ := reg2w1rOutcome_isSome_of_completed hne ⟨f, hf⟩ ⟨xs₁ ++ xs₂, hmtr12⟩ hp₀_done
    have hv_false : v = false := by
      by_contra hnv
      have hv_true : v = true := by cases v <;> simp_all
      subst hv_true
      obtain ⟨a, b, d, hcalls, _, _, _, hd_p, _, _, _, h1ab⟩ :=
        subclaim_reg2w1r_write_order hne hf hmtr12 hv
      obtain ⟨ha_p, hb_p⟩ := h1ab rfl
      let H₁ := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig xs₁
      let H₂ := reg2w1rProjectHist I p₀ p₁ c₁ xs₂
      have hH12 : reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig (xs₁ ++ xs₂) =
          H₁ ++ H₂ := reg2w1rProjectHist_append hmtr₁ hmtr₂
      have hpmtr₁ : (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr I.initConfig H₁
          (reg2w1rProjectConfig c₁) := by
        rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
        exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr₁
      have hpmtr₂ := reg2w1rProjectHist_mTr hne hinv₁ hmtr₂
      have hpmtr12 := LTS.MTr.comp _ hpmtr₁ hpmtr₂
      have hobj_app : I.objHistory (H₁ ++ H₂) =
          I.objHistory H₁ ++ I.objHistoryFrom (reg2w1rProjectConfig c₁) H₂ :=
        Impl.objHistoryFrom_append hpmtr₁ hpmtr₂
      have hfacts₁ := reg2w1r_history_facts hne hmtr₁
      have hp0_nil1 : History.procSubhistory (I.objHistory H₁) p₀ = [] :=
        hfacts₁.1 (by rw [hp₀_unmoved]; rfl)
      have hp1_len1 : 1 < (History.procSubhistory (I.objHistory H₁) p₁).length := by
        rcases hinv₁.inv_p₁ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨hi, hp, _, _⟩
        · omega
        · omega
        · obtain ⟨r₁, hr₁⟩ := hfacts₁.2.2.2.2.2.2.2.1 hi hp; rw [hr₁]; simp
      obtain ⟨r₁_pos, hr₁_H1⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff p₁ (I.objHistory H₁) 1).mpr hp1_len1)
      have hr₁_lt : r₁_pos < (I.objHistory H₁).length := (History.nthProcPos_lt_length hr₁_H1).1
      obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, _, _, _, hPrec⟩ := hf (H₁ ++ H₂) ⟨_, hpmtr12⟩
      have hr₁_H' : History.respPos (I.objHistory (H₁ ++ H₂) ++ R) ⟨p₁, 0⟩ = some r₁_pos := by
        rw [hobj_app, List.append_assoc]
        exact (History.nthProcPos_append_left _ hp1_len1).trans hr₁_H1
      have hfacts12 := reg2w1r_history_facts hne hmtr12
      have hinv₂ := reg2w1rInv_mTr hne hinv₁ hmtr₂
      have hp0_done12 : 1 < (History.procSubhistory (I.objHistory (H₁ ++ H₂)) p₀).length := by
        rw [← hH12]
        rcases hinv₂.inv_p₀ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ |
          ⟨_, _, hc, _⟩ | ⟨_, _, _, hs⟩ <;> try omega
        obtain ⟨rr, hrr⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨r₀, hr₀⟩ := hfacts12.2.2.2.2.1 rr hrr
        rw [hr₀]; simp
      have hp0_len12 : 0 < (History.procSubhistory (I.objHistory (H₁ ++ H₂) ++ R) p₀).length := by
        rw [History.procSubhistory_append, List.length_append]; omega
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
        rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, List.length_append]
        dsimp only
        omega
      have hprec_S : History.prec (f (H₁ ++ H₂)) ⟨p₁, 0⟩ ⟨p₀, 0⟩ :=
        hPrec ⟨p₁, 0⟩ ⟨p₀, 0⟩ hc1_H' hc0_H' ⟨r₁_pos, i₀, hr₁_H', hi₀_H', by omega⟩
      rw [← hH12, hcalls] at hprec_S
      have h10 : opIdAt [a, b, d] 1 (by simp) = ⟨p₁, 0⟩ := by
        simp [opIdAt, countProcCalls, ha_p, hb_p, hne]
      have h00 : opIdAt [a, b, d] 0 (by simp) = ⟨p₀, 0⟩ := by
        simp [opIdAt, countProcCalls, ha_p]
      rw [← h10, ← h00, prec_flatMap_toEvents_opIdAt_iff] at hprec_S
      omega
    rw [hv_false] at hv
    exact h1val (xs₁ ++ xs₂) c₂ hmtr12 hv

/-- **Claim `thm:2W1RCompleteMeansUni`** (`main.tex:1377-1449`):
If `c` is a reachable bivalent configuration of Algorithm `A`, then no operation has completed
in `c`. -/
theorem claim_reg2w1r_bivalent_no_completed [Fintype P]
    {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    (hwsl : I.IsWriteStronglyLinearizable (reg2w1rCanInvoke p₀ p₁) false)
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (hr : (reg2w1rAlg I p₀ p₁).Reachable c)
    (hbi : (reg2w1rAlg I p₀ p₁).IsBivalent (reg2w1rOutcome p₀) c) :
    ¬ reg2w1rCompleted c := by
  intro hcomp
  obtain ⟨f, hflin, hfpre⟩ := hwsl
  obtain ⟨xs, hmtr⟩ := hr
  have hinv := reg2w1rInv_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr
  have hp0_ne2 : (c.proc p₀).ist.completed ≠ 2 := by
    intro hc2
    obtain ⟨v, hv⟩ := reg2w1rOutcome_isSome_of_completed hne ⟨f, hflin⟩ ⟨xs, hmtr⟩ hc2
    have hval := obs_reg2w1r_val (I := I) (p₁ := p₁) hv
    cases v
    · exact absurd hval hbi.1
    · exact absurd hval hbi.2
  have hwrite_done : (c.proc p₀).ist.completed = 1 ∨ (c.proc p₁).ist.completed = 1 := by
    rw [reg2w1rCompleted_iff, reg2w1r_totalCompleted_eq hne hinv] at hcomp
    rcases hinv.inv_p₀ with ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ |
      ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ <;>
    rcases hinv.inv_p₁ with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
  have hex_ext : ∀ v : Bool, ∃ xs_v c_v,
      (reg2w1rAlg I p₀ p₁).lts.MTr c xs_v c_v ∧ reg2w1rOutcome p₀ c_v = some v := by
    intro v
    have hnv : ¬ (reg2w1rAlg I p₀ p₁).IsValent (reg2w1rOutcome p₀) c (!v) := by
      cases v
      · exact hbi.2
      · exact hbi.1
    rw [AsyncSystem.not_isValent_iff] at hnv
    obtain ⟨ys, c', hm, ho⟩ := hnv
    rw [Bool.not_not] at ho
    exact ⟨ys, c', hm, ho⟩
  obtain ⟨xs₀, c₀, hmtr₀, ho₀⟩ := hex_ext false
  obtain ⟨xs₁, c₁, hmtr₁, ho₁⟩ := hex_ext true
  let H := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig xs
  let H'₀ := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig (xs ++ xs₀)
  let H'₁ := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig (xs ++ xs₁)
  have hpmtr : (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr I.initConfig H (reg2w1rProjectConfig c) := by
    rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr
  have hpmtr₀ : (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr I.initConfig H'₀
      (reg2w1rProjectConfig c₀) := by
    rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) (LTS.MTr.comp _ hmtr hmtr₀)
  have hpmtr₁ : (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr I.initConfig H'₁
      (reg2w1rProjectConfig c₁) := by
    rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) (LTS.MTr.comp _ hmtr hmtr₁)
  have hf_pre₀ : writeSubhistory (f H) <+: writeSubhistory (f H'₀) :=
    hfpre H H'₀ ⟨_, hpmtr⟩ ⟨_, hpmtr₀⟩ (by
      rw [show H'₀ = H ++ reg2w1rProjectHist I p₀ p₁ c xs₀ from
        reg2w1rProjectHist_append hmtr hmtr₀]
      exact List.prefix_append _ _)
  have hf_pre₁ : writeSubhistory (f H) <+: writeSubhistory (f H'₁) :=
    hfpre H H'₁ ⟨_, hpmtr⟩ ⟨_, hpmtr₁⟩ (by
      rw [show H'₁ = H ++ reg2w1rProjectHist I p₀ p₁ c xs₁ from
        reg2w1rProjectHist_append hmtr hmtr₁]
      exact List.prefix_append _ _)
  have hwH_ne : writeSubhistory (f H) ≠ [] := by
    have hfacts := reg2w1r_history_facts hne hmtr
    intro hnil
    rcases hwrite_done with hp0_1 | hp1_1
    · have hpre_p0 := Impl.procSubhistory_prefix_of_isLinearizationOf (hflin H ⟨_, hpmtr⟩) p₀
      have hmem_inv : Event.inv p₀ () (.write false) ∈
          History.complete (History.procSubhistory (I.objHistory H) p₀) := by
        rcases hinv.inv_p₀ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨hi, hp, _, _⟩ |
          ⟨hi, hp, _, _⟩ | ⟨_, _, hc, _⟩
        · omega
        · omega
        · obtain ⟨r₀, hr₀⟩ := hfacts.2.2.1 hi hp
          rw [hr₀]; simp [History.complete]
        · obtain ⟨r₀, hr₀⟩ := hfacts.2.2.2.1 hi hp
          rw [hr₀]; simp [History.complete]
        · omega
      rw [History.procSubhistory_complete] at hpre_p0
      have hmem_fH : Event.inv p₀ () (.write false) ∈ f H :=
        (List.mem_filter.mp (hpre_p0.subset hmem_inv)).1
      have hmem_w : Event.inv p₀ () (.write false) ∈ writeSubhistory (f H) :=
        List.mem_filter.mpr ⟨hmem_fH, rfl⟩
      rw [hnil] at hmem_w; cases hmem_w
    · have hpre_p1 := Impl.procSubhistory_prefix_of_isLinearizationOf (hflin H ⟨_, hpmtr⟩) p₁
      have hmem_inv : Event.inv p₁ () (.write true) ∈
          History.complete (History.procSubhistory (I.objHistory H) p₁) := by
        rcases hinv.inv_p₁ with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨hi, hp, _, _⟩
        · omega
        · omega
        · obtain ⟨r₁, hr₁⟩ := hfacts.2.2.2.2.2.2.2.1 hi hp
          rw [hr₁]; simp [History.complete]
      rw [History.procSubhistory_complete] at hpre_p1
      have hmem_fH : Event.inv p₁ () (.write true) ∈ f H :=
        (List.mem_filter.mp (hpre_p1.subset hmem_inv)).1
      have hmem_w : Event.inv p₁ () (.write true) ∈ writeSubhistory (f H) :=
        List.mem_filter.mpr ⟨hmem_fH, rfl⟩
      rw [hnil] at hmem_w; cases hmem_w
  obtain ⟨a₀, b₀, _, _, hw₀, ha₀_op, _, _, _, _, _, _⟩ :=
    subclaim_reg2w1r_write_order hne hflin (LTS.MTr.comp _ hmtr hmtr₀) ho₀
  obtain ⟨a₁, b₁, _, _, hw₁, ha₁_op, _, _, _, _, _, _⟩ :=
    subclaim_reg2w1r_write_order hne hflin (LTS.MTr.comp _ hmtr hmtr₁) ho₁
  cases hwfH : writeSubhistory (f H) with
  | nil => exact hwH_ne hwfH
  | cons ev rest =>
    rw [hwfH, hw₀] at hf_pre₀
    rw [hwfH, hw₁] at hf_pre₁
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append,
      List.nil_append] at hf_pre₀ hf_pre₁
    obtain ⟨t₀, ht₀⟩ := hf_pre₀
    obtain ⟨t₁, ht₁⟩ := hf_pre₁
    simp only [List.cons_append] at ht₀ ht₁
    injection ht₀ with hev₀ _
    injection ht₁ with hev₁ _
    have hop_eq : a₀.op = a₁.op := by
      have h := hev₀.symm.trans hev₁
      injection h
    rw [ha₀_op, ha₁_op] at hop_eq
    cases hop_eq

/-- **Claim `thm:2W1RNoDeli`** (`main.tex:1454-1523`):
For any reachable bivalent configuration `c` and any step `e` applicable to `c`, the set
`D = e(C_{-e})` contains a bivalent configuration. -/
theorem claim_reg2w1r_no_deli [Fintype P] {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (reg2w1rCanInvoke p₀ p₁))
    (hwsl : I.IsWriteStronglyLinearizable (reg2w1rCanInvoke p₀ p₁) false)
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (hr : (reg2w1rAlg I p₀ p₁).Reachable c)
    (hbi : (reg2w1rAlg I p₀ p₁).IsBivalent (reg2w1rOutcome p₀) c)
    (he : AsyncSystem.Enabled e c) :
    ∃ E', (reg2w1rAlg I p₀ p₁).IsInD c e E' ∧
      (reg2w1rAlg I p₀ p₁).IsBivalent (reg2w1rOutcome p₀) E' := by
  have hlin : I.IsLinearizableImpl (reg2w1rCanInvoke p₀ p₁) (regSpec P Bool false) :=
    let ⟨f, hflin, _⟩ := hwsl; ⟨f, hflin⟩
  refine AsyncSystem.bivalent_in_D (fun hmtr h => reg2w1rOutcome_stable hmtr h)
    (fun d hd => obs_reg2w1r_not_both_valent hne hlf hlin hd)
    (fun d hd hdbi => claim_reg2w1r_bivalent_no_completed hne hwsl hd hdbi)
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
    obtain ⟨xs, E, hps, hmtr, hcomp⟩ :=
      reg2w1r_fair_completes_op hne hlf hd hp1_in (Or.inr rfl) hcrash
    exact ⟨xs, E, fun s hs => (Finset.mem_erase.mp (hps s hs)).1, hmtr, hcomp⟩
  · have hp0_in : p₀ ∈ ps := Finset.mem_erase.mpr ⟨Ne.symm hp0, Finset.mem_univ p₀⟩
    obtain ⟨xs, E, hps, hmtr, hcomp⟩ :=
      reg2w1r_fair_completes_op hne hlf hd hp0_in (Or.inl rfl) hcrash
    exact ⟨xs, E, fun s hs => (Finset.mem_erase.mp (hps s hs)).1, hmtr, hcomp⟩

/-- **Theorem `thm:2W1R`** (`main.tex:1203-1553`, general process type `P` with distinct `p₀ ≠ p₁`):
There is no 1-resilient lock-free write strongly-linearizable implementation of a 2W1R register
in an asynchronous message-passing system with distinct processes `p₀ ≠ p₁`. -/
theorem no_oneResilient_lockFree_writeStronglyLinearizable_2w1r [Fintype P]
    {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P} (hne : p₀ ≠ p₁) :
    ¬ (I.IsOneResilientLockFree (reg2w1rCanInvoke p₀ p₁) ∧
      I.IsWriteStronglyLinearizable (reg2w1rCanInvoke p₀ p₁) false) := by
  rintro ⟨hlf, hwsl⟩
  have _ : Nonempty P := ⟨p₀⟩
  have hlin : I.IsLinearizableImpl (reg2w1rCanInvoke p₀ p₁) (regSpec P Bool false) :=
    let ⟨f, hflin, _⟩ := hwsl; ⟨f, hflin⟩
  have hinit_bi := claim_reg2w1r_init_bivalent hne hlf hlin
  have hstep_bi : ∀ c e, (reg2w1rAlg I p₀ p₁).Reachable c →
      (reg2w1rAlg I p₀ p₁).IsBivalent (reg2w1rOutcome p₀) c → AsyncSystem.Enabled e c →
      ∃ xs c', (reg2w1rAlg I p₀ p₁).lts.MTr c xs c' ∧ e ∈ xs ∧
        (reg2w1rAlg I p₀ p₁).IsBivalent (reg2w1rOutcome p₀) c' := by
    intro c e hr hbi he
    obtain ⟨E', ⟨E, ⟨pre, _, hpre⟩, htr_e⟩, hbi'⟩ := claim_reg2w1r_no_deli hne hlf hwsl hr hbi he
    exact ⟨pre ++ [e], E', LTS.MTr.stepR _ hpre htr_e,
      List.mem_append_right _ List.mem_cons_self, hbi'⟩
  obtain ⟨ss, xs, h0, homega, hcorr, hrel, hall_bi⟩ :=
    (reg2w1rAlg I p₀ p₁).exists_fair_bivalent_exec (reg2w1rOutcome p₀) hinit_bi hstep_bi
  have hno_comp : ∀ k, ¬ reg2w1rCompleted (ss k) := fun k => by
    have hm := homega.extract_mTr (Nat.zero_le k); rw [h0] at hm
    exact claim_reg2w1r_bivalent_no_completed hne hwsl ⟨_, hm⟩ (hall_bi k)
  obtain ⟨t₁, _, ht₁⟩ := hcorr p₀ 0
  have hr_t1 : (reg2w1rAlg I p₀ p₁).Reachable (ss (t₁ + 1)) := by
    have hm := homega.extract_mTr (Nat.zero_le (t₁ + 1)); rw [h0] at hm; exact ⟨_, hm⟩
  have hpend_p0 : ((reg2w1rProjectConfig (ss (t₁ + 1))).proc p₀).pending.isSome = true := by
    have hcomp0 : ((ss (t₁ + 1)).proc p₀).ist.completed = 0 := by
      have h0le : Impl.totalCompleted (reg2w1rProjectConfig (ss (t₁ + 1))) = 0 :=
        Nat.eq_zero_of_not_pos (hno_comp (t₁ + 1))
      have hle := Finset.single_le_sum (f := fun p => ((ss (t₁ + 1)).proc p).ist.completed)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₀)
      have hle' : ((ss (t₁ + 1)).proc p₀).ist.completed ≤
          Impl.totalCompleted (reg2w1rProjectConfig (ss (t₁ + 1))) := hle
      omega
    have hinv_ne : ((ss (t₁ + 1)).proc p₀).ist.invoked ≠ [] := by
      have h := reg2w1r_invoked_ne_nil_after_step hne (homega t₁) (Or.inl ht₁)
      rwa [ht₁] at h
    rcases (reg2w1rInv_of_reachable hne hr_t1).inv_p₀ with
      ⟨hi, _, _, _⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, hc1, _⟩ | ⟨_, _, hc1, _⟩ | ⟨_, _, hc2, _⟩
    · exact absurd hi hinv_ne
    · simp [hp]
    · omega
    · omega
    · omega
  have hcrash : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1 := by
    have hempty : {p : P | ¬ AsyncCorrect p xs} = ∅ := by ext p; simp [hcorr p]
    simp [hempty]
  obtain ⟨k, hk⟩ :=
    reg2w1r_suffix_inc_completed hne hlf hr_t1 homega hrel hcrash (hcorr p₀) hpend_p0
  exact hno_comp (t₁ + 1 + k) (lt_of_le_of_lt (Nat.zero_le _) hk)

/-- **Theorem `thm:2W1R`** (`main.tex:1203-1208`, `Fin n` specialization for all `n ≥ 2`). -/
theorem no_oneResilient_lockFree_writeStronglyLinearizable_2w1r_fin {n : ℕ} (hn : 2 ≤ n)
    (I : Impl (Fin n) M S (RegOp Bool) (RegResp Bool)) :
    ¬ (I.IsOneResilientLockFree (reg2w1rCanInvoke ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
      I.IsWriteStronglyLinearizable (reg2w1rCanInvoke ⟨0, by omega⟩ ⟨1, by omega⟩) false) :=
  no_oneResilient_lockFree_writeStronglyLinearizable_2w1r (I := I) (by simp)

end Reg2W1RProof

end Papers.arxiv_2108_01651
