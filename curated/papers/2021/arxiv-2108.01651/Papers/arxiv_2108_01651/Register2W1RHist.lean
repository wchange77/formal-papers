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

public import Papers.arxiv_2108_01651.Register2W1RAlg

/-!
# History Tracking and Causal Ordering for Algorithm `A` (2W1R Register)

Tracks the exact per-process object subhistories of `p₀` and `p₁`, establishes the causal
write-before-read precedence `⟨p₀, 0⟩ <_H ⟨p₀, 1⟩` and `⟨p₁, 0⟩ <_H ⟨p₀, 1⟩` enforced by the
`"OK"` control message in Algorithm `A` (`algo:A`, Figure 2 of `arXiv:2108.01651`), proves
`reg2w1r_suffix_inc_completed`, and proves that once `p₀` completes its `read`, `reg2w1rOutcome`
returns a Boolean value.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

section Reg2W1RHistProof

variable {P M S : Type*} [DecidableEq P] [DecidableEq M]

/-- Given a reachable infinite execution `(ss, xs)` of `reg2w1rAlg` where at most one process
crashes, `q` is correct, and `q` has a pending operation at `ss t`, 1-resilient lock-freedom forces
strictly more completed operations at some `ss (t + k)`. -/
lemma reg2w1r_suffix_inc_completed [Fintype P] {I : Impl P M S (RegOp Bool) (RegResp Bool)}
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (reg2w1rCanInvoke p₀ p₁))
    {ss : ωSequence (AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S))}
    {xs : ωSequence (AsyncStep P (M ⊕ Unit))} {t : ℕ} {q : P}
    (hr_t : (reg2w1rAlg I p₀ p₁).Reachable (ss t))
    (homega : (reg2w1rAlg I p₀ p₁).lts.OmegaExecution ss xs)
    (hrel : AsyncReliable ss xs)
    (hcrash : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1)
    (hcorr_q : AsyncCorrect q xs)
    (hpend_q : ((reg2w1rProjectConfig (ss t)).proc q).pending.isSome = true) :
    ∃ k : ℕ, Impl.totalCompleted (reg2w1rProjectConfig (ss t)) <
      Impl.totalCompleted (reg2w1rProjectConfig (ss (t + k))) := by
  let ss' : ωSequence (AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) :=
    ωSequence.mk fun i => ss (t + i)
  let xs' : ωSequence (AsyncStep P (M ⊕ Unit)) := ωSequence.mk fun i => xs (t + i)
  have homega' : (reg2w1rAlg I p₀ p₁).lts.OmegaExecution ss' xs' := fun i => by
    change (reg2w1rAlg I p₀ p₁).lts.Tr (ss (t + i)) (xs (t + i)) (ss (t + (i + 1)))
    rw [← Nat.add_assoc]
    exact homega (t + i)
  have hcorr_drop : ∀ p, AsyncCorrect p xs' ↔ AsyncCorrect p xs := fun p => by
    constructor
    · intro h k
      obtain ⟨j, hj, hjp⟩ := h k
      exact ⟨t + j, by omega, hjp⟩
    · intro h k
      obtain ⟨j, hj, hjp⟩ := h (t + k)
      exact ⟨j - t, by omega, by simpa [xs', Nat.add_sub_of_le (by omega : t ≤ j)] using hjp⟩
  have hrel' : AsyncReliable ss' xs' := fun m k hm hcm => by
    obtain ⟨j, hj, hjm⟩ := hrel m (t + k) hm ((hcorr_drop m.dest).mp hcm)
    exact ⟨j - t, by omega, by simpa [xs', Nat.add_sub_of_le (by omega : t ≤ j)] using hjm⟩
  obtain ⟨ssI, xsI, cum, hI0, homegaI, hmono, _, hcum, hcorrI, hrelI⟩ :=
    reg2w1rProject_omega hne (reg2w1rInv_of_reachable hne hr_t) rfl homega'
  have hreachI : I.Reachable (reg2w1rCanInvoke p₀ p₁) (reg2w1rProjectConfig (ss t)) := by
    obtain ⟨ys, hys⟩ := hr_t
    refine ⟨reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig ys, ?_⟩
    rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) hys
  have hcrashI : Impl.AtMostOneCrash xsI := by
    have hset : {p : P | ¬ Impl.Correct p xsI} = {p : P | ¬ AsyncCorrect p xs} := by
      ext p; simp [hcorrI p, hcorr_drop p]
    rw [Impl.atMostOneCrash_iff, hset]
    exact hcrash
  have hI0' : ssI 0 = reg2w1rProjectConfig (ss t) := hI0
  obtain ⟨k, hk⟩ := hlf (reg2w1rProjectConfig (ss t)) q hreachI hpend_q ssI xsI hI0' homegaI
    (hrelI hrel') hcrashI ((hcorrI q).mpr ((hcorr_drop q).mpr hcorr_q))
  have hmono_c : Impl.totalCompleted (ssI k) ≤ Impl.totalCompleted (ssI (cum k)) :=
    Impl.mTr_totalCompleted_le (homegaI.extract_mTr (hmono.id_le k))
  have hcum_k : ssI (cum k) = reg2w1rProjectConfig (ss (t + k)) := hcum k
  rw [hcum_k] at hmono_c
  exact ⟨k, lt_of_lt_of_le hk hmono_c⟩

/-- Exact subhistory tracking for `p₀` and `p₁` plus causal write-before-read precedence along any
finite execution of `reg2w1rAlg`. -/
lemma reg2w1r_history_facts {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {xs : List (AsyncStep P (M ⊕ Unit))} {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr (reg2w1rAlg I p₀ p₁).initConfig xs c) :
    let H := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig xs
    ((c.proc p₀).ist.invoked = [] → History.procSubhistory (I.objHistory H) p₀ = []) ∧
    ((c.proc p₀).ist.invoked = [.write false] → (c.proc p₀).ist.pending = some (.write false) →
      History.procSubhistory (I.objHistory H) p₀ = [.inv p₀ () (.write false)]) ∧
    ((c.proc p₀).ist.invoked = [.write false] → (c.proc p₀).ist.pending = none →
      ∃ r₀, History.procSubhistory (I.objHistory H) p₀ =
        [.inv p₀ () (.write false), .resp p₀ () r₀]) ∧
    ((c.proc p₀).ist.invoked = [.write false, .read] → (c.proc p₀).ist.pending = some .read →
      ∃ r₀, History.procSubhistory (I.objHistory H) p₀ =
        [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read]) ∧
    (∀ rr, (c.proc p₀).readResp = some rr →
      ∃ r₀, History.procSubhistory (I.objHistory H) p₀ =
        [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read, .resp p₀ () rr]) ∧
    ((c.proc p₁).ist.invoked = [] → History.procSubhistory (I.objHistory H) p₁ = []) ∧
    ((c.proc p₁).ist.invoked = [.write true] → (c.proc p₁).ist.pending = some (.write true) →
      History.procSubhistory (I.objHistory H) p₁ = [.inv p₁ () (.write true)]) ∧
    ((c.proc p₁).ist.invoked = [.write true] → (c.proc p₁).ist.pending = none →
      ∃ r₁, History.procSubhistory (I.objHistory H) p₁ =
        [.inv p₁ () (.write true), .resp p₁ () r₁]) ∧
    ((c.proc p₀).ist.invoked = [.write false, .read] →
      History.prec (I.objHistory H) ⟨p₀, 0⟩ ⟨p₀, 1⟩ ∧
      History.prec (I.objHistory H) ⟨p₁, 0⟩ ⟨p₀, 1⟩) := by
  induction xs using List.reverseRecOn generalizing c with
  | nil =>
    cases hmtr
    refine ⟨fun _ => rfl, fun h _ => (by cases h), fun h _ => (by cases h),
      fun h _ => (by cases h), fun _ h => (by cases h), fun _ => rfl,
      fun h _ => (by cases h), fun h _ => (by cases h), fun h => (by cases h)⟩
  | append_singleton ys e ih =>
    obtain ⟨c₁, h₁, hsingle⟩ := (LTS.MTr.append_iff _).mp hmtr
    cases hsingle with
    | stepL htr hrefl =>
      cases hrefl
      have hinv₁ := reg2w1rInv_mTr hne (reg2w1rInv_init I p₀ p₁) h₁
      have hih := ih h₁
      set Hy := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig ys
      have hpmtr₁ : (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr I.initConfig Hy
          (reg2w1rProjectConfig c₁) := by
        rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
        exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) h₁
      have hpmtr₂ := reg2w1rProjectStep_mTr hne hinv₁ htr
      have hhist : I.objHistory (reg2w1rProjectHist I p₀ p₁
            (reg2w1rAlg I p₀ p₁).initConfig (ys ++ [e])) =
          I.objHistory Hy ++
            I.objHistoryFrom (reg2w1rProjectConfig c₁) (reg2w1rProjectStep I p₀ p₁ c₁ e) := by
        rw [reg2w1rProjectHist_append h₁ (LTS.MTr.single _ htr)]
        simp only [reg2w1rProjectHist_cons, reg2w1rProjectHist_nil, List.append_nil]
        exact Impl.objHistory_append hpmtr₁ hpmtr₂
      have hprec_append : ∀ (L₁ L₂ : SingleObjHist P (RegOp Bool) (RegResp Bool)) (a b : OpId P),
          History.prec L₁ a b → History.prec (L₁ ++ L₂) a b := by
        intro L₁ L₂ a b ⟨r, i, hr, hi, hlt⟩
        dsimp only [History.respPos, History.invPos] at hr hi
        have hlr := (History.nthProcPos_isSome_iff a.proc L₁ (2 * a.idx + 1)).mp (by rw [hr]; rfl)
        have hli := (History.nthProcPos_isSome_iff b.proc L₁ (2 * b.idx)).mp (by rw [hi]; rfl)
        exact ⟨r, i, (History.nthProcPos_append_left L₂ hlr).trans hr,
          (History.nthProcPos_append_left L₂ hli).trans hi, hlt⟩
      obtain ⟨hen, rfl⟩ := htr
      have hp0_part :
          let H' := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig (ys ++ [e])
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.invoked = [] →
            History.procSubhistory (I.objHistory H') p₀ = []) ∧
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.invoked = [.write false] →
            ((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.pending = some (.write false) →
            History.procSubhistory (I.objHistory H') p₀ = [.inv p₀ () (.write false)]) ∧
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.invoked = [.write false] →
            ((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.pending = none →
            ∃ r₀, History.procSubhistory (I.objHistory H') p₀ =
              [.inv p₀ () (.write false), .resp p₀ () r₀]) ∧
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.invoked = [.write false, .read] →
            ((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.pending = some .read →
            ∃ r₀, History.procSubhistory (I.objHistory H') p₀ =
              [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read]) ∧
          (∀ rr, ((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).readResp = some rr →
            ∃ r₀, History.procSubhistory (I.objHistory H') p₀ =
              [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read, .resp p₀ () rr]) ∧
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₀).ist.invoked = [.write false, .read] →
            History.prec (I.objHistory H') ⟨p₀, 0⟩ ⟨p₀, 1⟩ ∧
            History.prec (I.objHistory H') ⟨p₁, 0⟩ ⟨p₀, 1⟩) := by
        dsimp only
        rw [hhist]
        by_cases h0 : e.proc = p₀
        · rcases hinv₁.inv_p₀ with ⟨hi, hp, _, hr⟩ | ⟨hi, hp, _, hr⟩ | ⟨hi, hp, _, hr⟩ |
            ⟨hi, hp, _, hr⟩ | ⟨hi, hp, _, hr⟩
          · have hsub0 := hih.1 hi
            obtain ⟨hstep_eq, hni, hnr, hnp⟩ :=
              reg2w1r_step_p0_phase0 (I := I) (p₁ := p₁) h0 hi hp hr
            rw [hstep_eq, hni, hnr, hnp]
            cases hres : (I.onInvoke p₀ (I.onStep p₀ (c₁.proc p₀).ist.state
                (reg2w1rStripMsg e.msg)).nextState (.write false)).resp with
            | none =>
              refine ⟨fun h => (by cases h), fun _ _ => ?_, fun _ h => (by cases h),
                fun h _ => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
              rw [History.procSubhistory_append, hsub0]
              simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                hp, hres, History.procSubhistory_cons]
            | some r₀ =>
              refine ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ => ⟨r₀, ?_⟩,
                fun h _ => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
              rw [History.procSubhistory_append, hsub0]
              simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                hp, hres, History.procSubhistory_cons]
          · have hsub0 := hih.2.1 hi hp
            cases hres1 : (I.onStep p₀ (c₁.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp with
            | none =>
              obtain ⟨hstep_eq, hni, hnp, hnr⟩ :=
                reg2w1r_step_p0_phase1_none (I := I) (p₁ := p₁) h0 hi hp hr hres1
              rw [hstep_eq, hni, hnp, hnr]
              refine ⟨fun h => (by cases h), fun _ _ => ?_, fun _ h => (by cases h),
                fun h _ => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
              rw [History.procSubhistory_append, hsub0]
              simp [Impl.stepEvents_step, hp, hres1]
            | some r₀ =>
              cases hg : reg2w1rNextGotOK p₀ p₀ (c₁.proc p₀).gotOK e.msg with
              | true =>
                obtain ⟨hstep_eq, hni, hnp, hnr⟩ :=
                  reg2w1r_step_p0_phase1_some_ok (I := I) (p₁ := p₁) h0 hi hp hr hres1 hg
                have hp1_done : (c₁.proc p₁).ist.completed = 1 :=
                  reg2w1r_p1_completed_of_nextGotOK hinv₁ hen h0 hg
                have hp1_sub : ∃ r₁, History.procSubhistory (I.objHistory Hy) p₁ =
                    [.inv p₁ () (.write true), .resp p₁ () r₁] := by
                  rcases hinv₁.inv_p₁ with ⟨_, _, hc0, _⟩ | ⟨_, _, hc0, _⟩ | ⟨hi1, hp1, _, _⟩
                  · omega
                  · omega
                  · exact hih.2.2.2.2.2.2.2.1 hi1 hp1
                have hprec_both :
                    History.prec (I.objHistory Hy ++ I.objHistoryFrom (reg2w1rProjectConfig c₁)
                      [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read]) ⟨p₀, 0⟩ ⟨p₀, 1⟩ ∧
                    History.prec (I.objHistory Hy ++ I.objHistoryFrom (reg2w1rProjectConfig c₁)
                      [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read]) ⟨p₁, 0⟩ ⟨p₀, 1⟩ := by
                  have hmid : I.objHistory Hy ++ I.objHistoryFrom (reg2w1rProjectConfig c₁)
                      [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read] =
                      (I.objHistory Hy ++ [.resp p₀ () r₀]) ++
                        I.stepEvents (I.doStep p₀ (reg2w1rStripMsg e.msg)
                          (reg2w1rProjectConfig c₁)) (.invoke p₀ .read) := by
                    simp [Impl.stepEvents_step, hp, hres1, List.append_assoc]
                  rw [hmid]
                  set M₁ := I.objHistory Hy ++ [.resp p₀ () r₀]
                  set M₂ := I.stepEvents (I.doStep p₀ (reg2w1rStripMsg e.msg)
                    (reg2w1rProjectConfig c₁)) (.invoke p₀ .read)
                  have hp0_M1 : History.procSubhistory M₁ p₀ =
                      [.inv p₀ () (.write false), .resp p₀ () r₀] := by
                    simp [M₁, History.procSubhistory_append, hsub0, History.procSubhistory_cons]
                  obtain ⟨r₁, hr1_sub⟩ := hp1_sub
                  have hp1_M1 : History.procSubhistory M₁ p₁ =
                      [.inv p₁ () (.write true), .resp p₁ () r₁] := by
                    simp [M₁, History.procSubhistory_append, hr1_sub, History.procSubhistory_cons,
                      hne]
                  have hM2_p0 : 0 < (History.procSubhistory M₂ p₀).length := by
                    dsimp only [M₂]
                    rw [Impl.stepEvents_invoke]
                    cases (I.onInvoke p₀ _ .read).resp <;> simp [History.procSubhistory_cons]
                  obtain ⟨r0_pos, hr0_pos⟩ := Option.isSome_iff_exists.mp
                    ((History.nthProcPos_isSome_iff p₀ M₁ 1).mpr (by rw [hp0_M1]; simp))
                  obtain ⟨r1_pos, hr1_pos⟩ := Option.isSome_iff_exists.mp
                    ((History.nthProcPos_isSome_iff p₁ M₁ 1).mpr (by rw [hp1_M1]; simp))
                  obtain ⟨i_off, hi_off⟩ := Option.isSome_iff_exists.mp
                    ((History.nthProcPos_isSome_iff p₀ M₂ 0).mpr hM2_p0)
                  have hr0_lt := (History.nthProcPos_lt_length hr0_pos).1
                  have hr1_lt := (History.nthProcPos_lt_length hr1_pos).1
                  have hi_read : History.invPos (M₁ ++ M₂) ⟨p₀, 1⟩ = some (M₁.length + i_off) := by
                    change History.nthProcPos p₀ (M₁ ++ M₂) 2 = some (M₁.length + i_off)
                    rw [History.nthProcPos_append_right M₁ M₂ (by rw [hp0_M1]; simp), hp0_M1]
                    simpa [Nat.add_comm] using congrArg (Option.map (· + M₁.length)) hi_off
                  refine ⟨⟨r0_pos, M₁.length + i_off, ?_, hi_read, by omega⟩,
                    ⟨r1_pos, M₁.length + i_off, ?_, hi_read, by omega⟩⟩
                  · exact (History.nthProcPos_append_left M₂ (by rw [hp0_M1]; simp)).trans hr0_pos
                  · exact (History.nthProcPos_append_left M₂ (by rw [hp1_M1]; simp)).trans hr1_pos
                rw [hstep_eq, hni, hnp, hnr]
                cases hres2 : (I.onInvoke p₀ (I.onStep p₀ (c₁.proc p₀).ist.state
                    (reg2w1rStripMsg e.msg)).nextState .read).resp with
                | none =>
                  refine ⟨fun h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
                    fun _ _ => ⟨r₀, ?_⟩, fun _ h => (by cases h), fun _ => hprec_both⟩
                  rw [History.procSubhistory_append, hsub0]
                  simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                    hp, hres1, hres2, History.procSubhistory_cons]
                | some r₂ =>
                  refine ⟨fun h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
                    fun _ h => (by cases h), fun rr hrr => ⟨r₀, ?_⟩, fun _ => hprec_both⟩
                  injection hrr with hreq; subst hreq
                  rw [History.procSubhistory_append, hsub0]
                  simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                    hp, hres1, hres2, History.procSubhistory_cons]
              | false =>
                obtain ⟨hstep_eq, hni, hnp, hnr⟩ :=
                  reg2w1r_step_p0_phase1_some_wait (I := I) hne h0 hi hp hr hres1 hg
                rw [hstep_eq, hni, hnp, hnr]
                refine ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ => ⟨r₀, ?_⟩,
                  fun h _ => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
                rw [History.procSubhistory_append, hsub0]
                simp [Impl.stepEvents_step, hp, hres1, History.procSubhistory_cons]
          · obtain ⟨r₀, hsub0⟩ := hih.2.2.1 hi hp
            cases hg : reg2w1rNextGotOK p₀ p₀ (c₁.proc p₀).gotOK e.msg with
            | true =>
              obtain ⟨hstep_eq, hni, hnp, hnr⟩ :=
                reg2w1r_step_p0_phase2_ok (I := I) (p₁ := p₁) h0 hi hp hr hg
              have hp1_done : (c₁.proc p₁).ist.completed = 1 :=
                reg2w1r_p1_completed_of_nextGotOK hinv₁ hen h0 hg
              have hp1_sub : ∃ r₁, History.procSubhistory (I.objHistory Hy) p₁ =
                  [.inv p₁ () (.write true), .resp p₁ () r₁] := by
                rcases hinv₁.inv_p₁ with ⟨_, _, hc0, _⟩ | ⟨_, _, hc0, _⟩ | ⟨hi1, hp1, _, _⟩
                · omega
                · omega
                · exact hih.2.2.2.2.2.2.2.1 hi1 hp1
              have hprec_both :
                  History.prec (I.objHistory Hy ++ I.objHistoryFrom (reg2w1rProjectConfig c₁)
                    [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read]) ⟨p₀, 0⟩ ⟨p₀, 1⟩ ∧
                  History.prec (I.objHistory Hy ++ I.objHistoryFrom (reg2w1rProjectConfig c₁)
                    [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read]) ⟨p₁, 0⟩ ⟨p₀, 1⟩ := by
                have hmid : I.objHistory Hy ++ I.objHistoryFrom (reg2w1rProjectConfig c₁)
                    [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read] =
                    I.objHistory Hy ++
                      I.stepEvents (I.doStep p₀ (reg2w1rStripMsg e.msg)
                        (reg2w1rProjectConfig c₁)) (.invoke p₀ .read) := by
                  simp [Impl.stepEvents_step, hp]
                rw [hmid]
                set M₂ := I.stepEvents (I.doStep p₀ (reg2w1rStripMsg e.msg)
                  (reg2w1rProjectConfig c₁)) (.invoke p₀ .read)
                obtain ⟨r₁, hr1_sub⟩ := hp1_sub
                have hM2_p0 : 0 < (History.procSubhistory M₂ p₀).length := by
                  dsimp only [M₂]
                  rw [Impl.stepEvents_invoke]
                  cases (I.onInvoke p₀ _ .read).resp <;> simp [History.procSubhistory_cons]
                obtain ⟨r0_pos, hr0_pos⟩ := Option.isSome_iff_exists.mp
                  ((History.nthProcPos_isSome_iff p₀ (I.objHistory Hy) 1).mpr
                    (by rw [hsub0]; simp))
                obtain ⟨r1_pos, hr1_pos⟩ := Option.isSome_iff_exists.mp
                  ((History.nthProcPos_isSome_iff p₁ (I.objHistory Hy) 1).mpr
                    (by rw [hr1_sub]; simp))
                obtain ⟨i_off, hi_off⟩ := Option.isSome_iff_exists.mp
                  ((History.nthProcPos_isSome_iff p₀ M₂ 0).mpr hM2_p0)
                have hr0_lt := (History.nthProcPos_lt_length hr0_pos).1
                have hr1_lt := (History.nthProcPos_lt_length hr1_pos).1
                have hi_read : History.invPos (I.objHistory Hy ++ M₂) ⟨p₀, 1⟩ =
                    some ((I.objHistory Hy).length + i_off) := by
                  change History.nthProcPos p₀ (I.objHistory Hy ++ M₂) 2 =
                    some ((I.objHistory Hy).length + i_off)
                  rw [History.nthProcPos_append_right _ M₂ (by rw [hsub0]; simp), hsub0]
                  simpa [Nat.add_comm] using
                    congrArg (Option.map (· + (I.objHistory Hy).length)) hi_off
                refine ⟨⟨r0_pos, (I.objHistory Hy).length + i_off, ?_, hi_read, by omega⟩,
                  ⟨r1_pos, (I.objHistory Hy).length + i_off, ?_, hi_read, by omega⟩⟩
                · exact (History.nthProcPos_append_left M₂ (by rw [hsub0]; simp)).trans hr0_pos
                · exact (History.nthProcPos_append_left M₂ (by rw [hr1_sub]; simp)).trans hr1_pos
              rw [hstep_eq, hni, hnp, hnr]
              cases hres2 : (I.onInvoke p₀ (I.onStep p₀ (c₁.proc p₀).ist.state
                  (reg2w1rStripMsg e.msg)).nextState .read).resp with
              | none =>
                refine ⟨fun h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
                  fun _ _ => ⟨r₀, ?_⟩, fun _ h => (by cases h), fun _ => hprec_both⟩
                rw [History.procSubhistory_append, hsub0]
                simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                  hp, hres2, History.procSubhistory_cons]
              | some r₂ =>
                refine ⟨fun h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
                  fun _ h => (by cases h), fun rr hrr => ⟨r₀, ?_⟩, fun _ => hprec_both⟩
                injection hrr with hreq; subst hreq
                rw [History.procSubhistory_append, hsub0]
                simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                  hp, hres2, History.procSubhistory_cons]
            | false =>
              obtain ⟨hstep_eq, hni, hnp, hnr⟩ :=
                reg2w1r_step_p0_phase2_wait (I := I) hne h0 hi hp hr hg
              rw [hstep_eq, hni, hnp, hnr]
              refine ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ => ⟨r₀, ?_⟩,
                fun h _ => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
              rw [History.procSubhistory_append, hsub0]
              simp [Impl.stepEvents_step, hp]
          · obtain ⟨r₀, hsub0⟩ := hih.2.2.2.1 hi hp
            have hprec_old := hih.2.2.2.2.2.2.2.2 hi
            obtain ⟨hstep_eq, hni, hnp, hnr⟩ :=
              reg2w1r_step_p0_phase3 (I := I) (p₁ := p₁) h0 hi hp hr
            rw [hstep_eq, hni, hnp, hnr]
            cases hres : (I.onStep p₀ (c₁.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp with
            | none =>
              refine ⟨fun h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
                fun _ _ => ⟨r₀, ?_⟩, fun _ h => (by cases h),
                fun _ => ⟨hprec_append _ _ _ _ hprec_old.1, hprec_append _ _ _ _ hprec_old.2⟩⟩
              rw [History.procSubhistory_append, hsub0]
              simp [Impl.stepEvents_step, hp, hres]
            | some r₂ =>
              refine ⟨fun h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
                fun _ h => (by cases h), fun rr hrr => ⟨r₀, ?_⟩,
                fun _ => ⟨hprec_append _ _ _ _ hprec_old.1, hprec_append _ _ _ _ hprec_old.2⟩⟩
              injection hrr with hreq; subst hreq
              rw [History.procSubhistory_append, hsub0]
              simp [Impl.stepEvents_step, hp, hres, History.procSubhistory_cons]
          · obtain ⟨r₂, hr_eq⟩ := Option.isSome_iff_exists.mp hr
            obtain ⟨r₀, hsub0⟩ := hih.2.2.2.2.1 r₂ hr_eq
            have hprec_old := hih.2.2.2.2.2.2.2.2 hi
            obtain ⟨hstep_eq, hni, hnp, hnr⟩ :=
              reg2w1r_step_p0_phase4 (I := I) (p₁ := p₁) h0 hi hp hr_eq
            rw [hstep_eq, hni, hnp, hnr]
            refine ⟨fun h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
              fun _ h => (by cases h), fun rr hrr => ⟨r₀, ?_⟩,
              fun _ => ⟨hprec_append _ _ _ _ hprec_old.1, hprec_append _ _ _ _ hprec_old.2⟩⟩
            injection hrr with hreq; subst hreq
            rw [History.procSubhistory_append, hsub0]
            simp [Impl.stepEvents_step, hp]
        · have hno_ev := reg2w1r_step_procSubhistory_ne_p0 (I := I) (c := c₁) hne h0
          rw [AsyncSystem.applyStep_proc_ne _ e c₁ (Ne.symm h0), History.procSubhistory_append,
            hno_ev, List.append_nil]
          exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1,
            fun h => ⟨hprec_append _ _ _ _ (hih.2.2.2.2.2.2.2.2 h).1,
              hprec_append _ _ _ _ (hih.2.2.2.2.2.2.2.2 h).2⟩⟩
      have hp1_part :
          let H' := reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig (ys ++ [e])
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₁).ist.invoked = [] →
            History.procSubhistory (I.objHistory H') p₁ = []) ∧
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₁).ist.invoked = [.write true] →
            ((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₁).ist.pending = some (.write true) →
            History.procSubhistory (I.objHistory H') p₁ = [.inv p₁ () (.write true)]) ∧
          (((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₁).ist.invoked = [.write true] →
            ((reg2w1rAlg I p₀ p₁).applyStep e c₁ |>.proc p₁).ist.pending = none →
            ∃ r₁, History.procSubhistory (I.objHistory H') p₁ =
              [.inv p₁ () (.write true), .resp p₁ () r₁]) := by
        dsimp only
        rw [hhist]
        by_cases h1 : e.proc = p₁
        · rcases hinv₁.inv_p₁ with ⟨hi, hp, hc, hs⟩ | ⟨hi, hp, hc, hs⟩ | ⟨hi, hp, hc, hs⟩
          · have hsub1 := hih.2.2.2.2.2.1 hi
            obtain ⟨hstep_eq, hni, hnp⟩ := reg2w1r_step_p1_phase0 (I := I) hne h1 hi hp hc hs
            rw [hstep_eq, hni, hnp]
            cases hres : (I.onInvoke p₁ (I.onStep p₁ (c₁.proc p₁).ist.state
                (reg2w1rStripMsg e.msg)).nextState (.write true)).resp with
            | none =>
              refine ⟨fun h => (by cases h), fun _ _ => ?_, fun _ h => (by cases h)⟩
              rw [History.procSubhistory_append, hsub1]
              simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                hp, hres, History.procSubhistory_cons]
            | some r₁ =>
              refine ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ => ⟨r₁, ?_⟩⟩
              rw [History.procSubhistory_append, hsub1]
              simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                hp, hres, History.procSubhistory_cons]
          · have hsub1 := hih.2.2.2.2.2.2.1 hi hp
            obtain ⟨hstep_eq, hni, hnp⟩ := reg2w1r_step_p1_phase1 (I := I) hne h1 hi hp hc hs
            rw [hstep_eq, hni, hnp]
            cases hres : (I.onStep p₁ (c₁.proc p₁).ist.state (reg2w1rStripMsg e.msg)).resp with
            | none =>
              refine ⟨fun h => (by cases h), fun _ _ => ?_, fun _ h => (by cases h)⟩
              rw [History.procSubhistory_append, hsub1]
              simp [Impl.stepEvents_step, hp, hres]
            | some r₁ =>
              refine ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ => ⟨r₁, ?_⟩⟩
              rw [History.procSubhistory_append, hsub1]
              simp [Impl.stepEvents_step, hp, hres, History.procSubhistory_cons]
          · obtain ⟨r₁, hsub1⟩ := hih.2.2.2.2.2.2.2.1 hi hp
            obtain ⟨hstep_eq, hni, hnp⟩ := reg2w1r_step_p1_phase2 (I := I) hne h1 hi hp hc hs
            rw [hstep_eq, hni, hnp]
            refine ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ => ⟨r₁, ?_⟩⟩
            rw [History.procSubhistory_append, hsub1]
            simp [Impl.stepEvents_step, hp]
        · have hno_ev := reg2w1r_step_procSubhistory_ne_p1 (I := I) (c := c₁) hne h1
          rw [AsyncSystem.applyStep_proc_ne _ e c₁ (Ne.symm h1), History.procSubhistory_append,
            hno_ev, List.append_nil]
          exact ⟨hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1⟩
      exact ⟨hp0_part.1, hp0_part.2.1, hp0_part.2.2.1, hp0_part.2.2.2.1, hp0_part.2.2.2.2.1,
        hp1_part.1, hp1_part.2.1, hp1_part.2.2, hp0_part.2.2.2.2.2⟩

/-- Under linearizability against `regSpec P Bool false`, once `p₀` completes its `read`
(`(c.proc p₀).ist.completed = 2`), `reg2w1rOutcome p₀ c` is `some b` for a Boolean `b`. -/
lemma reg2w1rOutcome_isSome_of_completed {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlin : I.IsLinearizableImpl (reg2w1rCanInvoke p₀ p₁) (regSpec P Bool false))
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (hr : (reg2w1rAlg I p₀ p₁).Reachable c) (hcomp : (c.proc p₀).ist.completed = 2) :
    ∃ b : Bool, reg2w1rOutcome p₀ c = some b := by
  obtain ⟨xs, hmtr⟩ := hr
  have hinv := reg2w1rInv_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr
  rcases hinv.inv_p₀ with ⟨_, _, hc0, _⟩ | ⟨_, _, hc0, _⟩ | ⟨_, _, hc1, _⟩ |
    ⟨_, _, hc1, _⟩ | ⟨_, _, _, hsome⟩
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨rr, hrr⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨r₀, hsub⟩ := (reg2w1r_history_facts hne hmtr).2.2.2.2.1 rr hrr
    obtain ⟨f, hf⟩ := hlin
    have hvalid : I.ValidHist (reg2w1rCanInvoke p₀ p₁)
        (reg2w1rProjectHist I p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig xs) := by
      refine ⟨reg2w1rProjectConfig c, ?_⟩
      rw [← reg2w1rProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
      exact reg2w1rProjectHist_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr
    have hflin := hf _ hvalid
    obtain ⟨calls, hcalls⟩ := Impl.exists_calls_of_isLinearizationOf hflin
    have hpre := Impl.procSubhistory_prefix_of_isLinearizationOf hflin p₀
    rw [History.procSubhistory_complete, hsub, hcalls,
      History.procSubhistory_flatMap_toEvents] at hpre
    have hcomp_eq : History.complete
        ([.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read, .resp p₀ () rr] :
          SingleObjHist P (RegOp Bool) (RegResp Bool)) =
        [.inv p₀ () (.write false), .resp p₀ () r₀, .inv p₀ () .read, .resp p₀ () rr] := by
      simp [History.complete]
    rw [hcomp_eq] at hpre
    cases hflt : calls.filter (fun c => decide (c.proc = p₀)) with
    | nil =>
      have := hpre.length_le; rw [hflt] at this; simp at this
    | cons c0 rest =>
      cases rest with
      | nil =>
        have := hpre.length_le; rw [hflt] at this; simp [OpCall.toEvents] at this
      | cons c1 rest' =>
        rw [hflt] at hpre
        simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append] at hpre
        obtain ⟨t, ht⟩ := hpre
        simp only [List.cons_append] at ht
        injection ht with _ h2
        injection h2 with _ h3
        injection h3 with hinv_r h4
        injection h4 with hresp_r _
        injection hinv_r with _ _ hop1
        injection hresp_r with _ _ hres1
        have hc1_mem : c1 ∈ calls :=
          (List.mem_filter.mp (hflt ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc1_mem
        obtain ⟨_, _, _, hmem_spec, _, _⟩ := hflin
        rw [hcalls, mem_regSpec_flatMap_iff] at hmem_spec
        have hspec_i := hmem_spec i hi
        rw [← hop1, ← hres1] at hspec_i
        exact ⟨regValAfter false (calls.take i), reg2w1rOutcome_readVal (by rw [hrr, hspec_i])⟩

end Reg2W1RHistProof

end Papers.arxiv_2108_01651
