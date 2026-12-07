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

public import Papers.arxiv_2108_01651.TestOrSet
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Direct Reduction from Test-or-Set and Corollary 1

Formalizes the direct reduction from Test-or-Set (`ToS`) to arbitrary concurrent objects and
Corollary `cor:OO` (`main.tex:1207-1215`): for all `n ≥ 2`, there is no 1-resilient lock-free
strongly linearizable implementation of SWSR registers, max-registers, snapshots, or counters in an
asynchronous message-passing system of `n` processes.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

section Reductions

variable {P M S Op Resp : Type*} [DecidableEq P] [DecidableEq M]

/-- Translate an `Impl` of an arbitrary object `(Op, Resp)` into an `Impl` of `ToS` by mapping
`test ↦ opTest` (decoded via `decode`) and `set ↦ opSet` (returning `setDone`). -/
@[expose]
def implToToS (I : Impl P M S Op Resp) (p₀ : P) (opTest opSet : Op) (decode : Resp → Bool) :
    Impl P M S ToSOp ToSResp where
  init := I.init
  onInvoke p s op :=
    match op with
    | .test =>
      let out := I.onInvoke p s opTest
      ⟨out.nextState, out.outgoing, out.resp.map (fun r => .testVal (decode r))⟩
    | .set =>
      let out := I.onInvoke p s opSet
      ⟨out.nextState, out.outgoing, out.resp.map (fun _ => .setDone)⟩
  onStep p s m? :=
    let out := I.onStep p s m?
    ⟨out.nextState, out.outgoing,
      if p = p₀ then out.resp.map (fun r => .testVal (decode r))
      else out.resp.map (fun _ => .setDone)⟩

/-- Map a ToS action to the corresponding action of the target object `(opTest, opSet)`. -/
@[expose]
def liftToSAction (opTest opSet : Op) : ImplAction P M ToSOp → ImplAction P M Op
  | .invoke p .test => .invoke p opTest
  | .invoke p .set => .invoke p opSet
  | .step p m? => .step p m?

/-- Map a target-object event to a ToS event (assigning `p₀`'s events to `test` and all other
processes' events to `set`). -/
@[expose]
def projectToSEvent (p₀ : P) (decode : Resp → Bool) :
    Event P (fun _ : Unit => Op) (fun _ : Unit => Resp) →
    Event P (fun _ : Unit => ToSOp) (fun _ : Unit => ToSResp)
  | .inv p () _ => .inv p () (if p = p₀ then .test else .set)
  | .resp p () r => .resp p () (if p = p₀ then .testVal (decode r) else .setDone)

private lemma projectToSEvent_proc (p₀ : P) (decode : Resp → Bool)
    (e : Event P (fun _ : Unit => Op) (fun _ : Unit => Resp)) :
    (projectToSEvent p₀ decode e).proc = e.proc := by
  cases e <;> rfl

private lemma projectToSEvent_isResp (p₀ : P) (decode : Resp → Bool)
    (e : Event P (fun _ : Unit => Op) (fun _ : Unit => Resp)) :
    (projectToSEvent p₀ decode e).isResp = e.isResp := by
  cases e <;> rfl

private lemma projectToSEvent_isSequential (p₀ : P) (decode : Resp → Bool) :
    ∀ {L : SingleObjHist P Op Resp},
      History.IsSequential L → History.IsSequential (L.map (projectToSEvent p₀ decode))
  | [], _ => trivial
  | [.inv _ _ _], _ => trivial
  | [.resp _ _ _], hL => False.elim hL
  | .inv _ _ _ :: .inv _ _ _ :: _, hL => False.elim hL
  | .resp _ _ _ :: _ :: _, hL => False.elim hL
  | .inv _ _ _ :: .resp _ _ _ :: _, ⟨rfl, rfl, hrest⟩ =>
    ⟨rfl, rfl, projectToSEvent_isSequential p₀ decode hrest⟩

/-- Map a ToS configuration to a target-object configuration by translating pending and invoked
operations via `test ↦ opTest`, `set ↦ opSet`. -/
@[expose]
def liftToSConfig (opTest opSet : Op) (c : ImplConfig P M S ToSOp) : ImplConfig P M S Op where
  msgs := c.msgs
  proc p :=
    let ps := c.proc p
    let mapOp : ToSOp → Op | .test => opTest | .set => opSet
    ⟨ps.state, ps.pending.map mapOp, ps.invoked.map mapOp, ps.completed⟩

/-- **Direct ToS reduction**: if an object `(spec, canInvoke)` admits operations `opTest` (for
`p₀`) and `opSet` (for `p₁ ≠ p₀`) and a response decoder `decode : Resp → Bool` whose sequential
semantics on `{opTest, opSet}` agrees with ToS, then no 1-resilient lock-free strongly
linearizable implementation of `(spec, canInvoke)` exists. -/
theorem no_oneResilient_lockFree_stronglyLinearizable_of_tos_reduction [Fintype P]
    {canInvoke : CanInvoke P Op} {spec : SingleObjSpec P Op Resp}
    {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    (opTest opSet : Op) (decode : Resp → Bool)
    (hcanTest : canInvoke p₀ [] opTest) (hcanSet : canInvoke p₁ [] opSet)
    (hdecode : ∀ calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
      calls.flatMap OpCall.toEvents ∈ spec.allowed →
      (∀ c ∈ calls, (c.proc = p₀ ∧ c.op = opTest) ∨ (c.proc = p₁ ∧ c.op = opSet)) →
      ∀ i (hi : i < calls.length), calls[i].proc = p₀ →
        decode calls[i].res = (calls.take i).any (fun c => decide (c.proc = p₁)))
    (I : Impl P M S Op Resp) :
    ¬ (I.IsOneResilientLockFree canInvoke ∧ I.IsStronglyLinearizable canInvoke spec) := by
  rintro ⟨hlf, f, hflin, hfpre⟩
  let Itos := implToToS I p₀ opTest opSet decode
  have hlift_tr : ∀ {c c' a}, (Itos.lts (tosCanInvoke p₀ p₁)).Tr c a c' →
      (I.lts canInvoke).Tr (liftToSConfig opTest opSet c) (liftToSAction opTest opSet a)
        (liftToSConfig opTest opSet c') := by
    intro c c' a htr
    cases a with
    | invoke p op =>
      obtain ⟨hpend, hcan, rfl⟩ := htr
      cases op with
      | test =>
        have hp0 : p = p₀ ∧ (c.proc p).invoked = [] := by
          rcases hcan with ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
          · exact ⟨h1, h2⟩
          · cases h3
        obtain ⟨rfl, hi⟩ := hp0
        refine ⟨by simp [liftToSConfig, hpend], ?_, ?_⟩
        · simpa [liftToSConfig, hi] using hcanTest
        · ext1
          · simp [liftToSConfig, Itos, implToToS]
          · funext q
            by_cases hqp : q = p
            · subst hqp
              dsimp only [liftToSConfig]
              rw [Impl.doInvoke_proc_self, Impl.doInvoke_proc_self]
              dsimp only [Itos, implToToS]
              cases (I.onInvoke q (c.proc q).state opTest).resp <;> simp
            · simp [liftToSConfig, hqp]
      | set =>
        have hp1 : p = p₁ ∧ (c.proc p).invoked = [] := by
          rcases hcan with ⟨_, _, h3⟩ | ⟨h1, h2, _⟩
          · cases h3
          · exact ⟨h1, h2⟩
        obtain ⟨rfl, hi⟩ := hp1
        refine ⟨by simp [liftToSConfig, hpend], ?_, ?_⟩
        · simpa [liftToSConfig, hi] using hcanSet
        · ext1
          · simp [liftToSConfig, Itos, implToToS]
          · funext q
            by_cases hqp : q = p
            · subst hqp
              dsimp only [liftToSConfig]
              rw [Impl.doInvoke_proc_self, Impl.doInvoke_proc_self]
              dsimp only [Itos, implToToS]
              cases (I.onInvoke q (c.proc q).state opSet).resp <;> simp
            · simp [liftToSConfig, hqp]
    | step p m? =>
      obtain ⟨hen, rfl⟩ := htr
      refine ⟨hen, ?_⟩
      ext1
      · cases m? <;> simp [liftToSConfig, Itos, implToToS]
      · funext q
        by_cases hqp : q = p
        · subst hqp
          dsimp only [liftToSConfig]
          rw [Impl.doStep_proc_self, Impl.doStep_proc_self]
          dsimp only [Itos, implToToS]
          by_cases hp0 : q = p₀ <;> cases (c.proc q).pending <;>
            cases (I.onStep q (c.proc q).state m?).resp <;> simp [hp0]
        · simp [liftToSConfig, hqp]
  have hlift_mTr : ∀ {c c' xs}, (Itos.lts (tosCanInvoke p₀ p₁)).MTr c xs c' →
      (I.lts canInvoke).MTr (liftToSConfig opTest opSet c)
        (xs.map (liftToSAction opTest opSet)) (liftToSConfig opTest opSet c') := by
    intro c c' xs hmtr
    induction hmtr with
    | refl => exact LTS.MTr.refl
    | stepL htr _ ih => exact LTS.MTr.stepL (hlift_tr htr) ih
  have hlift_init : liftToSConfig opTest opSet Itos.initConfig = I.initConfig := by
    ext1
    · rfl
    · funext p; rfl
  have hlf_tos : Itos.IsOneResilientLockFree (tosCanInvoke p₀ p₁) := by
    intro C p hC_reach hC_pend ss xs h0 homega hrel hcrash hcorr
    have hreach_I : I.Reachable canInvoke (liftToSConfig opTest opSet C) := by
      obtain ⟨ys, hys⟩ := hC_reach
      exact ⟨ys.map (liftToSAction opTest opSet), hlift_init ▸ hlift_mTr hys⟩
    have hpend_I : ((liftToSConfig opTest opSet C).proc p).pending.isSome = true := by
      simpa [liftToSConfig] using hC_pend
    let ss' : ωSequence (ImplConfig P M S Op) := ss.map (liftToSConfig opTest opSet)
    let xs' : ωSequence (ImplAction P M Op) := xs.map (liftToSAction opTest opSet)
    have hproc_eq : ∀ i, (xs' i).proc = (xs i).proc := fun i => by
      dsimp only [xs', ωSequence.get_map]
      cases xs i with
      | invoke q op => cases op <;> rfl
      | step q m? => rfl
    have hcorr_iff : ∀ q, Impl.Correct q xs' ↔ Impl.Correct q xs := fun q => by
      simp only [Impl.correct_iff, hproc_eq]
    have hrel' : Impl.Reliable ss' xs' := fun m k hm hcm => by
      obtain ⟨j, hj, hjm⟩ := hrel m k hm ((hcorr_iff m.dest).mp hcm)
      exact ⟨j, hj, by simp [xs', hjm, liftToSAction]⟩
    have hcrash' : Impl.AtMostOneCrash xs' := by
      have : {q : P | ¬ Impl.Correct q xs'} = {q : P | ¬ Impl.Correct q xs} := by
        ext q; simp [hcorr_iff]
      rw [Impl.atMostOneCrash_iff, this]
      exact hcrash
    obtain ⟨k, hk⟩ := hlf (liftToSConfig opTest opSet C) p hreach_I hpend_I ss' xs'
      (by simp [ss', h0]) (fun i => hlift_tr (homega i)) hrel' hcrash'
      ((hcorr_iff p).mpr hcorr)
    exact ⟨k, hk⟩
  have hsl_tos : IsStronglyLinearizableToS Itos p₀ p₁ := by
    let ftos : List (ImplAction P M ToSOp) → SingleObjHist P ToSOp ToSResp :=
      fun xs => (f (xs.map (liftToSAction opTest opSet))).map (projectToSEvent p₀ decode)
    refine ⟨ftos, ?_, ?_⟩
    · intro xs hvalid
      obtain ⟨c, hmtr⟩ := hvalid
      have hvalid_I : I.ValidHist canInvoke (xs.map (liftToSAction opTest opSet)) :=
        ⟨liftToSConfig opTest opSet c, hlift_init ▸ hlift_mTr hmtr⟩
      have hobj_eq : Itos.objHistory xs =
          (I.objHistory (xs.map (liftToSAction opTest opSet))).map (projectToSEvent p₀ decode) := by
        have hstep_ev : ∀ {d a d'}, (Itos.lts (tosCanInvoke p₀ p₁)).Tr d a d' →
            Itos.stepEvents d a =
              (I.stepEvents (liftToSConfig opTest opSet d)
                (liftToSAction opTest opSet a)).map (projectToSEvent p₀ decode) := by
          intro d a d' htr
          cases a with
          | invoke p op =>
            obtain ⟨_, hcan, _⟩ := htr
            cases op with
            | test =>
              have hp0 : p = p₀ := by
                rcases hcan with ⟨h1, _, _⟩ | ⟨_, _, h3⟩
                · exact h1
                · cases h3
              subst hp0
              dsimp only [liftToSAction]
              rw [Impl.stepEvents_invoke, Impl.stepEvents_invoke]
              dsimp only [Itos, implToToS, liftToSConfig]
              cases (I.onInvoke p (d.proc p).state opTest).resp <;> simp [projectToSEvent]
            | set =>
              have hp1 : p = p₁ := by
                rcases hcan with ⟨_, _, h3⟩ | ⟨h1, _, _⟩
                · cases h3
                · exact h1
              subst hp1
              dsimp only [liftToSAction]
              rw [Impl.stepEvents_invoke, Impl.stepEvents_invoke]
              dsimp only [Itos, implToToS, liftToSConfig]
              cases (I.onInvoke p (d.proc p).state opSet).resp <;> simp [projectToSEvent, hne.symm]
          | step p m? =>
            dsimp only [liftToSAction]
            rw [Impl.stepEvents_step, Impl.stepEvents_step]
            dsimp only [Itos, implToToS, liftToSConfig]
            by_cases hp0 : p = p₀ <;> cases (d.proc p).pending <;>
              cases (I.onStep p (d.proc p).state m?).resp <;> simp [hp0, projectToSEvent]
        have haux : ∀ {d ys d'}, (Itos.lts (tosCanInvoke p₀ p₁)).MTr d ys d' →
            Itos.objHistoryFrom d ys =
              (I.objHistoryFrom (liftToSConfig opTest opSet d)
                (ys.map (liftToSAction opTest opSet))).map (projectToSEvent p₀ decode) := by
          intro d ys d' hm
          induction hm with
          | refl => rfl
          | stepL htr _ ih =>
            have heq1 := Impl.tr_eq_applyAction htr
            have heq2 := Impl.tr_eq_applyAction (hlift_tr htr)
            simp only [List.map_cons, Impl.objHistoryFrom_cons, List.map_append]
            rw [hstep_ev htr, ← heq1, ← heq2, ih]
        have h := haux hmtr
        rw [hlift_init] at h
        exact h
      have hlin_I := hflin _ hvalid_I
      obtain ⟨H', ⟨R, hR, hH'_eq, hwf'⟩, hSeq, hMem, hEq, hPrec⟩ := hlin_I
      have hproc_map : ∀ (L : SingleObjHist P Op Resp) (q : P),
          History.procSubhistory (L.map (projectToSEvent p₀ decode)) q =
            (History.procSubhistory L q).map (projectToSEvent p₀ decode) := by
        intro L q
        induction L with
        | nil => rfl
        | cons e rest ih =>
          simp only [List.map_cons, History.procSubhistory_cons, projectToSEvent_proc]
          by_cases h : e.proc = q <;> simp [h, ih]
      have hcomplete_map : ∀ (L : SingleObjHist P Op Resp),
          History.complete (L.map (projectToSEvent p₀ decode)) =
            (History.complete L).map (projectToSEvent p₀ decode) := by
        intro L
        induction L with
        | nil => rfl
        | cons e rest ih =>
          cases e with
          | resp p x r =>
            cases x
            simp [History.complete, projectToSEvent, ih]
          | inv p x op =>
            cases x
            have hany : ((rest.map (projectToSEvent p₀ decode)).any
                fun e' => decide (e'.proc = p)) = rest.any fun e' => decide (e'.proc = p) := by
              simp [List.any_map, Function.comp_def, projectToSEvent_proc]
            simp only [List.map_cons, projectToSEvent, History.complete, hany]
            cases rest.any fun e' => decide (e'.proc = p) <;>
              simp [projectToSEvent, ih]
      have hnth_map : ∀ (q : P) (L : SingleObjHist P Op Resp) (n : ℕ),
          History.nthProcPos q (L.map (projectToSEvent p₀ decode)) n =
            History.nthProcPos q L n := by
        intro q L
        dsimp only [History.nthProcPos]
        induction L with
        | nil => intro _; rfl
        | cons e rest ih =>
          intro n
          cases n with
          | zero =>
            simp only [List.map_cons, List.nthFilterPos, projectToSEvent_proc]
            by_cases h : e.proc = q <;> simp [h, ih]
          | succ n' =>
            simp only [List.map_cons, List.nthFilterPos, projectToSEvent_proc]
            by_cases h : e.proc = q <;> simp [h, ih]
      obtain ⟨calls, hcalls⟩ := Impl.exists_calls_of_isLinearizationOf
        ⟨H', ⟨R, hR, hH'_eq, hwf'⟩, hSeq, hMem, hEq, hPrec⟩
      have hcalls_restr : ∀ c ∈ calls,
          (c.proc = p₀ ∧ c.op = opTest) ∨ (c.proc = p₁ ∧ c.op = opSet) := by
        intro c hc
        have hmem_S : Event.inv c.proc c.obj c.op ∈ History.procSubhistory
            (f (xs.map (liftToSAction opTest opSet))) c.proc := by
          refine List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩
          rw [hcalls, List.mem_flatMap]
          exact ⟨c, hc, by simp [OpCall.toEvents]⟩
        rw [← hEq c.proc, History.procSubhistory_complete, hH'_eq,
          History.procSubhistory_append] at hmem_S
        rcases List.mem_append.mp (History.mem_of_mem_complete hmem_S) with hm_H | hm_R
        · have hinv_mem : ∀ {ys d}, (Itos.lts (tosCanInvoke p₀ p₁)).MTr Itos.initConfig ys d →
              ∀ e' ∈ I.objHistory (ys.map (liftToSAction opTest opSet)),
                ∀ q op', e' = .inv q () op' →
                  (q = p₀ ∧ op' = opTest) ∨ (q = p₁ ∧ op' = opSet) := by
            intro ys
            induction ys using List.reverseRecOn with
            | nil => intro _ h' _ hm; cases h'; cases hm
            | append_singleton ys a ih =>
              intro d h' e' hm q op' heq'
              obtain ⟨da, ha, hsingle⟩ := (LTS.MTr.append_iff _).mp h'
              cases hsingle with
              | stepL ht hrfl =>
                cases hrfl
                have hpm := hlift_init ▸ hlift_mTr ha
                have hh : I.objHistory ((ys ++ [a]).map (liftToSAction opTest opSet)) =
                    I.objHistory (ys.map (liftToSAction opTest opSet)) ++
                      I.stepEvents (liftToSConfig opTest opSet da)
                        (liftToSAction opTest opSet a) := by
                  rw [List.map_append, List.map_singleton]
                  exact Impl.objHistory_append_singleton hpm (hlift_tr ht)
                rw [hh] at hm
                rcases List.mem_append.mp hm with hm1 | hm2
                · exact ih ha e' hm1 q op' heq'
                · cases a with
                  | invoke p op'' =>
                    obtain ⟨_, hcan, _⟩ := ht
                    cases op'' with
                    | test =>
                      have hp0 : p = p₀ := by
                        rcases hcan with ⟨h1, _, _⟩ | ⟨_, _, h3⟩
                        · exact h1
                        · cases h3
                      dsimp only [liftToSAction] at hm2
                      rw [Impl.stepEvents_invoke] at hm2
                      cases hres : (I.onInvoke p (liftToSConfig opTest opSet da |>.proc p).state
                          opTest).resp with
                      | none =>
                        rw [hres, List.mem_singleton] at hm2
                        rw [hm2] at heq'
                        injection heq' with hq _ hop; subst hq hop; exact Or.inl ⟨hp0, rfl⟩
                      | some _ =>
                        rw [hres] at hm2
                        rcases List.mem_cons.mp hm2 with rfl | hm3
                        · injection heq' with hq _ hop; subst hq hop; exact Or.inl ⟨hp0, rfl⟩
                        · rw [List.mem_singleton.mp hm3] at heq'; cases heq'
                    | set =>
                      have hp1 : p = p₁ := by
                        rcases hcan with ⟨_, _, h3⟩ | ⟨h1, _, _⟩
                        · cases h3
                        · exact h1
                      dsimp only [liftToSAction] at hm2
                      rw [Impl.stepEvents_invoke] at hm2
                      cases hres : (I.onInvoke p (liftToSConfig opTest opSet da |>.proc p).state
                          opSet).resp with
                      | none =>
                        rw [hres, List.mem_singleton] at hm2
                        rw [hm2] at heq'
                        injection heq' with hq _ hop; subst hq hop; exact Or.inr ⟨hp1, rfl⟩
                      | some _ =>
                        rw [hres] at hm2
                        rcases List.mem_cons.mp hm2 with rfl | hm3
                        · injection heq' with hq _ hop; subst hq hop; exact Or.inr ⟨hp1, rfl⟩
                        · rw [List.mem_singleton.mp hm3] at heq'; cases heq'
                  | step p m? =>
                    dsimp only [liftToSAction] at hm2
                    rw [Impl.stepEvents_step] at hm2
                    cases hpd : ((liftToSConfig opTest opSet da).proc p).pending with
                    | none => simp [hpd] at hm2
                    | some _ =>
                      cases hres : (I.onStep p
                          ((liftToSConfig opTest opSet da).proc p).state m?).resp with
                      | none => simp [hpd, hres] at hm2
                      | some _ =>
                        simp only [hpd, hres, List.mem_singleton] at hm2
                        rw [hm2] at heq'; cases heq'
          exact hinv_mem hmtr _ (List.mem_filter.mp hm_H).1 c.proc c.op (by cases c.obj; rfl)
        · have := hR _ (List.mem_filter.mp hm_R).1; simp at this
      let mapCall : OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp) →
          OpCall P (fun _ : Unit => ToSOp) (fun _ : Unit => ToSResp) := fun c =>
        ⟨c.proc, (), if c.proc = p₀ then .test else .set,
          if c.proc = p₀ then .testVal (decode c.res) else .setDone⟩
      have hmap_calls_gen : ∀ l : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
          (l.flatMap OpCall.toEvents).map (projectToSEvent p₀ decode) =
            (l.map mapCall).flatMap OpCall.toEvents := by
        intro l
        induction l with
        | nil => rfl
        | cons c rest ih =>
          cases c.obj
          simp [List.flatMap_cons, OpCall.toEvents, projectToSEvent, mapCall, ih]
      have hmap_calls : ftos xs = (calls.map mapCall).flatMap OpCall.toEvents := by
        dsimp only [ftos]
        rw [hcalls]
        exact hmap_calls_gen calls
      have hmem_tos : ftos xs ∈ (tosSpec P).allowed := by
        rw [hmap_calls, mem_tosSpec_flatMap_iff]
        intro i hi
        have hi' : i < calls.length := by simpa using hi
        simp only [List.getElem_map, mapCall]
        by_cases h0 : calls[i].proc = p₀
        · simp only [h0, ↓reduceIte]
          have hdec_i := hdecode calls (hcalls ▸ hMem) hcalls_restr i hi' h0
          congr 1
          rw [hdec_i, ← List.map_take, List.any_map]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, Function.comp_def]
          constructor <;> rintro ⟨c, hc, hcp⟩ <;> refine ⟨c, hc, ?_⟩
          · rcases hcalls_restr c (List.mem_of_mem_take hc) with ⟨hcp0, _⟩ | ⟨hcp1, _⟩
            · simp [hcp0, hne] at hcp
            · simp [hcp1, hne.symm]
          · rcases hcalls_restr c (List.mem_of_mem_take hc) with ⟨hcp0, _⟩ | ⟨hcp1, _⟩
            · simp [hcp0] at hcp
            · simp [hcp1]
        · simp [h0]
      refine ⟨H'.map (projectToSEvent p₀ decode),
        ⟨R.map (projectToSEvent p₀ decode), ?_, ?_, ?_⟩,
        projectToSEvent_isSequential p₀ decode hSeq, hmem_tos, ?_, ?_⟩
      · intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        rw [projectToSEvent_isResp]
        exact hR e' he'
      · rw [hH'_eq, List.map_append, hobj_eq]
      · intro q
        rw [hproc_map]
        exact projectToSEvent_isSequential p₀ decode (hwf' q)
      · intro q
        rw [hcomplete_map, hproc_map, hproc_map, hEq q]
      · intro e₀ e₁ hc₀ hc₁ hp
        have hcomp_iff : ∀ e, History.IsCompletedOp (H'.map (projectToSEvent p₀ decode)) e ↔
            History.IsCompletedOp H' e := fun e => by
          simp only [History.IsCompletedOp, History.respPos, hnth_map]
        have hprec_iff : ∀ (L : SingleObjHist P Op Resp) e₀ e₁,
            History.prec (L.map (projectToSEvent p₀ decode)) e₀ e₁ ↔
              History.prec L e₀ e₁ := fun L e₀ e₁ => by
          simp only [History.prec, History.respPos, History.invPos, hnth_map]
        rw [hprec_iff]
        exact hPrec e₀ e₁ ((hcomp_iff e₀).mp hc₀) ((hcomp_iff e₁).mp hc₁)
          ((hprec_iff H' e₀ e₁).mp hp)
    · intro xs ys hxs hys hpre
      exact (hfpre _ _ ⟨_, hlift_init ▸ hlift_mTr hxs.choose_spec⟩
        ⟨_, hlift_init ▸ hlift_mTr hys.choose_spec⟩ (hpre.map _)).map _
  exact no_oneResilient_lockFree_stronglyLinearizable_tos (I := Itos) hne ⟨hlf_tos, hsl_tos⟩

/-! ### Corollary 1 (`cor:OO`): SWSR registers, max-registers, snapshots, and counters -/

/-- Operations of a max-register storing values in `ℕ`. -/
inductive MaxRegOp where
  /-- Read the current maximum value. -/
  | readMax
  /-- Update the max-register with value `val`. -/
  | writeMax (val : ℕ)
  deriving @[expose] DecidableEq

/-- Responses of a max-register storing values in `ℕ`. -/
inductive MaxRegResp where
  /-- Value returned by `readMax`. -/
  | readVal (val : ℕ)
  /-- Acknowledgement returned by `writeMax`. -/
  | writeAck
  deriving @[expose] DecidableEq

/-- Sequential state transition of a max-register (initial value `0`). -/
@[expose]
def maxRegStep (cur : ℕ) : MaxRegOp → ℕ × MaxRegResp
  | .readMax => (cur, .readVal cur)
  | .writeMax v => (max cur v, .writeAck)

/-- Sequential specification of a max-register (initial value `0`). -/
def maxRegSpec (P : Type*) : SingleObjSpec P MaxRegOp MaxRegResp :=
  SeqSpec.ofMachine () 0 maxRegStep

/-- Operations of a snapshot object over component index type `ι` and value type `V`. -/
inductive SnapshotOp (ι V : Type*) where
  /-- Atomically scan all components. -/
  | scan
  /-- Update component `idx` to `val`. -/
  | update (idx : ι) (val : V)

/-- Responses of a snapshot object over component index type `ι` and value type `V`. -/
inductive SnapshotResp (ι V : Type*) where
  /-- Vector of all component values returned by `scan`. -/
  | scanVal (vec : ι → V)
  /-- Acknowledgement returned by `update`. -/
  | updateAck

/-- Sequential state transition of an atomic snapshot object. -/
@[expose]
def snapshotStep {ι V : Type*} [DecidableEq ι] (cur : ι → V) :
    SnapshotOp ι V → (ι → V) × SnapshotResp ι V
  | .scan => (cur, .scanVal cur)
  | .update i v => (Function.update cur i v, .updateAck)

/-- Sequential specification of an atomic snapshot object with initial component value `v₀`. -/
def snapshotSpec (P ι V : Type*) [DecidableEq ι] (v₀ : V) :
    SingleObjSpec P (SnapshotOp ι V) (SnapshotResp ι V) :=
  SeqSpec.ofMachine () (fun _ => v₀) snapshotStep

/-- Operations of an increment/read counter (initial value `0`). -/
inductive CounterOp where
  /-- Read the current counter value. -/
  | read
  /-- Increment the counter by `1`. -/
  | inc
  deriving @[expose] DecidableEq

/-- Responses of an increment/read counter. -/
inductive CounterResp where
  /-- Value returned by `read`. -/
  | readVal (val : ℕ)
  /-- Acknowledgement returned by `inc`. -/
  | incAck
  deriving @[expose] DecidableEq

/-- Sequential state transition of a counter (initial value `0`). -/
@[expose]
def counterStep (cur : ℕ) : CounterOp → ℕ × CounterResp
  | .read => (cur, .readVal cur)
  | .inc => (cur + 1, .incAck)

/-- Sequential specification of a counter (initial value `0`). -/
def counterSpec (P : Type*) : SingleObjSpec P CounterOp CounterResp :=
  SeqSpec.ofMachine () 0 counterStep

private lemma evalMachine_binary_reduction {St : Type*} (st0 st1 : St)
    (step : St → Op → St × Resp) (opTest opSet : Op) (decode : Resp → Bool)
    (p₀ p₁ : P) (hne : p₀ ≠ p₁)
    (ht0 : (step st0 opTest).1 = st0 ∧ decode (step st0 opTest).2 = false)
    (ht1 : (step st1 opTest).1 = st1 ∧ decode (step st1 opTest).2 = true)
    (hs0 : (step st0 opSet).1 = st1)
    (hs1 : (step st1 opSet).1 = st1) :
    ∀ (calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))),
      calls.flatMap OpCall.toEvents ∈ (SeqSpec.ofMachine () st0 step).allowed →
      (∀ c ∈ calls, (c.proc = p₀ ∧ c.op = opTest) ∨ (c.proc = p₁ ∧ c.op = opSet)) →
      ∀ i (hi : i < calls.length), calls[i].proc = p₀ →
        decode calls[i].res = (calls.take i).any (fun c => decide (c.proc = p₁)) := by
  have aux : ∀ (b : Bool) (calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))),
      SeqSpec.evalMachine () step (if b then st1 else st0) (calls.flatMap OpCall.toEvents) →
      (∀ c ∈ calls, (c.proc = p₀ ∧ c.op = opTest) ∨ (c.proc = p₁ ∧ c.op = opSet)) →
      ∀ i (hi : i < calls.length), calls[i].proc = p₀ →
        decode calls[i].res = (b || (calls.take i).any (fun c => decide (c.proc = p₁))) := by
    intro b calls
    induction calls generalizing b with
    | nil => intro _ _ i hi; cases hi
    | cons c rest ih =>
      intro heval hrestr i hi hp0
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
        SeqSpec.evalMachine] at heval
      obtain ⟨hx₁, hx₂, _, hres, hrest⟩ := heval
      cases hx₁; cases hx₂
      rcases hrestr c List.mem_cons_self with ⟨hcp0, hcop⟩ | ⟨hcp1, hcop⟩
      · cases i with
        | zero =>
          rw [List.getElem_cons_zero] at hp0 ⊢
          rw [List.take_zero, List.any_nil, Bool.or_false, ← hres, hcop]
          cases b
          · exact ht0.2
          · exact ht1.2
        | succ j =>
          have hst_eq : (step (if b then st1 else st0) c.op).1 = if b then st1 else st0 := by
            rw [hcop]; cases b
            · exact ht0.1
            · exact ht1.1
          rw [hst_eq] at hrest
          have hih := ih b hrest (fun x hx => hrestr x (List.mem_cons_of_mem _ hx)) j
            (by simpa using hi) (by simpa using hp0)
          simpa [List.take_succ_cons, List.any_cons, hcp0, hne] using hih
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hp0
          exact absurd (hp0.symm.trans hcp1) hne
        | succ j =>
          have hst_eq : (step (if b then st1 else st0) c.op).1 = if true then st1 else st0 := by
            rw [hcop]; cases b
            · exact hs0
            · exact hs1
          rw [hst_eq] at hrest
          have hih := ih true hrest (fun x hx => hrestr x (List.mem_cons_of_mem _ hx)) j
            (by simpa using hi) (by simpa using hp0)
          simpa [List.take_succ_cons, List.any_cons, hcp1] using hih
  intro calls hmem hrestr i hi hp0
  have h := aux false calls (by simpa [SeqSpec.mem_ofMachine_allowed] using hmem) hrestr i hi hp0
  simpa using h

/-- **Corollary `cor:OO` (SWSR register)**: for any nontrivial value type `V` (`v₀ ≠ v₁`) and
distinct reader `p₀` and writer `p₁`, there is no 1-resilient lock-free strongly linearizable
implementation of a SWSR register. -/
theorem no_oneResilient_lockFree_stronglyLinearizable_swsr [Fintype P] {V : Type*}
    {v₀ v₁ : V} (hv : v₀ ≠ v₁) {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    (I : Impl P M S (RegOp V) (RegResp V)) :
    ¬ (I.IsOneResilientLockFree (swsrCanInvoke p₀ p₁) ∧
      I.IsStronglyLinearizable (swsrCanInvoke p₀ p₁) (regSpec P V v₀)) := by
  classical
  let decode : RegResp V → Bool
    | .readVal v => decide (v ≠ v₀)
    | .writeAck => false
  refine no_oneResilient_lockFree_stronglyLinearizable_of_tos_reduction hne
    .read (.write v₁) decode (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) ?_ I
  intro calls hmem hrestr i hi hp0
  rw [mem_regSpec_flatMap_iff] at hmem
  have hspec := hmem i hi
  have hop0 : calls[i].op = .read := by
    rcases hrestr calls[i] (List.getElem_mem hi) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd (hp0.symm.trans h) hne
  rw [hop0] at hspec
  rw [hspec]
  have hval : ∀ (b : Bool)
      (l : List (OpCall P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V))),
      (∀ c ∈ l, (c.proc = p₀ ∧ c.op = .read) ∨ (c.proc = p₁ ∧ c.op = .write v₁)) →
      regValAfter (if b then v₁ else v₀) l =
        if (b || l.any (fun c => decide (c.proc = p₁))) then v₁ else v₀ := by
    intro b l
    induction l generalizing b with
    | nil => intro _; simp
    | cons c rest ih =>
      intro hl
      rcases hl c List.mem_cons_self with ⟨hcp0, hcop⟩ | ⟨hcp1, hcop⟩
      · simp only [regValAfter_cons, hcop, regStep_read, List.any_cons, hcp0, hne, decide_false,
          Bool.false_or]
        exact ih b (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      · simp only [regValAfter_cons, hcop, regStep_write, List.any_cons, hcp1, decide_true,
          Bool.true_or, Bool.or_true]
        simpa using ih true (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have htake := hval false (calls.take i) (fun x hx => hrestr x (List.mem_of_mem_take hx))
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at htake
  rw [htake]
  cases (calls.take i).any (fun c => decide (c.proc = p₁)) <;> simp [decode, hv.symm]

/-- **Corollary `cor:OO` (Max-register)**: for any `p₀ ≠ p₁`, there is no 1-resilient lock-free
strongly linearizable implementation of a max-register. -/
theorem no_oneResilient_lockFree_stronglyLinearizable_maxReg [Fintype P]
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (I : Impl P M S MaxRegOp MaxRegResp) :
    ¬ (I.IsOneResilientLockFree (fun _ _ _ => True) ∧
      I.IsStronglyLinearizable (fun _ _ _ => True) (maxRegSpec P)) := by
  let decode : MaxRegResp → Bool
    | .readVal n => decide (n ≠ 0)
    | .writeAck => false
  refine no_oneResilient_lockFree_stronglyLinearizable_of_tos_reduction hne
    .readMax (.writeMax 1) decode trivial trivial ?_ I
  exact evalMachine_binary_reduction 0 1 maxRegStep .readMax (.writeMax 1) decode p₀ p₁ hne
    ⟨rfl, by simp [decode, maxRegStep]⟩ ⟨rfl, by simp [decode, maxRegStep]⟩ rfl rfl

/-- **Corollary `cor:OO` (Snapshot)**: for any nonempty component type `ι`, nontrivial value type
`V` (`v₀ ≠ v₁`), and distinct `p₀ ≠ p₁`, there is no 1-resilient lock-free strongly linearizable
implementation of an atomic snapshot object. -/
theorem no_oneResilient_lockFree_stronglyLinearizable_snapshot [Fintype P] {ι V : Type*}
    [Nonempty ι] [DecidableEq ι] {v₀ v₁ : V} (hv : v₀ ≠ v₁)
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (I : Impl P M S (SnapshotOp ι V) (SnapshotResp ι V)) :
    ¬ (I.IsOneResilientLockFree (fun _ _ _ => True) ∧
      I.IsStronglyLinearizable (fun _ _ _ => True) (snapshotSpec P ι V v₀)) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let st0 : ι → V := fun _ => v₀
  let st1 : ι → V := Function.update st0 i₀ v₁
  let decode : SnapshotResp ι V → Bool
    | .scanVal f => decide (f i₀ ≠ v₀)
    | .updateAck => false
  refine no_oneResilient_lockFree_stronglyLinearizable_of_tos_reduction hne
    .scan (.update i₀ v₁) decode trivial trivial ?_ I
  refine evalMachine_binary_reduction st0 st1 snapshotStep .scan (.update i₀ v₁) decode p₀ p₁ hne
    ⟨rfl, by simp [decode, snapshotStep, st0]⟩
    ⟨rfl, by simp [decode, snapshotStep, st1, hv.symm]⟩ rfl ?_
  funext j
  by_cases hj : j = i₀ <;> simp [snapshotStep, st1, hj]

/-- **Corollary `cor:OO` (Counter)**: for any `p₀ ≠ p₁`, there is no 1-resilient lock-free
strongly linearizable implementation of a counter. -/
theorem no_oneResilient_lockFree_stronglyLinearizable_counter [Fintype P]
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (I : Impl P M S CounterOp CounterResp) :
    ¬ (I.IsOneResilientLockFree (fun _ _ _ => True) ∧
      I.IsStronglyLinearizable (fun _ _ _ => True) (counterSpec P)) := by
  let decode : CounterResp → Bool
    | .readVal n => decide (n ≠ 0)
    | .incAck => false
  refine no_oneResilient_lockFree_stronglyLinearizable_of_tos_reduction hne
    .read .inc decode trivial trivial ?_ I
  have aux : ∀ (k : ℕ)
      (calls : List (OpCall P (fun _ : Unit => CounterOp) (fun _ : Unit => CounterResp))),
      SeqSpec.evalMachine () counterStep k (calls.flatMap OpCall.toEvents) →
      (∀ c ∈ calls, (c.proc = p₀ ∧ c.op = .read) ∨ (c.proc = p₁ ∧ c.op = .inc)) →
      ∀ i (hi : i < calls.length), calls[i].proc = p₀ →
        decode calls[i].res =
          (decide (k ≠ 0) || (calls.take i).any (fun c => decide (c.proc = p₁))) := by
    intro k calls
    induction calls generalizing k with
    | nil => intro _ _ i hi; cases hi
    | cons c rest ih =>
      intro heval hrestr i hi hp0
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
        SeqSpec.evalMachine] at heval
      obtain ⟨hx₁, hx₂, _, hres, hrest⟩ := heval
      cases hx₁; cases hx₂
      rcases hrestr c List.mem_cons_self with ⟨hcp0, hcop⟩ | ⟨hcp1, hcop⟩
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.take_zero, List.any_nil, Bool.or_false]
          rw [← hres, hcop]; rfl
        | succ j =>
          rw [hcop] at hrest
          have hih := ih k hrest (fun x hx => hrestr x (List.mem_cons_of_mem _ hx)) j
            (by simpa using hi) (by simpa using hp0)
          simpa [List.take_succ_cons, List.any_cons, hcp0, hne] using hih
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hp0
          exact absurd (hp0.symm.trans hcp1) hne
        | succ j =>
          rw [hcop] at hrest
          have hih := ih (k + 1) hrest (fun x hx => hrestr x (List.mem_cons_of_mem _ hx)) j
            (by simpa using hi) (by simpa using hp0)
          simpa [List.take_succ_cons, List.any_cons, hcp1] using hih
  intro calls hmem hrestr i hi hp0
  have h := aux 0 calls (by simpa [counterSpec, SeqSpec.mem_ofMachine_allowed] using hmem)
    hrestr i hi hp0
  simpa using h

/-- **Corollary `cor:OO`** (`main.tex:1207-1215`, combined statement for all `n ≥ 2`):
in an asynchronous message-passing system of `n ≥ 2` processes, there is no 1-resilient lock-free
strongly linearizable implementation of SWSR registers, max-registers, snapshots, or counters. -/
theorem cor_other_objects {n : ℕ} (hn : 2 ≤ n) :
    (∀ (I : Impl (Fin n) M S (RegOp Bool) (RegResp Bool)),
      ¬ (I.IsOneResilientLockFree (swsrCanInvoke ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
        I.IsStronglyLinearizable (swsrCanInvoke ⟨0, by omega⟩ ⟨1, by omega⟩)
          (regSpec (Fin n) Bool false))) ∧
    (∀ (I : Impl (Fin n) M S MaxRegOp MaxRegResp),
      ¬ (I.IsOneResilientLockFree (fun _ _ _ => True) ∧
        I.IsStronglyLinearizable (fun _ _ _ => True) (maxRegSpec (Fin n)))) ∧
    (∀ (I : Impl (Fin n) M S (SnapshotOp (Fin n) Bool) (SnapshotResp (Fin n) Bool)),
      ¬ (I.IsOneResilientLockFree (fun _ _ _ => True) ∧
        I.IsStronglyLinearizable (fun _ _ _ => True)
          (snapshotSpec (Fin n) (Fin n) Bool false))) ∧
    (∀ (I : Impl (Fin n) M S CounterOp CounterResp),
      ¬ (I.IsOneResilientLockFree (fun _ _ _ => True) ∧
        I.IsStronglyLinearizable (fun _ _ _ => True) (counterSpec (Fin n)))) :=
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  ⟨fun I => no_oneResilient_lockFree_stronglyLinearizable_swsr (v₁ := true) (by decide) hne I,
   fun I => no_oneResilient_lockFree_stronglyLinearizable_maxReg hne I,
   fun I => no_oneResilient_lockFree_stronglyLinearizable_snapshot (v₁ := true) (by decide) hne I,
   fun I => no_oneResilient_lockFree_stronglyLinearizable_counter hne I⟩

end Reductions

end Papers.arxiv_2108_01651
