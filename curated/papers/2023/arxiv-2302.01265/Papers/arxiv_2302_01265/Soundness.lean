module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Soares, Mário Pereira, "A Framework
   for the Automated Verification of Algebraic Effects and Handlers (extended version)",
   arXiv:2302.01265, https://arxiv.org/abs/2302.01265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01265.Defs

/-!
# Soundness of Protocol-Based Verification via Defunctionalized Continuations

This module proves the core soundness metatheorems for the verification methodology of
Tiago Soares and Mário Pereira (`arXiv:2302.01265`, Sections 3–4 and Appendix A Fig. 3):

## Main results

- `clientWP_iff_stateTransitionHoare`, `clientVerifies_iff_stateTransitionHoare`:
  exact equivalence between protocol client verification (`ClientWP` / `ClientVerifies`,
  Section 4.1) and demonic Hoare logic (`Cslib.DataStructure.StateTransitionSpec.Hoare`) on
  `Protocol.toStateTransitionSpec`.
- `branchVerifies_embedInBranch_bind`, `runBranch_embedInBranch_bind`: compositional
  verification and execution rules for embedding outer-effectful computations inside a
  handler branch.
- `runBranch_sound`: soundness of the defunctionalized one-shot continuation contract
  (`val continue`, Section 4.3) for any handler branch.
- `deepHandler_soundness`: main soundness theorem (Section 4, Fig. 3) proving that verifying
  client and server VCs guarantees one-shot continuation safety (no
  `HandlerError.continuationAlreadyResumed`), outer protocol compliance, and the handler
  invariant `try_ensures` under true deep-handler execution (`handleDeep`).
- `deepHandler_soundness_closed`, `deepHandler_soundness_with_frame`: closed-program and
  unmodified-state frame specializations directly constraining `runClosed (handleDeep H c) s₀`.
- `double_continue_fails_branchVerifies`, `double_continue_runtime_error`,
  `protocol_post_violation_breaks_handler_inv`: sharpness theorems showing that both the
  `_valid` one-shot guard and the protocol postcondition check are indispensable.
- `nonTailResumptive_soundness_witness`, `aborting_handler_soundness_witness`:
  unconditional non-degenerate witnesses covering non-tail-resumptive and aborting handlers.
-/

public section

namespace Papers.arxiv_2302_01265

universe u v v' w

/-! ### Equivalence of Client Verification and `StateTransitionSpec.Hoare` -/

/-- Client verification under protocol `P` (`ClientWP`) is equivalent to demonic Hoare logic
(`Cslib.DataStructure.StateTransitionSpec.Hoare`) on `P.toStateTransitionSpec`. -/
theorem clientWP_iff_stateTransitionHoare {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (Post : σ → α → Prop) (c : EffComp σ E α) (s₀ : σ) :
    ClientWP P Post c s₀ ↔
      (P.toStateTransitionSpec).Hoare (· = s₀) (toStateClient P c) (fun a s' => Post s' a) := by
  let D := P.toStateTransitionSpec
  constructor
  · intro hwp s hs
    cases hs
    induction c generalizing s₀ with
    | pure a =>
      rw [Cslib.FreeM.pure_eq_pure, clientWP_pure] at hwp
      rw [Cslib.FreeM.pure_eq_pure, toStateClient_pure]
      refine ⟨Cslib.DataStructure.StateTransitionSpec.DemonicValid.pure (D := D) s₀ a,
        fun v s' tr hrun => ?_⟩
      obtain ⟨rfl, rfl, _⟩ :=
        (Cslib.DataStructure.StateTransitionSpec.clientRun_pure_iff
          (D := D) s₀ a v s' tr).mp hrun
      exact hwp
    | liftBind op k ih =>
      cases op with
      | state sop =>
        cases sop with
        | get =>
          rw [clientWP_liftBind_get] at hwp
          rw [toStateClient_liftBind_get]
          have ih' := ih s₀ s₀ hwp
          refine ⟨Cslib.DataStructure.StateTransitionSpec.DemonicValid.liftBind
              (D := D) StateEffOp.get (fun x => toStateClient P (k x)) trivial ?_,
              fun v s' tr hrun => ?_⟩
          · intro s' a hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact ih'.1
          · obtain ⟨_, a, s₁, tr', hstep, hrest, _⟩ :=
              (Cslib.DataStructure.StateTransitionSpec.clientRun_liftBind_iff
                (D := D) s₀ StateEffOp.get (fun x => toStateClient P (k x)) v s' tr).mp hrun
            rcases hstep with ⟨rfl, rfl⟩
            exact ih'.2 v s' tr' hrest
        | set s₁ =>
          rw [clientWP_liftBind_set] at hwp
          rw [toStateClient_liftBind_set]
          have ih' := ih .unit s₁ hwp
          refine ⟨Cslib.DataStructure.StateTransitionSpec.DemonicValid.liftBind
              (D := D) (StateEffOp.set s₁) (fun u => toStateClient P (k u)) trivial ?_,
              fun v s' tr hrun => ?_⟩
          · intro s' a hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact ih'.1
          · obtain ⟨_, a, s₂, tr', hstep, hrest, _⟩ :=
              (Cslib.DataStructure.StateTransitionSpec.clientRun_liftBind_iff
                (D := D) s₀ (StateEffOp.set s₁) (fun u => toStateClient P (k u)) v s' tr).mp hrun
            rcases hstep with ⟨rfl, rfl⟩
            exact ih'.2 v s' tr' hrest
      | eff e =>
        rw [clientWP_liftBind_eff_iff] at hwp
        rw [toStateClient_liftBind_eff]
        refine ⟨Cslib.DataStructure.StateTransitionSpec.DemonicValid.liftBind
            (D := D) (StateEffOp.eff _ e) (fun r => toStateClient P (k r)) hwp.1
            (fun s' a hstep => (ih a s' (hwp.2 s' a hstep)).1), fun v s' tr hrun => ?_⟩
        obtain ⟨_, a, s₁, tr', hstep, hrest, _⟩ :=
          (Cslib.DataStructure.StateTransitionSpec.clientRun_liftBind_iff
            (D := D) s₀ (StateEffOp.eff _ e) (fun r => toStateClient P (k r)) v s' tr).mp hrun
        exact (ih a s₁ (hwp.2 s₁ a hstep)).2 v s' tr' hrest
  · intro hhoare
    induction c generalizing s₀ with
    | pure a =>
      have ⟨_, hpost⟩ := hhoare s₀ rfl
      rw [Cslib.FreeM.pure_eq_pure, toStateClient_pure] at hpost
      rw [Cslib.FreeM.pure_eq_pure, clientWP_pure]
      exact hpost a s₀ [] (Cslib.DataStructure.StateTransitionSpec.ClientRun.pure (D := D) s₀ a)
    | liftBind op k ih =>
      cases op with
      | state sop =>
        cases sop with
        | get =>
          rw [clientWP_liftBind_get]
          apply ih s₀ s₀
          intro s hs
          cases hs
          have ⟨hdv, hpost⟩ := hhoare s₀ rfl
          rw [toStateClient_liftBind_get] at hdv hpost
          obtain ⟨_, hcont⟩ :=
            (Cslib.DataStructure.StateTransitionSpec.demonicValid_liftBind_iff
              (D := D) s₀ StateEffOp.get (fun x => toStateClient P (k x))).mp hdv
          refine ⟨hcont s₀ s₀ ⟨rfl, rfl⟩, fun v s' tr hrun => ?_⟩
          exact hpost v s' _
            (Cslib.DataStructure.StateTransitionSpec.ClientRun.liftBind
              (D := D) StateEffOp.get (fun x => toStateClient P (k x)) s₀ trivial ⟨rfl, rfl⟩ hrun)
        | set s₁ =>
          rw [clientWP_liftBind_set]
          apply ih .unit s₁
          intro s hs
          cases hs
          have ⟨hdv, hpost⟩ := hhoare s₀ rfl
          rw [toStateClient_liftBind_set] at hdv hpost
          obtain ⟨_, hcont⟩ :=
            (Cslib.DataStructure.StateTransitionSpec.demonicValid_liftBind_iff
              (D := D) s₀ (StateEffOp.set s₁) (fun u => toStateClient P (k u))).mp hdv
          refine ⟨hcont s₁ .unit ⟨rfl, rfl⟩, fun v s' tr hrun => ?_⟩
          exact hpost v s' _
            (Cslib.DataStructure.StateTransitionSpec.ClientRun.liftBind
              (D := D) (StateEffOp.set s₁)
              (fun u => toStateClient P (k u)) .unit trivial ⟨rfl, rfl⟩ hrun)
      | eff e =>
        rw [clientWP_liftBind_eff_iff]
        have ⟨hdv, hpost⟩ := hhoare s₀ rfl
        rw [toStateClient_liftBind_eff] at hdv hpost
        obtain ⟨hvalid, hcont⟩ :=
          (Cslib.DataStructure.StateTransitionSpec.demonicValid_liftBind_iff
            (D := D) s₀ (StateEffOp.eff _ e) (fun r => toStateClient P (k r))).mp hdv
        refine ⟨hvalid, fun s' r hstep => ih r s' fun s hs => ?_⟩
        cases hs
        refine ⟨hcont s' r hstep, fun v s₂ tr hrun => ?_⟩
        exact hpost v s₂ _
          (Cslib.DataStructure.StateTransitionSpec.ClientRun.liftBind
            (D := D) (StateEffOp.eff _ e)
            (fun r => toStateClient P (k r)) r hvalid hstep hrun)

/-- Global-protocol client verification (`ClientVerifies (fun _ => P)`) agrees with
`StateTransitionSpec.Hoare` over every initial state `s₀` satisfying `Pre s₀`. -/
theorem clientVerifies_iff_stateTransitionHoare {σ : Type u} {E : Type u → Type v} {α : Type w}
    (P : Protocol σ E) (Pre : σ → Prop) (c : EffComp σ E α) (Post : σ → σ → α → Prop) :
    ClientVerifies (fun _ => P) Pre c Post ↔
      ∀ s₀, Pre s₀ →
        (P.toStateTransitionSpec).Hoare (· = s₀) (toStateClient P c)
          (fun a s' => Post s₀ s' a) := by
  rw [clientVerifies_iff]
  exact forall_congr' fun s₀ => imp_congr_right fun _ =>
    clientWP_iff_stateTransitionHoare P (Post s₀) c s₀

/-! ### Compositional Rules for Handler Branches -/

/-- Postcondition monotonicity for `BranchVerifies`. -/
theorem BranchVerifies.mono {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    {Q : Protocol σ G} {kspec : ContSpec σ ι β} {BPost BPost' : σ → β → Prop}
    {b : HandlerComp σ G ι β β} {v : Bool} {s : σ}
    (h : BranchVerifies Q kspec BPost b v s) (himp : ∀ s' r, BPost s' r → BPost' s' r) :
    BranchVerifies Q kspec BPost' b v s := by
  induction b generalizing v s with
  | pure r =>
    rw [Cslib.FreeM.pure_eq_pure, branchVerifies_pure] at h ⊢
    exact himp s r h
  | liftBind op rest ih =>
    cases op with
    | state sop =>
      cases sop with
      | get =>
        rw [branchVerifies_liftBind_get] at h ⊢
        exact ih s h
      | set s' =>
        rw [branchVerifies_liftBind_set] at h ⊢
        exact ih .unit h
    | outer g =>
      rw [branchVerifies_liftBind_outer_iff] at h ⊢
      exact ⟨h.1, fun s' r hpost => ih r (h.2 s' r hpost)⟩
    | cont cop =>
      cases cop with
      | continueOp reply =>
        rw [branchVerifies_liftBind_continue_iff] at h ⊢
        exact ⟨h.1, h.2.1, fun s' res hpost => ih res (h.2.2 s' res hpost)⟩

/-- Verifying an outer-effectful subcomputation `embedInBranch m` sequenced before `rest`
inside a handler branch reduces to `ClientWP Q Mid m s` followed by `BranchVerifies` on `rest`. -/
theorem branchVerifies_embedInBranch_bind {σ : Type u} {G : Type u → Type v'}
    {ι β γ : Type u}
    {Q : Protocol σ G} {kspec : ContSpec σ ι β} {Mid : σ → γ → Prop} {BPost : σ → β → Prop}
    {m : EffComp σ G γ} {rest : γ → HandlerComp σ G ι β β} {v : Bool} {s : σ}
    (hm : ClientWP Q Mid m s)
    (hrest : ∀ s' a, Mid s' a → BranchVerifies Q kspec BPost (rest a) v s') :
    BranchVerifies Q kspec BPost (embedInBranch m >>= rest) v s := by
  induction m generalizing s with
  | pure a =>
    rw [Cslib.FreeM.pure_eq_pure, clientWP_pure] at hm
    rw [Cslib.FreeM.pure_eq_pure, embedInBranch_pure, pure_bind]
    exact hrest s a hm
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get =>
        rw [clientWP_liftBind_get] at hm
        rw [embedInBranch_liftBind_state]
        change BranchVerifies Q kspec BPost
          (.liftBind (.state .get) fun x => embedInBranch (k x) >>= rest) v s
        rw [branchVerifies_liftBind_get]
        exact ih s hm
      | set s' =>
        rw [clientWP_liftBind_set] at hm
        rw [embedInBranch_liftBind_state]
        change BranchVerifies Q kspec BPost
          (.liftBind (.state (.set s')) fun x => embedInBranch (k x) >>= rest) v s
        rw [branchVerifies_liftBind_set]
        exact ih .unit hm
    | eff g =>
      rw [clientWP_liftBind_eff_iff] at hm
      rw [embedInBranch_liftBind_eff]
      change BranchVerifies Q kspec BPost
        (.liftBind (.outer g) fun x => embedInBranch (k x) >>= rest) v s
      rw [branchVerifies_liftBind_outer_iff]
      exact ⟨hm.1, fun s' r hpost => ih r (hm.2 s' r hpost)⟩

/-- Running `embedInBranch m` inside `runBranch` preserves the computation `m` faithfully and
passes its result and resulting state directly to `rest` with the same validity flag `v`. -/
theorem runBranch_embedInBranch_bind {σ : Type u} {G : Type u → Type v'} {ι β γ : Type u}
    (m : EffComp σ G γ) (rest : γ → HandlerComp σ G ι β β)
    (k : ι → EffComp σ G (Except HandlerError β)) (v : Bool) :
    runBranch (embedInBranch m >>= rest) k v =
      m >>= fun a => runBranch (rest a) k v := by
  induction m with
  | pure a =>
    rw [Cslib.FreeM.pure_eq_pure, embedInBranch_pure, pure_bind, pure_bind]
  | liftBind op cont ih =>
    cases op with
    | state sop =>
      rw [embedInBranch_liftBind_state]
      change runBranch (.liftBind (.state sop) fun x => embedInBranch (cont x) >>= rest) k v =
        .liftBind (.state sop) fun x => cont x >>= fun a => runBranch (rest a) k v
      rw [runBranch_liftBind_state]
      congr 1
      funext x
      exact ih x
    | eff g =>
      rw [embedInBranch_liftBind_eff]
      change runBranch (.liftBind (.outer g) fun x => embedInBranch (cont x) >>= rest) k v =
        .liftBind (.eff g) fun x => cont x >>= fun a => runBranch (rest a) k v
      rw [runBranch_liftBind_outer]
      congr 1
      funext x
      exact ih x

/-! ### Main Soundness Theorems (Section 4, Appendix A Fig. 3) -/

/-- Soundness of the WhyML defunctionalized continuation contract (`val continue`, Section 4.3):
if a handler branch `b` satisfies `BranchVerifies Q kspec BPost b valid s` and the actual
continuation `k` satisfies its contract `(kspec.pre, kspec.post)` (never raising a one-shot
error), then executing `runBranch b k valid` verifies under outer protocol `Q`, never raises
`HandlerError.continuationAlreadyResumed`, and establishes `BPost`. -/
theorem runBranch_sound {σ : Type u} {G : Type u → Type v'} {ι β : Type u}
    {Q : Protocol σ G} {kspec : ContSpec σ ι β} {BPost : σ → β → Prop}
    {b : HandlerComp σ G ι β β}
    {k : ι → EffComp σ G (Except HandlerError β)} {v : Bool} {s : σ}
    (hb : BranchVerifies Q kspec BPost b v s)
    (hk : ∀ reply sCall, kspec.pre reply sCall →
      ClientWP Q (fun s' r => ∃ res, r = .ok res ∧ kspec.post reply sCall s' res)
        (k reply) sCall) :
    ClientWP Q (fun s' r => ∃ res, r = .ok res ∧ BPost s' res) (runBranch b k v) s := by
  induction b generalizing v s with
  | pure r =>
    rw [Cslib.FreeM.pure_eq_pure, branchVerifies_pure] at hb
    rw [Cslib.FreeM.pure_eq_pure, runBranch_pure, clientWP_pure]
    exact ⟨r, rfl, hb⟩
  | liftBind op rest ih =>
    cases op with
    | state sop =>
      cases sop with
      | get =>
        rw [branchVerifies_liftBind_get] at hb
        rw [runBranch_liftBind_state, clientWP_liftBind_get]
        exact ih s hb
      | set s' =>
        rw [branchVerifies_liftBind_set] at hb
        rw [runBranch_liftBind_state, clientWP_liftBind_set]
        exact ih .unit hb
    | outer g =>
      rw [branchVerifies_liftBind_outer_iff] at hb
      rw [runBranch_liftBind_outer, clientWP_liftBind_eff_iff]
      exact ⟨hb.1, fun s' r hpost => ih r (hb.2 s' r hpost)⟩
    | cont cop =>
      cases cop with
      | continueOp reply =>
        rw [branchVerifies_liftBind_continue_iff] at hb
        rcases hb with ⟨rfl, hpre, hrest⟩
        rw [runBranch_liftBind_continue_true]
        refine ClientWP.bind (hk reply s hpre) fun s' r hr => ?_
        rcases hr with ⟨res, rfl, hpost⟩
        exact ih res (hrest s' res hpost)

/-- Core inductive lemma for deep-handler soundness at a fixed initial state `initState`. -/
theorem handleDeep_wp_sound {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α : Type w} {β : Type u}
    {P : Protocol σ E} {Q : Protocol σ G}
    {ClientPost : σ → α → Prop} {HInv : σ → β → Prop}
    {H : DeepHandler σ E G α β}
    (hval : ∀ s a, ClientPost s a → ClientWP Q HInv (H.onValue a) s)
    (heff : ∀ effState {ι : Type u} (op : E ι), P.pre op effState →
      BranchVerifies Q
        { pre := fun reply s => P.post op effState s reply
          post := fun _ _ s' res => HInv s' res }
        HInv (H.onEffect op) true effState)
    {c : EffComp σ E α} {s : σ}
    (hc : ClientWP P ClientPost c s) :
    ClientWP Q (fun s' r => ∃ res, r = .ok res ∧ HInv s' res) (handleDeep H c) s := by
  induction c generalizing s with
  | pure a =>
    rw [Cslib.FreeM.pure_eq_pure, clientWP_pure] at hc
    rw [Cslib.FreeM.pure_eq_pure, handleDeep_pure]
    exact ClientWP.map ((hval s a hc).mono fun s' res hres => ⟨res, rfl, hres⟩)
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get =>
        rw [clientWP_liftBind_get] at hc
        rw [handleDeep_liftBind_state, clientWP_liftBind_get]
        exact ih s hc
      | set s' =>
        rw [clientWP_liftBind_set] at hc
        rw [handleDeep_liftBind_state, clientWP_liftBind_set]
        exact ih .unit hc
    | eff e =>
      rw [clientWP_liftBind_eff_iff] at hc
      rw [handleDeep_liftBind_eff]
      refine runBranch_sound (heff s e hc.1) fun reply sCall hpost => ?_
      exact ih reply (hc.2 sCall reply hpost)

/-- **Main Soundness Theorem** (Soares & Pereira, `arXiv:2302.01265`, Section 4 & Fig. 3):

If a `Client` computation `c` verifies against protocol `P` (`ClientVerifies P Pre c ClientPost`)
and a deep handler `H` discharges all WhyML `Server` verification conditions
(`DeepHandlerVerifies P Q Pre ClientPost HInv H`) using defunctionalized one-shot continuations
(`_valid`, `pre`, `post`), then running `handleDeep H c` from any initial state satisfying `Pre`:
1. respects the outer protocol `Q`,
2. never raises `HandlerError.continuationAlreadyResumed` (one-shot safety), and
3. establishes the handler invariant `HInv initState s' res` (`try_ensures`). -/
theorem deepHandler_soundness {σ : Type u} {E : Type u → Type v} {G : Type u → Type v'}
    {α : Type w} {β : Type u}
    {P : σ → Protocol σ E} {Q : σ → Protocol σ G}
    {Pre : σ → Prop} {ClientPost : σ → σ → α → Prop}
    {HInv : σ → σ → β → Prop} {H : DeepHandler σ E G α β} {c : EffComp σ E α}
    (hc : ClientVerifies P Pre c ClientPost)
    (hh : DeepHandlerVerifies P Q Pre ClientPost HInv H) :
    ClientVerifies Q Pre (handleDeep H c)
      (fun initState s' r => ∃ res, r = .ok res ∧ HInv initState s' res) := by
  rw [clientVerifies_iff] at hc ⊢
  intro initState hpre
  exact handleDeep_wp_sound
    (fun s a ha => hh.valueVC initState s a hpre ha)
    (fun effState {ι} op hop => by
      have hev := hh.effectVC initState effState op hpre hop
      have hspec :
          handlerContSpec (P initState) HInv op initState effState =
            { pre := fun reply s => (P initState).post op effState s reply
              post := fun _ _ s' res => HInv initState s' res } := by
        ext reply s
        · exact handlerContSpec_pre _ _ _ _ _ _ _
        · exact handlerContSpec_post _ _ _ _ _ _ _ _ _
      rwa [hspec] at hev)
    (hc initState hpre)

/-- **Closed Deep-Handler Soundness**: when the handler eliminates all algebraic effects
(`G = EmptyEff`), verified `Client` and `Server` VCs guarantee that concrete execution
`runClosed (handleDeep H c) initState` succeeds with `Except.ok res` and final state `s'`
satisfying `HInv initState s' res`. -/
theorem deepHandler_soundness_closed {σ : Type u} {E : Type u → Type v}
    {α : Type w} {β : Type u}
    {P : σ → Protocol σ E} {Pre : σ → Prop} {ClientPost : σ → σ → α → Prop}
    {HInv : σ → σ → β → Prop} {H : DeepHandler σ E EmptyEff α β} {c : EffComp σ E α}
    (hc : ClientVerifies P Pre c ClientPost)
    (hh : DeepHandlerVerifies P (fun _ => emptyProtocol σ) Pre ClientPost HInv H)
    {initState : σ} (hpre : Pre initState) :
    ∃ res,
      (runClosed (handleDeep H c) initState).1 = .ok res ∧
      HInv initState (runClosed (handleDeep H c) initState).2 res := by
  have hsound := (clientVerifies_iff ..).mp (deepHandler_soundness hc hh) initState hpre
  rw [clientWP_empty_iff_runClosed] at hsound
  exact hsound

/-- **Unmodified-State Frame Soundness** (Appendix A Fig. 4 `O` and Fig. 3 `term_state`):
conjoining an unmodified-variable frame `Frame initState s'` into `HInv` automatically yields
both the handler postcondition and unmodified-state preservation on closed execution. -/
theorem deepHandler_soundness_with_frame {σ : Type u} {E : Type u → Type v}
    {α : Type w} {β : Type u}
    {P : σ → Protocol σ E} {Pre : σ → Prop} {ClientPost : σ → σ → α → Prop}
    {HInv : σ → σ → β → Prop} {Frame : σ → σ → Prop}
    {H : DeepHandler σ E EmptyEff α β} {c : EffComp σ E α}
    (hc : ClientVerifies P Pre c ClientPost)
    (hh : DeepHandlerVerifies P (fun _ => emptyProtocol σ) Pre ClientPost
      (fun s₀ s' r => HInv s₀ s' r ∧ Frame s₀ s') H)
    {initState : σ} (hpre : Pre initState) :
    ∃ res,
      (runClosed (handleDeep H c) initState).1 = .ok res ∧
      HInv initState (runClosed (handleDeep H c) initState).2 res ∧
      Frame initState (runClosed (handleDeep H c) initState).2 := by
  obtain ⟨res, hok, hinv, hframe⟩ := deepHandler_soundness_closed hc hh hpre
  exact ⟨res, hok, hinv, hframe⟩

/-! ### Sharpness Theorems & Non-Degenerate Witnesses -/

/-- One-shot linearity sharpness (WhyML VC check): any handler branch that immediately invokes
`continueK` twice (`continueK r₁ >>= fun _ => continueK r₂`) can never satisfy `BranchVerifies`
when `kspec.post` is satisfiable on the first resumption, because the first `continueK`
invalidates `k._valid` to `false`. -/
theorem double_continue_fails_branchVerifies {σ : Type u} {G : Type u → Type v'}
    {ι β : Type u}
    (Q : Protocol σ G) (kspec : ContSpec σ ι β) (BPost : σ → β → Prop)
    (r₁ r₂ : ι) (v : Bool) (s s₁ : σ) (res₁ : β)
    (hpost : kspec.post r₁ s s₁ res₁) :
    ¬ BranchVerifies Q kspec BPost (continueK r₁ >>= fun _ => continueK r₂) v s := by
  intro h
  rw [branchVerifies_bind_continueK_iff] at h
  have h2 := h.2.2 s₁ res₁ hpost
  rw [branchVerifies_continueK_iff] at h2
  exact Bool.false_ne_true h2.1

/-- Concrete effect signature with a single integer-valued request/reply effect used for
sharpness and non-tail-resumptive witnesses. -/
inductive StepEff : Type → Type where
  /-- Request an integer reply given an integer argument. -/
  | step : Int → StepEff Int

/-- One-shot linearity sharpness (operational semantics): a handler branch that invokes
`continueK` twice actually raises `HandlerError.continuationAlreadyResumed` at runtime under
`handleDeep`. -/
theorem double_continue_runtime_error (n r₁ r₂ : Int) (s₀ : Int) (v₀ : Int) :
    let H : DeepHandler Int StepEff EmptyEff Int Int :=
      { onValue := fun _ => pure v₀
        onEffect := fun (.step _) => continueK r₁ >>= fun _ => continueK r₂ }
    (runClosed (handleDeep H (perform (.step n))) s₀).1 =
      .error .continuationAlreadyResumed := by
  intro H
  simp only [H, handleDeep_perform, runBranch_bind_continueK_true, runClosed_bind,
    runClosed_map, runClosed_pure]
  have hfalse :
      runBranch (continueK r₂) (fun x => Except.ok <$> (pure v₀ : EffComp Int EmptyEff Int)) false =
        pure (.error .continuationAlreadyResumed) := by
    rw [← bind_pure (continueK r₂)]
    exact runBranch_bind_continueK_false r₂ pure
      (fun x => Except.ok <$> (pure v₀ : EffComp Int EmptyEff Int))
  rw [hfalse, runClosed_pure]

/-- Protocol postcondition sharpness: without checking `kspec.pre` (`P.post`) before calling
`continue`, a handler can violate the protocol postcondition and break `try_ensures` even
though the client verified under `P` and `k` is used only once. -/
theorem protocol_post_violation_breaks_handler_inv :
    let P : Protocol Int StepEff :=
      { pre := fun _ _ => True
        post := fun (.step n) oldS newS reply => newS = oldS + n ∧ reply = newS }
    let c : EffComp Int StepEff Int := perform (.step 5)
    let HBad : DeepHandler Int StepEff EmptyEff Int Int :=
      { onValue := fun a => pure a
        onEffect := fun (.step _) => continueK 0 }
    let HInv : Int → Int → Int → Prop := fun s₀ s' res => s' = s₀ + 5 ∧ res = s₀ + 5
    ClientVerifies (fun _ => P) (fun _ => True) c HInv ∧
      ¬ (∃ res, (runClosed (handleDeep HBad c) 10).1 = .ok res ∧
          HInv 10 (runClosed (handleDeep HBad c) 10).2 res) := by
  intro P c HBad HInv
  constructor
  · rw [clientVerifies_iff]
    intro s₀ _
    rw [clientWP_perform_iff]
    refine ⟨trivial, fun s' reply ⟨hs', hr⟩ => ⟨hs', hr.trans hs'⟩⟩
  · rintro ⟨res, hok, hs', _⟩
    have hrun : runClosed (handleDeep HBad c) 10 = (.ok 0, 10) := by
      simp [HBad, c]
    rw [hrun] at hs'
    omega

/-- Non-degenerate soundness witness for a **non-tail-resumptive** deep handler (performing
additional arithmetic post-processing *after* `continue k reply`) on non-zero initial state
`s₀ = 7` with two sequential `StepEff.step` calls. -/
theorem nonTailResumptive_soundness_witness :
    let P : Protocol Int StepEff :=
      { pre := fun _ s => 0 ≤ s
        post := fun (.step n) oldS newS reply => newS = oldS + n ∧ reply = newS }
    let c : EffComp Int StepEff Int :=
      perform (.step 3) >>= fun x => perform (.step 4) >>= fun y => pure (x + y)
    let H : DeepHandler Int StepEff EmptyEff Int Int :=
      { onValue := fun a => pure a
        onEffect := fun (.step n) =>
          branchGet >>= fun s =>
          branchSet (s + n) >>= fun _ =>
          continueK (s + n) >>= fun res =>
          pure (res + 1) }
    let Pre : Int → Prop := fun s₀ => 0 ≤ s₀
    let ClientPost : Int → Int → Int → Prop :=
      fun s₀ s' a => s' = s₀ + 7 ∧ a = 2 * s₀ + 10
    let HInv : Int → Int → Int → Prop :=
      fun s₀ s' res => s' = s₀ + 7 ∧ 2 * s₀ + 10 ≤ res
    ClientVerifies (fun _ => P) Pre c ClientPost ∧
      DeepHandlerVerifies (fun _ => P) (fun _ => emptyProtocol Int) Pre ClientPost HInv H ∧
      runClosed (handleDeep H c) 7 = (.ok 26, 14) ∧
      HInv 7 14 26 := by
  intro P c H Pre ClientPost HInv
  have hc : ClientVerifies (fun _ => P) Pre c ClientPost := by
    rw [clientVerifies_iff]
    intro s₀ hs₀
    change ClientWP P (ClientPost s₀)
      (perform (.step 3) >>= fun x => perform (.step 4) >>= fun y => pure (x + y)) s₀
    rw [clientWP_bind_perform_iff]
    refine ⟨hs₀, fun s₁ r₁ ⟨hs₁, hr₁⟩ => ?_⟩
    rw [clientWP_bind_perform_iff]
    refine ⟨by omega, fun s₂ r₂ ⟨hs₂, hr₂⟩ => ?_⟩
    simp only [clientWP_pure, ClientPost]
    omega
  have hh : DeepHandlerVerifies (fun _ => P) (fun _ => emptyProtocol Int) Pre ClientPost HInv H :=
    { valueVC := fun initState s a _ ⟨hs, ha⟩ => by
        simp only [H, clientWP_pure, HInv]
        omega
      effectVC := fun initState effState ι op _ _ => by
        cases op with
        | step n =>
          simp only [H, branchVerifies_bind_get, branchVerifies_bind_set]
          rw [branchVerifies_bind_continueK_iff]
          refine ⟨rfl, ?_, fun s' res hpost => ?_⟩
          · rw [handlerContSpec_pre]
            exact ⟨rfl, rfl⟩
          · rw [handlerContSpec_post] at hpost
            simp only [branchVerifies_pure, HInv]
            omega }
  refine ⟨hc, hh, ?_, by omega⟩
  simp only [H, c, handleDeep_bind_perform, runBranch_bind_get, runBranch_bind_set,
    runBranch_bind_continueK_true, runBranch_pure, handleDeep_pure, runClosed_bind,
    runClosed_getState, runClosed_setState, runClosed_pure, runClosed_map]
  rfl

/-- Non-degenerate soundness witness for an **aborting** deep handler (returning a fallback value
directly without calling `continue`) on a non-zero initial state `s₀ = 12`. -/
theorem aborting_handler_soundness_witness :
    let P : Protocol Int StepEff :=
      { pre := fun (.step n) _ => 0 < n
        post := fun (.step _) _ _ _ => False }
    let c : EffComp Int StepEff Int :=
      perform (.step 6) >>= fun x => pure (x + 1)
    let H : DeepHandler Int StepEff EmptyEff Int Int :=
      { onValue := fun a => pure a
        onEffect := fun (.step n) => branchSet n >>= fun _ => pure (2 * n) }
    let Pre : Int → Prop := fun s₀ => 0 ≤ s₀
    let ClientPost : Int → Int → Int → Prop := fun _ _ _ => False
    let HInv : Int → Int → Int → Prop := fun _ s' res => 0 < s' ∧ res = 2 * s'
    ClientVerifies (fun _ => P) Pre c ClientPost ∧
      DeepHandlerVerifies (fun _ => P) (fun _ => emptyProtocol Int) Pre ClientPost HInv H ∧
      runClosed (handleDeep H c) 12 = (.ok 12, 6) ∧
      HInv 12 6 12 := by
  intro P c H Pre ClientPost HInv
  have hc : ClientVerifies (fun _ => P) Pre c ClientPost := by
    rw [clientVerifies_iff]
    intro s₀ _
    change ClientWP P (ClientPost s₀) (perform (.step 6) >>= fun x => pure (x + 1)) s₀
    rw [clientWP_bind_perform_iff]
    refine ⟨by omega, fun _ _ hfalse => False.elim hfalse⟩
  have hh : DeepHandlerVerifies (fun _ => P) (fun _ => emptyProtocol Int) Pre ClientPost HInv H :=
    { valueVC := fun _ _ _ _ hfalse => False.elim hfalse
      effectVC := fun initState effState ι op _ hop => by
        cases op with
        | step n =>
          simp only [H, branchVerifies_bind_set, branchVerifies_pure, HInv]
          exact ⟨hop, trivial⟩ }
  refine ⟨hc, hh, ?_, by omega⟩
  simp only [H, c, handleDeep_bind_perform, runBranch_bind_set, runBranch_pure,
    runClosed_bind, runClosed_setState, runClosed_pure]
  rfl

end Papers.arxiv_2302_01265
