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

public import Papers.arxiv_2302_01265.Soundness

/-!
# Verification of Sections 2–4 Case Studies: Mutable References and `XCHG`

This module formalizes and verifies the complete examples from Sections 2, 3, and 4 of
Tiago Soares and Mário Pereira (`arXiv:2302.01265`):

## Main definitions

- `incComp`, `createEnvHandler`, `createEnvWithState`: Section 2 (`main.tex:443–526`)
  `Get`/`Set` mutable-reference simulation built directly on `Cslib.FreeM.FreeState` and
  `Cslib.FreeM.foldFreeM`.
- `XchgEff`, `xchgProtocol`, `xchgClient`, `xchgDoubleClient`, `xchgServerHandler`:
  Sections 3–4 (`main.tex:552–965`) `XCHG` client, protocol, and deep server handler.
- `xchgLiteralL942ContSpec`: literal `post k` continuation contract printed at `main.tex:940–942`.

## Main results

- `createEnvHandler_eq_freeState_run'`, `createEnvWithState_eq_freeState_run`,
  `createEnvWithState_eq_toStateM`, `incComp_spec`: Section 2 handler equivalence with
  `Cslib.FreeM.FreeState.run'`, `FreeState.run`, and `FreeState.toStateM`.
- `xchg_client_vc`, `xchg_client_hoare`, `xchg_double_client_verifies`,
  `xchg_server_vc1_normal`, `xchg_server_vc2_vc3_vc4_effect`, `xchg_server_verifies`,
  `xchg_server_soundness`, `xchg_server_eval`: complete verification of all 5 WhyML VCs
  (1 client VC + 4 server VCs, Section 4.4) and operational correctness of `server ()`.
- `xchg_l942_literal_post_refuted`, `xchg_l942_repaired_post_verifies`: standard-Lean-axioms
  counterexample showing the literal `main.tex:942` listing (`state._p = 3 && result = init_p`)
  falsifies Server VC 4, together with verification of the Fig. 3 formula
  (`state._p = init_p && result = 42`).
-/

public section

namespace Papers.arxiv_2302_01265

universe u

/-! ### Section 2: Mutable State via `Get` and `Set` Deep Handlers (`main.tex:443–526`) -/

/-- The `inc ()` client from Section 2 (`main.tex:472–474`), built directly on
`Cslib.FreeM.FreeState Int` (`effect Get : int`, `effect Set : int -> unit`):
```ocaml
let inc () : unit =
  let current = perform Get in
  perform (Set (1 + current))
``` -/
def incComp : Cslib.FreeM.FreeState Int PUnit :=
  Cslib.FreeM.lift Cslib.FreeM.StateF.get >>= fun current =>
    Cslib.FreeM.lift (Cslib.FreeM.StateF.set (1 + current))

/-- The state-passing deep handler `create_env` from Section 2 (`main.tex:482–485`), implemented
via `Cslib.FreeM.foldFreeM`:
```ocaml
match comp with
| r ->                fun _ -> r
| effect Get k ->     fun x -> (continue k x) x
| effect (Set n) k -> fun _ -> (continue k ()) n
``` -/
def createEnvHandler {σ α : Type u} (comp : Cslib.FreeM.FreeState σ α) : σ → α :=
  Cslib.FreeM.foldFreeM
    (fun r => fun _ => r)
    (fun op k =>
      match op with
      | .get => fun x => k x x
      | .set n => fun _ => k .unit n)
    comp

/-- State-returning variant of the Section 2 deep handler (`onValue r := fun x => (r, x)`),
returning both the computation result and the final simulated reference state. -/
def createEnvWithState {σ α : Type u} (comp : Cslib.FreeM.FreeState σ α) : σ → α × σ :=
  Cslib.FreeM.foldFreeM
    (fun r => fun x => (r, x))
    (fun op k =>
      match op with
      | .get => fun x => k x x
      | .set n => fun _ => k .unit n)
    comp

/-- Section 2 equivalence: the deep handler `createEnvHandler` agrees pointwise with
`Cslib.FreeM.FreeState.run'` on every `FreeState` computation. -/
theorem createEnvHandler_eq_freeState_run' {σ α : Type u}
    (comp : Cslib.FreeM.FreeState σ α) (s₀ : σ) :
    createEnvHandler comp s₀ = Cslib.FreeM.FreeState.run' comp s₀ := by
  induction comp generalizing s₀ with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | get => exact ih s₀ s₀
    | set n => exact ih .unit n

/-- Section 2 equivalence: `createEnvWithState` agrees pointwise with
`Cslib.FreeM.FreeState.run` on every `FreeState` computation. -/
theorem createEnvWithState_eq_freeState_run {σ α : Type u}
    (comp : Cslib.FreeM.FreeState σ α) (s₀ : σ) :
    createEnvWithState comp s₀ = Cslib.FreeM.FreeState.run comp s₀ := by
  induction comp generalizing s₀ with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | get => exact ih s₀ s₀
    | set n => exact ih .unit n

/-- Connection to the canonical monad interpreter `Cslib.FreeM.FreeState.toStateM`:
`createEnvWithState` matches `(FreeState.toStateM comp).run s₀`. -/
theorem createEnvWithState_eq_toStateM {σ α : Type u}
    (comp : Cslib.FreeM.FreeState σ α) (s₀ : σ) :
    (Cslib.FreeM.FreeState.toStateM comp).run s₀ = pure (createEnvWithState comp s₀) := by
  rw [createEnvWithState_eq_freeState_run, Cslib.FreeM.FreeState.run_toStateM]

/-- Correctness of `inc ()` (Section 2, `main.tex:472–486`): starting from simulated reference
value `x : Int`, `incComp` increments the simulated state to `1 + x` and returns `()`. -/
theorem incComp_spec (x : Int) :
    createEnvWithState incComp x = (.unit, 1 + x) ∧
    createEnvHandler incComp x = .unit := by
  constructor
  · rw [createEnvWithState_eq_freeState_run]
    rfl
  · rw [createEnvHandler_eq_freeState_run']

/-! ### Protocol-Based Verification of the `Get`/`Set` Reference Case Study (Section 5) -/

/-- The `Get`/`Set` effect signature (`Cslib.FreeM.StateF Int`) verified under a protocol with
ambient ghost reference `r : Int` (Section 3.1 / Section 5 "References" case study). -/
def getSetProtocol : Protocol Int (Cslib.FreeM.StateF Int) where
  pre _ _ := True
  post
    | .get, oldR, newR, reply => newR = oldR ∧ reply = oldR
    | .set n, _, newR, _ => newR = n

/-- Stateful client `inc` performing `Get` and `Set` via `EffComp`. -/
def incEffClient : EffComp Int (Cslib.FreeM.StateF Int) PUnit :=
  perform Cslib.FreeM.StateF.get >>= fun current =>
    perform (Cslib.FreeM.StateF.set (1 + current))

/-- Deep handler implementing `Get` and `Set` against an ambient integer reference. -/
def getSetServerHandler :
    DeepHandler Int (Cslib.FreeM.StateF Int) EmptyEff PUnit PUnit where
  onValue _ := pure .unit
  onEffect
    | .get => branchGet >>= fun x => continueK x
    | .set n => branchSet n >>= fun _ => continueK .unit

/-- Client verification for `incEffClient`: `inc` increases the reference by `1`. -/
theorem incEffClient_verifies :
    ClientVerifies (fun _ => getSetProtocol) (fun _ => True) incEffClient
      (fun oldR newR _ => newR = 1 + oldR) := by
  rw [clientVerifies_iff]
  intro r₀ _
  unfold incEffClient
  rw [clientWP_bind_perform_iff]
  refine ⟨trivial, fun r₁ reply ⟨hr₁, hreply⟩ => ?_⟩
  rw [clientWP_perform_iff]
  refine ⟨trivial, fun r₂ _ hr₂ => ?_⟩
  subst hr₁ hreply hr₂
  rfl

/-- Server verification for `getSetServerHandler` handling `incEffClient`. -/
theorem getSetServer_verifies :
    DeepHandlerVerifies (fun _ => getSetProtocol) (fun _ => emptyProtocol Int)
      (fun _ => True) (fun oldR newR _ => newR = 1 + oldR)
      (fun oldR newR _ => newR = 1 + oldR) getSetServerHandler :=
  { valueVC := fun _ _ _ _ hpost => by
      simp only [getSetServerHandler, clientWP_pure]
      exact hpost
    effectVC := fun initR effR ι op _ _ => by
      cases op with
      | get =>
        simp only [getSetServerHandler, branchVerifies_bind_get]
        rw [branchVerifies_continueK_iff]
        refine ⟨rfl, ?_, fun s' res hpost => ?_⟩
        · rw [handlerContSpec_pre]
          exact ⟨rfl, rfl⟩
        · rwa [handlerContSpec_post] at hpost
      | set n =>
        simp only [getSetServerHandler, branchVerifies_bind_set]
        rw [branchVerifies_continueK_iff]
        refine ⟨rfl, ?_, fun s' res hpost => ?_⟩
        · rw [handlerContSpec_pre]
          rfl
        · rwa [handlerContSpec_post] at hpost }

/-- End-to-end soundness of the protocol-verified `Get`/`Set` reference handler. -/
theorem getSetServer_correct (r₀ : Int) :
    ∃ res,
      (runClosed (handleDeep getSetServerHandler incEffClient) r₀).1 = .ok res ∧
      (runClosed (handleDeep getSetServerHandler incEffClient) r₀).2 = 1 + r₀ :=
  deepHandler_soundness_closed incEffClient_verifies getSetServer_verifies trivial

/-! ### Sections 3 & 4: The `XCHG` Protocol, Client, Server, and 5 WhyML VCs (`main.tex:552–965`) -/

/-- Effect signature `effect XCHG : int -> int` (Section 3.1, `main.tex:564`). -/
inductive XchgEff : Type → Type where
  /-- Exchange integer argument with reference `p`, receiving `old !p` as reply. -/
  | xchg : Int → XchgEff Int

/-- Protocol for `XCHG` (Section 3.1, `main.tex:566–568`):
```gospel
protocol XCHG x :
  ensures !p = x && reply = old !p
  modifies p
``` -/
def xchgProtocol : Protocol Int XchgEff where
  pre _ _ := True
  post
    | .xchg x, oldP, newP, reply => newP = x ∧ reply = oldP

/-- Client function `xchg (n : int) : int = perform (XCHG n)` (Section 3.1, `main.tex:584–587`). -/
def xchgClient (n : Int) : EffComp Int XchgEff Int :=
  perform (.xchg n)

/-- Client expression `xchg (xchg 42)` guarded by `server ()` (Section 3.2, `main.tex:625`). -/
def xchgDoubleClient : EffComp Int XchgEff Int :=
  xchgClient 42 >>= xchgClient

/-- Handler invariant `try_ensures !p = old !p && result = 42` (Section 3.2, `main.tex:642`). -/
def xchgHandlerInv (initP finalP res : Int) : Prop :=
  finalP = initP ∧ res = 42

/-- Deep handler `server ()` (Section 3.2, `main.tex:624–630`):
```ocaml
try xchg (xchg 42) with
| effect (XCHG n) k ->
    let old_p = !p in
    p := n;
    continue k old_p
``` -/
def xchgServerHandler : DeepHandler Int XchgEff EmptyEff Int Int where
  onValue r := pure r
  onEffect
    | .xchg n =>
        branchGet >>= fun oldP =>
        branchSet n >>= fun _ =>
        continueK oldP

/-- **Client VC** (Sections 3.1, 4.1, and 4.4, `main.tex:951–954`):
`xchg n` satisfies `ensures !p = n && result = old !p` under `xchgProtocol`. -/
theorem xchg_client_vc (n : Int) :
    ClientVerifies (fun _ => xchgProtocol) (fun _ => True) (xchgClient n)
      (fun oldP newP res => newP = n ∧ res = oldP) := by
  rw [clientVerifies_iff]
  intro p₀ _
  unfold xchgClient
  rw [clientWP_perform_iff]
  exact ⟨trivial, fun _ _ hpost => hpost⟩

/-- Equivalent `CslibFrontier` `StateTransitionSpec.Hoare` statement for `xchgClient n`. -/
theorem xchg_client_hoare (n p₀ : Int) :
    xchgProtocol.toStateTransitionSpec.Hoare (· = p₀)
      (toStateClient xchgProtocol (xchgClient n))
      (fun res newP => newP = n ∧ res = p₀) :=
  (clientVerifies_iff_stateTransitionHoare xchgProtocol (fun _ => True) (xchgClient n)
    (fun oldP newP res => newP = n ∧ res = oldP)).mp (xchg_client_vc n) p₀ trivial

/-- Compositional Client verification of `xchg (xchg 42)`: calling `xchg` twice restores `!p`
to `old !p` and returns `42` (`main.tex:652–657`). -/
theorem xchg_double_client_verifies :
    ClientVerifies (fun _ => xchgProtocol) (fun _ => True) xchgDoubleClient xchgHandlerInv := by
  rw [clientVerifies_iff]
  intro p₀ _
  unfold xchgDoubleClient
  refine ClientWP.bind ((clientVerifies_iff ..).mp (xchg_client_vc 42) p₀ trivial) ?_
  intro p₁ r₁ ⟨hp₁, hr₁⟩
  refine ((clientVerifies_iff ..).mp (xchg_client_vc r₁) p₁ trivial).mono ?_
  intro p₂ r₂ ⟨hp₂, hr₂⟩
  exact ⟨hp₂.trans hr₁, hr₂.trans hp₁⟩

/-- **Server VC 1 (Normal-exit VC)** (Section 4.4, `main.tex:955–957`): when `xchg (xchg 42)`
terminates through the non-exceptional branch, the handler invariant `xchgHandlerInv` holds. -/
theorem xchg_server_vc1_normal (initP s a : Int) (hpost : xchgHandlerInv initP s a) :
    ClientWP (emptyProtocol Int) (xchgHandlerInv initP) (xchgServerHandler.onValue a) s := by
  simp only [xchgServerHandler, clientWP_pure]
  exact hpost

/-- **Server VCs 2, 3, and 4 (Exceptional-branch VCs)** (Section 4.4, `main.tex:957–964`):
under the continuation specification generated by Fig. 3 (`handlerContSpec xchgProtocol
xchgHandlerInv`), the `XCHG n` branch satisfies:
- VC 2: `k._valid = true` at `continue k old_p`,
- VC 3: `pre k old_p n` (`old_p = eff_p ∧ n = n`),
- VC 4: `xchgHandlerInv initP s' res` upon exit from `continue k old_p`. -/
theorem xchg_server_vc2_vc3_vc4_effect (initP effP n : Int) :
    BranchVerifies (emptyProtocol Int)
      (handlerContSpec xchgProtocol xchgHandlerInv (.xchg n) initP effP)
      (xchgHandlerInv initP) (xchgServerHandler.onEffect (.xchg n)) true effP := by
  simp only [xchgServerHandler, branchVerifies_bind_get, branchVerifies_bind_set]
  rw [branchVerifies_continueK_iff]
  refine ⟨rfl, ?_, fun s' res hpost => ?_⟩
  · rw [handlerContSpec_pre]
    exact ⟨rfl, rfl⟩
  · rwa [handlerContSpec_post] at hpost

/-- Complete Server verification (`DeepHandlerVerifies`) combining all 4 Server VCs of
Section 4.4. -/
theorem xchg_server_verifies :
    DeepHandlerVerifies (fun _ => xchgProtocol) (fun _ => emptyProtocol Int)
      (fun _ => True) xchgHandlerInv xchgHandlerInv xchgServerHandler where
  valueVC initP s a _ hpost := xchg_server_vc1_normal initP s a hpost
  effectVC initP effP _ op _ _ := by
    cases op with
    | xchg n => exact xchg_server_vc2_vc3_vc4_effect initP effP n

/-- **End-to-End Soundness of `server ()`** (Section 3.2 `main.tex:654–657` & Section 4.4):
derived via `deepHandler_soundness_closed`, running `server ()` from any initial reference
value `p₀ : Int` terminates without one-shot error, restores `p = p₀`, and returns `42`. -/
theorem xchg_server_soundness (p₀ : Int) :
    ∃ res,
      (runClosed (handleDeep xchgServerHandler xchgDoubleClient) p₀).1 = .ok res ∧
      xchgHandlerInv p₀ (runClosed (handleDeep xchgServerHandler xchgDoubleClient) p₀).2 res :=
  deepHandler_soundness_closed xchg_double_client_verifies xchg_server_verifies trivial

/-- Direct operational evaluation of `server ()`: for every initial `p₀ : Int`,
`runClosed (handleDeep xchgServerHandler xchgDoubleClient) p₀ = (.ok 42, p₀)`. -/
theorem xchg_server_eval (p₀ : Int) :
    runClosed (handleDeep xchgServerHandler xchgDoubleClient) p₀ = (.ok 42, p₀) := by
  obtain ⟨res, hok, hp, hres⟩ := xchg_server_soundness p₀
  cases hrun : runClosed (handleDeep xchgServerHandler xchgDoubleClient) p₀ with
  | mk r s' =>
    rw [hrun] at hok hp
    dsimp only at hok hp
    subst hok hp hres
    rfl

/-! ### Formalization Note: Section 4.4 `main.tex:942` Literal `post k` Discrepancy -/

/-- The literal `post k` continuation contract printed in Section 4.4 (`main.tex:940–942`):
`post k reply old_state state result <-> state._p = 3 && result = init_p`, paired with the
`pre k` formula from `main.tex:910–913`. -/
def xchgLiteralL942ContSpec (initP effP n : Int) : ContSpec Int Int Int where
  pre reply s := reply = effP ∧ s = n
  post _ _ s' res := s' = 3 ∧ res = initP

/-- **Counterexample to literal `main.tex:942` listing**: under the literal `post k` assumption
`state._p = 3 ∧ result = init_p` from `main.tex:942`, Server VC 4 (proving the handler invariant
`try_ensures !p = old !p && result = 42` from `main.tex:928`) is **false** at `initP = 0,
effP = 17, n = 42`. -/
theorem xchg_l942_literal_post_refuted :
    ¬ BranchVerifies (emptyProtocol Int)
      (xchgLiteralL942ContSpec 0 17 42)
      (xchgHandlerInv 0) (xchgServerHandler.onEffect (.xchg 42)) true 17 := by
  intro h
  simp only [xchgServerHandler, branchVerifies_bind_get, branchVerifies_bind_set] at h
  rw [branchVerifies_continueK_iff] at h
  have hbad := h.2.2 3 0 ⟨rfl, rfl⟩
  unfold xchgHandlerInv at hbad
  omega

/-- **Repaired `main.tex:942` verification**: replacing `state._p = 3 && result = init_p` with
`state._p = init_p && result = 42` (as produced by the general rule Fig. 3 applied to
`main.tex:928`) makes Server VCs 2–4 valid for all `initP effP n : Int`. -/
theorem xchg_l942_repaired_post_verifies (initP effP n : Int) :
    BranchVerifies (emptyProtocol Int)
      { pre := fun reply s => reply = effP ∧ s = n
        post := fun _ _ s' (res : Int) => s' = initP ∧ res = 42 }
      (xchgHandlerInv initP) (xchgServerHandler.onEffect (.xchg n)) true effP := by
  simp only [xchgServerHandler, branchVerifies_bind_get, branchVerifies_bind_set]
  rw [branchVerifies_continueK_iff]
  exact ⟨rfl, ⟨rfl, rfl⟩, fun _ _ hpost => hpost⟩

end Papers.arxiv_2302_01265
