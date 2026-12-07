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

/-!
# Monitor-State Invariants and Online Monitor Correctness

This module formalizes Lemma 2 (`lem:monitor-invariants`, `main.tex:877-987`) and
Theorem 1 (Monitor correctness, `main.tex:995-1021`) of Benedikt Bollig, *Causal Past Logic
for Runtime Verification of Distributed LLM Agent Workflows* (`arXiv:2605.20923`).

## Main definitions

* `Papers.arxiv_2605_20923.StableStateInvariant` — the four invariants (i)–(iv) of
  Lemma 2 (`main.tex:877-895`) for a monitor state or emitted message snapshot at event `e`.
* `Papers.arxiv_2605_20923.EmptyLifelineState` — invariant for a lifeline that has not
  yet processed any event in the current prefix.
* `Papers.arxiv_2605_20923.PrefixInvariant` — global distributed monitor invariant
  maintained along any causally closed prefix of an MSC.

## Main results

* `Papers.arxiv_2605_20923.prefix_invariant` — inductive invariance of
  `PrefixInvariant` along every causally closed prefix.
* `Papers.arxiv_2605_20923.monitor_invariants` — Lemma 2 (`lem:monitor-invariants`,
  `main.tex:877-895`).
* `Papers.arxiv_2605_20923.monitor_correctness` — Theorem 1 (Monitor correctness,
  `main.tex:995-1005`), indexed by step `i` of an arbitrary linear extension.
* `Papers.arxiv_2605_20923.monitor_correctness_at_event` — Theorem 1 restated directly
  for any event `e : E` of the MSC.
* `Papers.arxiv_2605_20923.monitor_correctness_val` — specialization to the direct MSC
  valuation store update `fun e _ ↦ M.val e`.
-/

public section

namespace Papers.arxiv_2605_20923

universe u v w z p

variable {L : Type u} {E : Type v} {Var : Type w} {Val : Type z} {Pred : Type p}

/-- The four monitor-state invariants of **Lemma 2 (`lem:monitor-invariants`,
`main.tex:877-895`)** at an event `e`, formulated uniformly for a lifeline's post-event
monitor state `(st.vc, st.view, st.var)` and an emitted message snapshot `(μ.vc, μ.view,
μ.var)`. -/
structure StableStateInvariant
    [Fintype E] [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (e : E)
    (vc : Cslib.Distributed.VectorClock L)
    (view : L → Formula L Var Pred → Option Bool)
    (var : L → Var → Option Val) : Prop where
  /-- Invariant (i): `vc(B) = |{f ∈ E_B | f ≤_M e}|` for every lifeline `B`. -/
  vc_eq : ∀ B : L, vc B = (M.causalPastOn B e).card
  /-- Invariant (ii): if `vc(B) = 0`, all `var(B, x)` and `view(B, ψ)` entries are absent. -/
  absent_of_zero : ∀ B : L, vc B = 0 →
    (∀ x ∈ crossVars Φ, var B x = none) ∧ (∀ ψ ∈ sub Φ, view B ψ = none)
  /-- Invariant (iii): if `vc(B) = k > 0`, `var(B, x) = some (val(e^B_k)(x))` for every
  `x ∈ Vars(Φ)`. -/
  var_eq : ∀ B : L, ∀ f : E, M.nthEvent B (vc B) = some f →
    ∀ x ∈ crossVars Φ, var B x = some (M.val f x)
  /-- Invariant (iv): if `vc(B) = k > 0`, `view(B, ψ)` is defined and satisfies
  `view(B, ψ) = 1 ↔ M, e^B_k ⊨ ψ` for every `ψ ∈ sub(Φ)`. -/
  view_eq : ∀ B : L, ∀ f : E, M.nthEvent B (vc B) = some f →
    ∀ ψ ∈ sub Φ, ∃ b : Bool, view B ψ = some b ∧ (b = true ↔ M.Satisfies interp f ψ)

/-- State invariant for a lifeline that has processed zero events so far (`main.tex:901-905`). -/
structure EmptyLifelineState
    (initStore : Var → Val) (st : MonitorState L Var Pred Val) : Prop where
  /-- Every vector clock component is zero. -/
  vc_zero : ∀ B : L, st.vc B = 0
  /-- All Boolean latest-value view entries are absent. -/
  view_none : ∀ (B : L) (ψ : Formula L Var Pred), st.view B ψ = none
  /-- All variable view entries are absent. -/
  var_none : ∀ (B : L) (x : Var), st.var B x = none
  /-- The local store still equals the initial store. -/
  store_eq : st.store = initStore

/-- Global distributed monitor invariant maintained across a causally closed prefix `pre`:
- each lifeline with no event in `pre` satisfies `EmptyLifelineState`;
- each lifeline whose latest processed event in `pre` is `e` satisfies
  `StableStateInvariant` at `e` and has `store = M.val e`;
- each send event `s ∈ pre` has emitted a message snapshot satisfying `StableStateInvariant`
  at `s`. -/
structure PrefixInvariant
    [Fintype E] [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (pre : List E) (cfg : DistributedState L E Var Pred Val) : Prop where
  /-- Lifelines with no processed events in `pre` remain in their initial state. -/
  lifeline_empty : ∀ A : L, (∀ e ∈ pre, M.pid e ≠ A) →
    EmptyLifelineState (initStore A) (cfg.localState A)
  /-- Lifelines whose maximum processed event in `pre` is `e` satisfy `StableStateInvariant`
  at `e` and hold `M.val e` in their local store. -/
  lifeline_latest : ∀ (A : L) (e : E),
    e ∈ pre → M.pid e = A → (∀ f ∈ pre, M.pid f = A → M.localLe f e) →
    StableStateInvariant M Φ interp e (cfg.localState A).vc
      (cfg.localState A).view (cfg.localState A).var ∧
    (cfg.localState A).store = M.val e
  /-- Every send event in `pre` has emitted a message snapshot satisfying
  `StableStateInvariant` at that send event. -/
  sent_valid : ∀ (s : E) (recvL : L), s ∈ pre → M.kind s = .send recvL →
    ∃ μ : MonitorMessage L Var Pred Val,
      cfg.sentMessages s = some μ ∧
      StableStateInvariant M Φ interp s μ.vc μ.view μ.var

section PrevCausalHelpers

variable [Fintype E]

/-- The causal past on lifeline `B` of the previous local event of `e` (or `∅` if `e` is
the first event on its lifeline). -/
private noncomputable def prevCausalPastOn (M : MSC L E Var Val) (B : L) (e : E) : Finset E :=
  match M.lastLocal e with
  | some ePrev => M.causalPastOn B ePrev
  | none => ∅

private theorem prevCausalPastOn_pid {M : MSC L E Var Val} {B : L} {e x : E}
    (hx : x ∈ prevCausalPastOn M B e) : M.pid x = B := by
  unfold prevCausalPastOn at hx
  cases hl : M.lastLocal e with
  | none =>
    rw [hl] at hx
    cases hx
  | some ePrev =>
    rw [hl] at hx
    exact (M.mem_causalPastOn.mp hx).1

private theorem prevCausalPastOn_downwardClosed {M : MSC L E Var Val} {B : L} {e x y : E}
    (hx : x ∈ prevCausalPastOn M B e) (hyx : M.localLe y x) :
    y ∈ prevCausalPastOn M B e := by
  unfold prevCausalPastOn at hx ⊢
  cases hl : M.lastLocal e with
  | none =>
    rw [hl] at hx
    cases hx
  | some ePrev =>
    rw [hl] at hx
    exact M.causalPastOn_downwardClosed hx hyx

/-- On the owner lifeline `A = M.pid e`, incrementing `(prevCausalPastOn M A e).card` by 1
equals `(M.causalPastOn A e).card`. -/
private theorem card_prevCausalPastOn_self_succ {M : MSC L E Var Val} {A : L} {e : E}
    (heA : M.pid e = A) :
    (prevCausalPastOn M A e).card + 1 = (M.causalPastOn A e).card := by
  unfold prevCausalPastOn
  cases hl : M.lastLocal e with
  | none =>
    rw [Finset.card_empty, Nat.zero_add,
      M.causalPastOn_self_eq_singleton_of_lastLocal_none heA hl, Finset.card_singleton]
  | some ePrev =>
    have hidx : M.localIndex e = M.localIndex ePrev + 1 := M.localIndex_of_lastLocal_some hl
    have hpid : M.pid ePrev = A :=
      (M.localSucc_pid (M.lastLocal_eq_some_iff_localSucc.mp hl)).trans heA
    rw [← heA, M.card_causalPastOn_self, hidx, ← M.card_causalPastOn_self ePrev, hpid, heA]

end PrevCausalHelpers

section ProofHelpers

variable [Fintype E] [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]

/-- Base case: the initial distributed state satisfies `PrefixInvariant` for the empty
prefix `[]` (`main.tex:901-905`). -/
private theorem prefixInvariant_nil
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val) :
    PrefixInvariant M Φ interp initStore [] (DistributedState.init initStore) where
  lifeline_empty _ _ := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  lifeline_latest _ _ he := (List.not_mem_nil he).elim
  sent_valid _ _ hs := (List.not_mem_nil hs).elim

/-- Unified summary of lifeline `A`'s monitor state `st⁻` immediately prior to processing
event `e ∈ E_A` in a causally closed prefix `pre ++ [e]`. -/
private theorem prev_state_properties
    {M : MSC L E Var Val} {Φ : Finset (Formula L Var Pred)}
    {interp : Pred → List Val → Bool} {initStore : L → Var → Val}
    {effect : E → (Var → Val) → (Var → Val)}
    (heff : EffectConsistent M initStore effect)
    {pre : List E} {e : E} {A : L}
    (hpref : M.IsCausalPrefix (pre ++ [e])) (heA : M.pid e = A)
    {cfg : DistributedState L E Var Pred Val}
    (hinv : PrefixInvariant M Φ interp initStore pre cfg) :
    let st := cfg.localState A
    (∀ B : L, st.vc B = (prevCausalPastOn M B e).card) ∧
    (∀ B : L, st.vc B = 0 →
      (∀ x ∈ crossVars Φ, st.var B x = none) ∧ (∀ ψ ∈ sub Φ, st.view B ψ = none)) ∧
    (∀ B : L, ∀ f : E, M.nthEvent B (st.vc B) = some f →
      (∀ x ∈ crossVars Φ, st.var B x = some (M.val f x)) ∧
      (∀ ψ ∈ sub Φ, ∃ b : Bool, st.view B ψ = some b ∧ (b = true ↔ M.Satisfies interp f ψ))) ∧
    effect e st.store = M.val e ∧
    (∀ ψ ∈ sub Φ,
      match M.lastLocal e with
      | some ePrev => (st.view A ψ).getD false = true ↔ M.Satisfies interp ePrev ψ
      | none => (st.view A ψ).getD false = false) := by
  intro st
  cases hl : M.lastLocal e with
  | none =>
    have hnoA : ∀ f ∈ pre, M.pid f ≠ A := by
      intro f hf hfA
      have hlt : M.localLt f e :=
        (M.mem_prefix_same_pid_iff_localLt hpref (hfA.trans heA.symm)).mp hf
      exact M.lastLocal_eq_none_iff.mp hl f hlt
    have hemp : EmptyLifelineState (initStore A) st := hinv.lifeline_empty A hnoA
    have heff_e : effect e (initStore A) = M.val e := heA ▸ heff.apply_none hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B
      simp [prevCausalPastOn, hl, hemp.vc_zero B]
    · intro B _
      exact ⟨fun x _ ↦ hemp.var_none B x, fun ψ _ ↦ hemp.view_none B ψ⟩
    · intro B f hnth
      rw [hemp.vc_zero B, M.nthEvent_zero] at hnth
      cases hnth
    · rw [hemp.store_eq]
      exact heff_e
    · intro ψ _
      simp [hemp.view_none A ψ]
  | some ePrev =>
    have hsucc : M.localSucc ePrev e := M.lastLocal_eq_some_iff_localSucc.mp hl
    have hePrevA : M.pid ePrev = A := (M.localSucc_pid hsucc).trans heA
    have hePrev_mem : ePrev ∈ pre :=
      (M.mem_prefix_same_pid_iff_localLt hpref (hePrevA.trans heA.symm)).mpr
        (M.localLt_of_localSucc hsucc)
    have hePrev_max : ∀ f ∈ pre, M.pid f = A → M.localLe f ePrev := by
      intro f hf hfA
      have hlt : M.localLt f e :=
        (M.mem_prefix_same_pid_iff_localLt hpref (hfA.trans heA.symm)).mp hf
      exact (M.lastLocal_eq_some_iff_max.mp hl).2 f hlt
    obtain ⟨hstab, hstore⟩ := hinv.lifeline_latest A ePrev hePrev_mem hePrevA hePrev_max
    have heff_e : effect e (M.val ePrev) = M.val e := heff.apply_some hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B
      simp only [prevCausalPastOn, hl]
      exact hstab.vc_eq B
    · intro B h0
      exact hstab.absent_of_zero B h0
    · intro B f hnth
      exact ⟨hstab.var_eq B f hnth, hstab.view_eq B f hnth⟩
    · rw [hstore]
      exact heff_e
    · intro ψ hψ
      have hvcA : st.vc A = M.localIndex ePrev := by
        rw [hstab.vc_eq A, ← hePrevA, M.card_causalPastOn_self]
      have hnthA : M.nthEvent A (st.vc A) = some ePrev := by
        rw [hvcA, ← hePrevA, M.nthEvent_localIndex]
      obtain ⟨b, hview, hiff⟩ := hstab.view_eq A ePrev hnthA ψ hψ
      rw [hview, Option.getD_some]
      exact hiff

/-- Pre-evaluation coherence for a **non-receive** event `e` on lifeline `A`
(`main.tex:907-933`). -/
private theorem coherentPreEval_nonrecv
    {M : MSC L E Var Val} {Φ : Finset (Formula L Var Pred)}
    {interp : Pred → List Val → Bool} {initStore : L → Var → Val}
    {effect : E → (Var → Val) → (Var → Val)}
    (heff : EffectConsistent M initStore effect)
    {pre : List E} {e : E} {A : L}
    (hpref : M.IsCausalPrefix (pre ++ [e])) (heA : M.pid e = A)
    (hkind : M.kind e ≠ .recv)
    {cfg : DistributedState L E Var Pred Val}
    (hinv : PrefixInvariant M Φ interp initStore pre cfg) :
    CoherentPreEval M Φ interp A e
      (preparePreEval Φ A e effect (incomingMessage M cfg e) (cfg.localState A)) := by
  obtain ⟨hvc, habs, hdef, hstore, hold⟩ := prev_state_properties heff hpref heA hinv
  have hmsg : incomingMessage M cfg e = none := incomingMessage_of_ne_recv M cfg hkind
  rw [hmsg]
  refine
    { vc_eq := fun B ↦ ?_
      remote_absent := fun B hBA h0 ↦ ?_
      remote_defined := fun B hBA f hf ↦ ?_
      store_eq := fun x _ ↦ ?_
      local_var_eq := fun x hx ↦ ?_
      old_eq := fun ψ hψ ↦ ?_ }
  · rw [preparePreEval_none_vc]
    by_cases hBA : B = A
    · subst hBA
      simp only [↓reduceIte, hvc B]
      exact card_prevCausalPastOn_self_succ heA
    · simp only [hBA, ↓reduceIte, hvc B]
      rw [M.causalPastOn_nonrecv_other heA hBA hkind]
      rfl
  · rw [preparePreEval_none_vc] at h0
    simp only [hBA, ↓reduceIte] at h0
    refine ⟨fun ψ hψ ↦ ?_, fun x hx ↦ ?_⟩
    · rw [preparePreEval_none_view]
      exact (habs B h0).2 ψ hψ
    · rw [preparePreEval_none_var]
      simp only [hBA, false_and, ↓reduceIte]
      exact (habs B h0).1 x hx
  · rw [preparePreEval_none_vc] at hf
    simp only [hBA, ↓reduceIte] at hf
    refine ⟨fun ψ hψ ↦ ?_, fun x hx ↦ ?_⟩
    · rw [preparePreEval_none_view]
      exact (hdef B f hf).2 ψ hψ
    · rw [preparePreEval_none_var]
      simp only [hBA, false_and, ↓reduceIte]
      exact (hdef B f hf).1 x hx
  · rw [preparePreEval_store]
    exact congrFun hstore x
  · rw [preparePreEval_none_var]
    simp only [true_and, hx, ↓reduceIte]
    exact congrArg some (congrFun hstore x)
  · rw [preparePreEval_none_old]
    simp only [hψ, ↓reduceIte]
    exact hold ψ hψ

/-- Pre-evaluation coherence for a **receive** event `e` on lifeline `A`
(`main.tex:935-984`). -/
private theorem coherentPreEval_recv
    {M : MSC L E Var Val} {Φ : Finset (Formula L Var Pred)}
    {interp : Pred → List Val → Bool} {initStore : L → Var → Val}
    {effect : E → (Var → Val) → (Var → Val)}
    (heff : EffectConsistent M initStore effect)
    {pre : List E} {e : E} {A : L}
    (hpref : M.IsCausalPrefix (pre ++ [e])) (heA : M.pid e = A)
    (hrecv : M.kind e = .recv)
    {cfg : DistributedState L E Var Pred Val}
    (hinv : PrefixInvariant M Φ interp initStore pre cfg) :
    CoherentPreEval M Φ interp A e
      (preparePreEval Φ A e effect (incomingMessage M cfg e) (cfg.localState A)) := by
  classical
  obtain ⟨hvc, habs, hdef, hstore, hold⟩ := prev_state_properties heff hpref heA hinv
  let s : E := M.matchingSend e hrecv
  have hs_msg : M.msg s e := M.msg_matchingSend hrecv
  have hs_lt : M.causalLt s e := M.causalLt_matchingSend hrecv
  have hs_mem : s ∈ pre := (M.not_mem_and_causalLt_mem_of_append_singleton hpref).2 hs_lt
  have hs_kind : M.kind s = .send (M.pid e) := M.msg_kind_send hs_msg
  obtain ⟨μ, hsent, hμ⟩ := hinv.sent_valid s (M.pid e) hs_mem hs_kind
  have hinc : incomingMessage M cfg e = some μ := by
    rw [incomingMessage_of_recv M cfg hrecv]
    exact hsent
  -- Key acyclicity fact: `μ.vc A ≤ st⁻.vc A` (`main.tex:957-963`).
  have hμA_le : μ.vc A ≤ (cfg.localState A).vc A := by
    rw [hμ.vc_eq A, hvc A]
    have hle := M.card_causalPastOn_send_le_prev heA hs_msg
    unfold prevCausalPastOn
    cases hl : M.lastLocal e with
    | none =>
      rw [hl] at hle
      simpa using hle
    | some ePrev =>
      rw [hl] at hle
      exact hle
  have hnot_gt_A : ¬ (μ.vc A > (cfg.localState A).vc A) := Nat.not_lt.mpr hμA_le
  rw [hinc]
  refine
    { vc_eq := fun B ↦ ?_
      remote_absent := fun B hBA h0 ↦ ?_
      remote_defined := fun B hBA f hf ↦ ?_
      store_eq := fun x _ ↦ ?_
      local_var_eq := fun x hx ↦ ?_
      old_eq := fun ψ hψ ↦ ?_ }
  · rw [preparePreEval_some_vc]
    by_cases hBA : B = A
    · subst hBA
      simp only [↓reduceIte]
      rw [Nat.max_eq_left hμA_le, hvc B]
      exact card_prevCausalPastOn_self_succ heA
    · simp only [hBA, ↓reduceIte]
      rw [hvc B, hμ.vc_eq B]
      have hun := M.union_downwardClosed_eq
        (S₁ := prevCausalPastOn M B e) (S₂ := M.causalPastOn B s)
        (fun x hx ↦ prevCausalPastOn_pid hx)
        (fun x hx ↦ (M.mem_causalPastOn.mp hx).1)
        (fun x hx y hyx ↦ prevCausalPastOn_downwardClosed hx hyx)
        (fun x hx y hyx ↦ M.causalPastOn_downwardClosed hx hyx)
      rw [M.causalPastOn_recv_other heA hBA hs_msg]
      exact hun.1.symm
  · rw [preparePreEval_some_vc] at h0
    simp only [hBA, ↓reduceIte] at h0
    have hst0 : (cfg.localState A).vc B = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.le_max_left _ _)
    have hμ0 : μ.vc B = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.le_max_right _ _)
    have hngt : ¬ (μ.vc B > (cfg.localState A).vc B) := by omega
    refine ⟨fun ψ hψ ↦ ?_, fun x hx ↦ ?_⟩
    · rw [preparePreEval_some_view]
      simp only [hngt, false_and, ↓reduceIte]
      exact (habs B hst0).2 ψ hψ
    · rw [preparePreEval_some_var]
      simp only [hBA, hngt, false_and, ↓reduceIte]
      exact (habs B hst0).1 x hx
  · rw [preparePreEval_some_vc] at hf
    simp only [hBA, ↓reduceIte] at hf
    by_cases hgt : μ.vc B > (cfg.localState A).vc B
    · have hmax : max ((cfg.localState A).vc B) (μ.vc B) = μ.vc B :=
        Nat.max_eq_right (Nat.le_of_lt hgt)
      rw [hmax] at hf
      refine ⟨fun ψ hψ ↦ ?_, fun x hx ↦ ?_⟩
      · rw [preparePreEval_some_view]
        simp only [hgt, hψ, and_self, ↓reduceIte]
        exact hμ.view_eq B f hf ψ hψ
      · rw [preparePreEval_some_var]
        simp only [hBA, false_and, ↓reduceIte, hgt, hx, and_self]
        exact hμ.var_eq B f hf x hx
    · have hmax : max ((cfg.localState A).vc B) (μ.vc B) = (cfg.localState A).vc B :=
        Nat.max_eq_left (Nat.le_of_not_lt hgt)
      rw [hmax] at hf
      refine ⟨fun ψ hψ ↦ ?_, fun x hx ↦ ?_⟩
      · rw [preparePreEval_some_view]
        simp only [hgt, false_and, ↓reduceIte]
        exact (hdef B f hf).2 ψ hψ
      · rw [preparePreEval_some_var]
        simp only [hBA, hgt, false_and, ↓reduceIte]
        exact (hdef B f hf).1 x hx
  · rw [preparePreEval_store]
    exact congrFun hstore x
  · rw [preparePreEval_some_var]
    simp only [true_and, hx, ↓reduceIte]
    exact congrArg some (congrFun hstore x)
  · rw [preparePreEval_some_old]
    simp only [hψ, ↓reduceIte, hnot_gt_A, false_and]
    exact hold ψ hψ

/-- Turning a coherent pre-evaluation state `stPre` at `e ∈ E_A` into a post-event state
`finishEvent Φ interp A stPre` establishes `StableStateInvariant` at `e` via Lemma 1. -/
private theorem stableStateInvariant_finishEvent
    {M : MSC L E Var Val} {Φ : Finset (Formula L Var Pred)}
    {interp : Pred → List Val → Bool} {A : L} {e : E} (heA : M.pid e = A)
    {stPre : MonitorState L Var Pred Val}
    (hcoh : CoherentPreEval M Φ interp A e stPre) :
    let stPost := finishEvent Φ interp A stPre
    StableStateInvariant M Φ interp e stPost.vc stPost.view stPost.var := by
  intro stPost
  refine
    { vc_eq := fun B ↦ by
        rw [finishEvent_vc]
        exact hcoh.vc_eq B
      absent_of_zero := fun B h0 ↦ ?_
      var_eq := fun B f hf x hx ↦ ?_
      view_eq := fun B f hf ψ hψ ↦ ?_ }
  · rw [finishEvent_vc] at h0
    by_cases hBA : B = A
    · subst hBA
      have hpos : 0 < stPre.vc B := by
        rw [hcoh.vc_eq B, ← heA, M.card_causalPastOn_self]
        exact M.localIndex_pos e
      exact (Nat.ne_of_gt hpos h0).elim
    · rw [finishEvent_var]
      exact ⟨(hcoh.remote_absent B hBA h0).2, fun ψ hψ ↦ by
        rw [finishEvent_view_ne Φ interp A stPre hBA ψ]
        exact (hcoh.remote_absent B hBA h0).1 ψ hψ⟩
  · rw [finishEvent_vc] at hf
    rw [finishEvent_var]
    by_cases hBA : B = A
    · subst hBA
      have hvc : stPre.vc B = M.localIndex e := by
        rw [hcoh.vc_eq B, ← heA, M.card_causalPastOn_self]
      have hfe : f = e := by
        rw [hvc, ← heA, M.nthEvent_localIndex] at hf
        exact (Option.some.inj hf).symm
      subst hfe
      exact hcoh.local_var_eq x hx
    · exact (hcoh.remote_defined B hBA f hf).2 x hx
  · rw [finishEvent_vc] at hf
    by_cases hBA : B = A
    · subst hBA
      have hvc : stPre.vc B = M.localIndex e := by
        rw [hcoh.vc_eq B, ← heA, M.card_causalPastOn_self]
      have hfe : f = e := by
        rw [hvc, ← heA, M.nthEvent_localIndex] at hf
        exact (Option.some.inj hf).symm
      subst hfe
      refine ⟨evalFormula interp B stPre ψ,
        finishEvent_view_self Φ interp B stPre hψ,
        local_evaluation M Φ interp heA hcoh hψ⟩
    · rw [finishEvent_view_ne Φ interp A stPre hBA ψ]
      exact (hcoh.remote_defined B hBA f hf).1 ψ hψ

/-- One-step preservation of `PrefixInvariant` when advancing a causally closed prefix
`pre` to `pre ++ [e]`. -/
private theorem prefixInvariant_step [DecidableEq E]
    {M : MSC L E Var Val} {Φ : Finset (Formula L Var Pred)}
    {interp : Pred → List Val → Bool} {initStore : L → Var → Val}
    {effect : E → (Var → Val) → (Var → Val)}
    (heff : EffectConsistent M initStore effect)
    {pre : List E} {e : E}
    (hpref : M.IsCausalPrefix (pre ++ [e]))
    {cfg : DistributedState L E Var Pred Val}
    (hinv : PrefixInvariant M Φ interp initStore pre cfg) :
    PrefixInvariant M Φ interp initStore (pre ++ [e])
      (stepEvent M Φ interp effect cfg e) := by
  let A : L := M.pid e
  have hcoh : CoherentPreEval M Φ interp A e
      (preparePreEval Φ A e effect (incomingMessage M cfg e) (cfg.localState A)) := by
    by_cases hrecv : M.kind e = .recv
    · exact coherentPreEval_recv heff hpref rfl hrecv hinv
    · exact coherentPreEval_nonrecv heff hpref rfl hrecv hinv
  have hstab_e :
      let stPost := (stepEvent M Φ interp effect cfg e).localState A
      StableStateInvariant M Φ interp e stPost.vc stPost.view stPost.var := by
    rw [stepEvent_localState_self, onEvent_fst]
    exact stableStateInvariant_finishEvent rfl hcoh
  have hstore_e : ((stepEvent M Φ interp effect cfg e).localState A).store = M.val e := by
    rw [stepEvent_localState_self, onEvent_fst_store]
    exact (prev_state_properties heff hpref rfl hinv).2.2.2.1
  have he_not : e ∉ pre := (M.not_mem_and_causalLt_mem_of_append_singleton hpref).1
  refine
    { lifeline_empty := fun B hno ↦ ?_
      lifeline_latest := fun B f hf hfB hfmax ↦ ?_
      sent_valid := fun s recvL hs hskind ↦ ?_ }
  · have hBA : B ≠ A := by
      intro hEq
      exact hno e (List.mem_append_right pre (List.mem_singleton_self e)) hEq.symm
    rw [stepEvent_localState_ne M Φ interp effect cfg e hBA]
    exact hinv.lifeline_empty B (fun x hx ↦ hno x (List.mem_append_left [e] hx))
  · by_cases hBA : B = A
    · subst hBA
      have hfe : f = e := by
        rcases List.mem_append.mp hf with hf_pre | hf_sing
        · have hlt : M.localLt f e := (M.mem_prefix_same_pid_iff_localLt hpref hfB).mp hf_pre
          have hge : M.localLe e f :=
            hfmax e (List.mem_append_right pre (List.mem_singleton_self e)) rfl
          exact M.localLe_antisymm (M.localLt_iff.mp hlt).1 hge
        · exact List.mem_singleton.mp hf_sing
      subst hfe
      exact ⟨hstab_e, hstore_e⟩
    · have hf_pre : f ∈ pre := by
        rcases List.mem_append.mp hf with h1 | h2
        · exact h1
        · exact (hBA (hfB.symm.trans (congrArg M.pid (List.mem_singleton.mp h2)))).elim
      rw [stepEvent_localState_ne M Φ interp effect cfg e hBA]
      exact hinv.lifeline_latest B f hf_pre hfB
        (fun g hg hgB ↦ hfmax g (List.mem_append_left [e] hg) hgB)
  · rcases List.mem_append.mp hs with hs_pre | hs_sing
    · have hsne : s ≠ e := fun hEq ↦ he_not (hEq ▸ hs_pre)
      rw [stepEvent_sentMessages_ne M Φ interp effect cfg e hsne]
      exact hinv.sent_valid s recvL hs_pre hskind
    · have hse : s = e := List.mem_singleton.mp hs_sing
      subst hse
      refine ⟨((stepEvent M Φ interp effect cfg s).localState A).toMessage,
        stepEvent_sentMessages_send M Φ interp effect cfg hskind, hstab_e⟩

end ProofHelpers

section MainTheorems

variable [Fintype E] [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]

/-- **Inductive Prefix Invariant (`main.tex:897-986`)**:
Running the distributed monitors along any causally closed prefix `pre` of an MSC `M`
maintains `PrefixInvariant`. -/
theorem prefix_invariant
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (heff : EffectConsistent M initStore effect)
    (pre : List E) (hpref : M.IsCausalPrefix pre) :
    PrefixInvariant M Φ interp initStore pre
      (runMonitor M Φ interp initStore effect pre) := by
  induction pre using List.reverseRecOn with
  | nil =>
    rw [runMonitor_nil]
    exact prefixInvariant_nil M Φ interp initStore
  | append_singleton pre e ih =>
    rw [runMonitor_append_singleton]
    exact prefixInvariant_step heff hpref
      (ih (M.isCausalPrefix_of_append_singleton hpref))

/-- Immediately before evaluating formulas at step `i` of any linear extension `ord`, the
pre-evaluation state produced by Algorithm 1 is coherent (**Definition 5**,
`def:coherent-pre-evaluation`, `main.tex:774-818`). -/
theorem coherentPreEval_at_step
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (heff : EffectConsistent M initStore effect)
    (ord : List E) (hord : M.IsLinearExtension ord)
    (i : Fin ord.length) {A : L} (hA : M.pid ord[i] = A) :
    let cfgPre := runMonitor M Φ interp initStore effect (ord.take i.1)
    CoherentPreEval M Φ interp A ord[i]
      (preparePreEval Φ A ord[i] effect (incomingMessage M cfgPre ord[i])
        (cfgPre.localState A)) := by
  have htake : ord.take (i.1 + 1) = ord.take i.1 ++ [ord[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some]
    rfl
  have hpref : M.IsCausalPrefix (ord.take i.1 ++ [ord[i]]) := by
    rw [← htake]
    exact M.isCausalPrefix_take hord.isCausalPrefix (i.1 + 1)
  have hinv := prefix_invariant M Φ interp initStore effect heff (ord.take i.1)
    (M.isCausalPrefix_of_append_singleton hpref)
  by_cases hrecv : M.kind ord[i] = .recv
  · exact coherentPreEval_recv heff hpref hA hrecv hinv
  · exact coherentPreEval_nonrecv heff hpref hA hrecv hinv

/-- **Lemma 2 (Monitor-state invariants, `lem:monitor-invariants`, `main.tex:877-895`)**.
Fix any linear extension `ord` of the causal order of an MSC `M`, and run Algorithm 1
along `ord`. Immediately after processing event `e = ord[i]` on lifeline `A = M.pid e`,
the monitor state `st` of lifeline `A` satisfies invariants (i)–(iv) for every lifeline `B`. -/
theorem monitor_invariants
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (heff : EffectConsistent M initStore effect)
    (ord : List E) (hord : M.IsLinearExtension ord)
    (i : Fin ord.length) {A : L} (hA : M.pid ord[i] = A) :
    let st := (runMonitor M Φ interp initStore effect (ord.take (i.1 + 1))).localState A
    StableStateInvariant M Φ interp ord[i] st.vc st.view st.var := by
  have htake : ord.take (i.1 + 1) = ord.take i.1 ++ [ord[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some]
    rfl
  have hpref : M.IsCausalPrefix (ord.take (i.1 + 1)) :=
    M.isCausalPrefix_take hord.isCausalPrefix (i.1 + 1)
  have hinv := prefix_invariant M Φ interp initStore effect heff (ord.take (i.1 + 1)) hpref
  have he_mem : ord[i] ∈ ord.take (i.1 + 1) := by
    rw [htake]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have he_max : ∀ f ∈ ord.take (i.1 + 1), M.pid f = A → M.localLe f ord[i] := by
    intro f hf hfA
    rw [htake] at hf hpref
    rcases List.mem_append.mp hf with hf_pre | hf_sing
    · exact (M.localLt_iff.mp
        ((M.mem_prefix_same_pid_iff_localLt hpref (hfA.trans hA.symm)).mp hf_pre)).1
    · exact (List.mem_singleton.mp hf_sing) ▸ M.localLe_refl _
  exact (hinv.lifeline_latest A ord[i] he_mem hA he_max).1

end MainTheorems

section MonitorCorrectness

variable [DecidableEq L] [DecidableEq E] [DecidableEq Var] [DecidableEq Pred]

/-- **Theorem 1 (Monitor correctness, `main.tex:995-1021`)**.
Let `M` be an MSC, fix any linear extension `ord` of its causal order, and run the
distributed monitors along `ord`. For every step `i` processing event `e = ord[i]` on
lifeline `A = M.pid e`, and every monitored formula `φ ∈ Φ`, the runtime truth value
`val_A^e(φ)` computed by Algorithm 1 coincides with the denotational CPL semantics:
`evalAtStep M Φ interp initStore effect ord i φ = true ↔ M.Satisfies interp ord[i] φ`. -/
theorem monitor_correctness
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (heff : EffectConsistent M initStore effect)
    (ord : List E) (hord : M.IsLinearExtension ord)
    (i : Fin ord.length) {φ : Formula L Var Pred} (hφ : φ ∈ Φ) :
    evalAtStep M Φ interp initStore effect ord i φ = true ↔
      M.Satisfies interp ord[i] φ := by
  have : Finite E := M.finite_events
  have : Fintype E := Fintype.ofFinite E
  let A : L := M.pid ord[i]
  have hstab := monitor_invariants M Φ interp initStore effect heff ord hord i (A := A) rfl
  have hsub : φ ∈ sub Φ := mem_sub_of_mem hφ
  have hvc : ((runMonitor M Φ interp initStore effect (ord.take (i.1 + 1))).localState A).vc A =
      M.localIndex ord[i] := by
    rw [hstab.vc_eq A, M.card_causalPastOn_self]
  have hnth : M.nthEvent A
      (((runMonitor M Φ interp initStore effect (ord.take (i.1 + 1))).localState A).vc A) =
      some ord[i] := by
    rw [hvc, M.nthEvent_localIndex]
  obtain ⟨b, hview, hiff⟩ := hstab.view_eq A ord[i] hnth φ hsub
  have heq_view := view_after_step_eq_evalAtStep M Φ interp initStore effect ord i hsub
  rw [heq_view] at hview
  have hb : evalAtStep M Φ interp initStore effect ord i φ = b := Option.some.inj hview
  rw [hb]
  exact hiff

/-- Event-indexed restatement of **Theorem 1 (`main.tex:995-1005`)**:
for any event `e : E` of `M`, any linear extension `ord` of `M`, and any `φ ∈ Φ`,
`evalAtEvent M Φ interp initStore effect ord hord e φ = true ↔ M.Satisfies interp e φ`. -/
theorem monitor_correctness_at_event
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (effect : E → (Var → Val) → (Var → Val))
    (heff : EffectConsistent M initStore effect)
    (ord : List E) (hord : M.IsLinearExtension ord)
    (e : E) {φ : Formula L Var Pred} (hφ : φ ∈ Φ) :
    evalAtEvent M Φ interp initStore effect ord hord e φ = true ↔
      M.Satisfies interp e φ := by
  rw [evalAtEvent_eq_evalAtStep]
  let idx := ord.idxOf e
  have hlt : idx < ord.length := List.idxOf_lt_length_of_mem (hord.mem e)
  have hget : ord[idx]'hlt = e := List.getElem_idxOf hlt
  have hcorr := monitor_correctness M Φ interp initStore effect heff ord hord ⟨idx, hlt⟩ hφ
  simpa [idx, hget] using hcorr

/-- Direct MSC-valuation corollary of **Theorem 1 (`main.tex:995-1005`)**:
using the canonical MSC valuation store update `fun e _ ↦ M.val e` requires no external
store-compatibility hypothesis. -/
theorem monitor_correctness_val
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (initStore : L → Var → Val)
    (ord : List E) (hord : M.IsLinearExtension ord)
    (e : E) {φ : Formula L Var Pred} (hφ : φ ∈ Φ) :
    evalAtEvent M Φ interp initStore (fun ev _ ↦ M.val ev) ord hord e φ = true ↔
      M.Satisfies interp e φ :=
  monitor_correctness_at_event M Φ interp initStore (fun ev _ ↦ M.val ev)
    (effectConsistent_val M initStore) ord hord e hφ

end MonitorCorrectness

end Papers.arxiv_2605_20923
