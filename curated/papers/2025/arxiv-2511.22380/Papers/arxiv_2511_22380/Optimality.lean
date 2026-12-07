module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaya Alpturer, Ron van der Meyden, Sushmita
   Ruj, Godfrey Wong, "Optimality of Simultaneous Consensus with Limited Information Exchange
   (Extended Abstract)", arXiv:2511.22380, https://arxiv.org/abs/2511.22380, DOI:
   https://doi.org/10.4204/EPTCS.437.17. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22380.Framework
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Optimality and Knowledge-Based Programs

This module formalizes all results of Section 3 (`sec:optimality`) of Alpturer, van der Meyden,
Ruj, and Wong, *Optimality of Simultaneous Consensus with Limited Information Exchange
(Extended Abstract)* (`arXiv:2511.22380`), proved unconditionally under standard Lean axioms.

## Main definitions

- `FIPState` and `fipExchange`: the full-information exchange protocol (`sec:framework`, L410–417).
- `Formula.AboutEnvironment`: propositions depending only on initial values and the adversary.
- `StoresAtLeastAsMuch`: preorder comparing information-exchange protocols (`sec:optimality`, L711).
- `kbpOptAction` and `ImplementsKbpOpt`: Program 1 (`\kbp^\opt_i`) and its implementations.

## Main results

- `mt88_lem4`: Lemma `lem:MT88-lem4` (Moses–Tuttle), deciding `v` implies `C_N (∃ v)`.
- `fip_decision_time`: Lemma `lem:FIP decision time` (Dwork–Moses), failure-free runs have no
  common knowledge of initial values before round `min (t + 1) (n - 1)`.
- `mt88_fip_best`: Lemma `lem:MT88 FIP best` (Moses–Tuttle Corollary 6), full-information
  protocols attain common knowledge of environment propositions no later than any protocol.
- `reachable_info`: Lemma `lem:reachable info`.
- `less_info_no_ck`: Proposition `thm:less info no CK`.
- `isSBA_of_implementsKbpOpt`: Section 3 Theorem (L819–824).
- `isOptimumSBA_of_implementsKbpOpt`: Theorem `thm:optimal-sba` (L839–845).
-/

namespace Papers.arxiv_2511_22380

public section

/-! ### Full-Information Exchange Protocol -/

/-- Nonfailed local state of an agent in the full-information exchange protocol (`sec:framework`,
lines 410–417): either an initial value `v` or a previous state together with the full vector of
messages received in the last round. -/
inductive FIPState (n : ℕ) : Type
  | init (v : Fin 2)
  | step (prev : FIPState n) (recv : Fin n → Option (FIPState n))

/-- Clock reading (round number) of a full-information local state. -/
def FIPState.time {n : ℕ} : FIPState n → ℕ
  | .init _ => 0
  | .step prev _ => prev.time + 1

/-- `FIPState.time` on `.init v` returns `0`. -/
@[simp]
theorem FIPState.time_init {n : ℕ} (v : Fin 2) : (FIPState.init (n := n) v).time = 0 := by rfl

/-- `FIPState.time` on `.step prev recv` returns `prev.time + 1`. -/
@[simp]
theorem FIPState.time_step {n : ℕ} (prev : FIPState n) (recv : Fin n → Option (FIPState n)) :
    (FIPState.step prev recv).time = prev.time + 1 := by rfl

/-- Initial value of the agent owning a full-information local state. -/
def FIPState.initVal {n : ℕ} : FIPState n → Fin 2
  | .init v => v
  | .step prev _ => prev.initVal

/-- `FIPState.initVal` on `.init v` returns `v`. -/
@[simp]
theorem FIPState.initVal_init {n : ℕ} (v : Fin 2) : (FIPState.init (n := n) v).initVal = v := by
  rfl

/-- `FIPState.initVal` on `.step prev recv` returns `prev.initVal`. -/
@[simp]
theorem FIPState.initVal_step {n : ℕ} (prev : FIPState n) (recv : Fin n → Option (FIPState n)) :
    (FIPState.step prev recv).initVal = prev.initVal := by rfl

/-- The full-information exchange protocol (`sec:framework`, L410–417): every agent starts with
its initial value, broadcasts its full local state in every round, and records every received
message in its local state. -/
def fipExchange (n : ℕ) : Exchange n (fun _ ↦ FIPState n) (fun _ ↦ FIPState n) :=
  fun _ ↦
    { init := FIPState.init
      init_injective := fun _ _ h ↦ FIPState.init.inj h
      time := FIPState.time
      time_init := fun _ ↦ rfl
      send := fun s _ _ ↦ some s
      update := fun s _ recv ↦ FIPState.step s recv
      time_update := fun _ _ _ ↦ rfl }

/-- Initial state in `fipExchange` is `FIPState.init`. -/
@[simp]
theorem fipExchange_init (n : ℕ) (i : Fin n) (v : Fin 2) :
    (fipExchange n i).init v = FIPState.init v := by rfl

/-- Clock reading in `fipExchange` is `FIPState.time`. -/
@[simp]
theorem fipExchange_time (n : ℕ) (i : Fin n) (s : FIPState n) :
    (fipExchange n i).time s = s.time := by rfl

/-- Message sent in `fipExchange` is the sender's current full local state. -/
@[simp]
theorem fipExchange_send (n : ℕ) (i : Fin n) (s : FIPState n) (a : Action) (j : Fin n) :
    (fipExchange n i).send s a j = some s := by rfl

/-- Update in `fipExchange` records the previous state and received message vector. -/
@[simp]
theorem fipExchange_update (n : ℕ) (i : Fin n) (s : FIPState n) (a : Action)
    (recv : Fin n → Option (FIPState n)) :
    (fipExchange n i).update s a recv = FIPState.step s recv := by rfl

/-- The full-information exchange does not transmit information about actions. -/
theorem fipExchange_actionIndependent (n : ℕ) : (fipExchange n).ActionIndependent := by
  rw [Exchange.actionIndependent_iff]
  intro _ _ _ _
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- `FIPState.initVal` recovers the owning agent's initial value at every nonfailed point. -/
theorem fipState_initVal_eq {n t : ℕ} (P : DecisionProtocol n (fun _ ↦ FIPState n))
    (r : RunId n t) (m : ℕ) (i : Fin n) {s : FIPState n}
    (hs : runState (fipExchange n) P r m i = some s) :
    s.initVal = r.initVal i := by
  induction m generalizing s with
  | zero =>
    simp only [runState_zero, fipExchange_init, Option.some.injEq] at hs
    rw [← hs, FIPState.initVal_init]
  | succ m ih =>
    simp only [runState_succ, fipExchange_send, fipExchange_update] at hs
    cases hprev : runState (fipExchange n) P r m i with
    | none => simp [hprev] at hs
    | some si =>
      simp only [hprev] at hs
      cases hdel : r.adv.deliver m i i with
      | false => simp [hdel] at hs
      | true =>
        simp only [hdel, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at hs
        rw [← hs, FIPState.initVal_step]
        exact ih hprev

/-- Equal local states in the full-information protocol imply equal local states in any
arbitrary protocol `(P, E)` on corresponding runs. -/
theorem fip_refines_any {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (P' : DecisionProtocol n (fun _ ↦ FIPState n))
    {r₁ r₂ : RunId n t} {m : ℕ} {i : Fin n}
    (hfip : runState (fipExchange n) P' r₁ m i = runState (fipExchange n) P' r₂ m i) :
    runState E P r₁ m i = runState E P r₂ m i := by
  induction m generalizing i with
  | zero =>
    simp only [runState_zero, fipExchange_init, Option.some.injEq] at hfip ⊢
    have hv : r₁.initVal i = r₂.initVal i := FIPState.init.inj hfip
    rw [hv]
  | succ m ih =>
    cases h1 : runState (fipExchange n) P' r₁ (m + 1) i with
    | none =>
      have h2 : runState (fipExchange n) P' r₂ (m + 1) i = none := hfip.symm.trans h1
      have ha1 : r₁.adv.isAlive (m + 1) i = false :=
        (runState_eq_none_iff_isAlive_false (fipExchange n) P' r₁ (m + 1) i).mp h1
      have ha2 : r₂.adv.isAlive (m + 1) i = false :=
        (runState_eq_none_iff_isAlive_false (fipExchange n) P' r₂ (m + 1) i).mp h2
      rw [(runState_eq_none_iff_isAlive_false E P r₁ (m + 1) i).mpr ha1,
          (runState_eq_none_iff_isAlive_false E P r₂ (m + 1) i).mpr ha2]
    | some s =>
      have h2 : runState (fipExchange n) P' r₂ (m + 1) i = some s := hfip.symm.trans h1
      rw [runState_succ] at h1 h2
      cases hp1 : runState (fipExchange n) P' r₁ m i with
      | none => simp [hp1] at h1
      | some sp1 =>
        cases hp2 : runState (fipExchange n) P' r₂ m i with
        | none => simp [hp2] at h2
        | some sp2 =>
          simp only [hp1, fipExchange_send, fipExchange_update] at h1
          simp only [hp2, fipExchange_send, fipExchange_update] at h2
          cases hd1 : r₁.adv.deliver m i i with
          | false => simp [hd1] at h1
          | true =>
            cases hd2 : r₂.adv.deliver m i i with
            | false => simp [hd2] at h2
            | true =>
              simp only [hd1, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at h1
              simp only [hd2, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at h2
              have hstepEq := h1.trans h2.symm
              have hsp : sp1 = sp2 := (FIPState.step.inj hstepEq).1
              have hrecvEq := (FIPState.step.inj hstepEq).2
              have hprev : runState E P r₁ m i = runState E P r₂ m i := ih (by rw [hp1, hp2, hsp])
              have hne1 : runState E P r₁ m i ≠ none := by
                rw [runState_ne_none_iff_mem_nonfailed, Adversary.mem_nonfailed]
                have hsome := runState_isSome_iff_isAlive (fipExchange n) P' r₁ m i
                rw [hp1] at hsome
                exact hsome.symm
              obtain ⟨si, hsi1⟩ := Option.ne_none_iff_exists'.mp hne1
              have hsi2 : runState E P r₂ m i = some si := hprev.symm.trans hsi1
              simp only [runState_succ, hsi1, hsi2, hd1, hd2, Bool.true_eq_false, ↓reduceIte,
                Option.some.injEq]
              congr 1
              funext j
              have hj := congrFun hrecvEq j
              by_cases hj1 : r₁.adv.deliver m j i = true
              · simp only [hj1] at hj ⊢
                cases hfj1 : runState (fipExchange n) P' r₁ m j with
                | none =>
                  have hal1 : r₁.adv.isAlive m j = false :=
                    (runState_eq_none_iff_isAlive_false (fipExchange n) P' r₁ m j).mp hfj1
                  have hdrop := r₁.adv.deliver_eq_false_of_isAlive_false (j := i) hal1
                  simp [hdrop] at hj1
                | some sfj1 =>
                  simp only [hfj1] at hj
                  by_cases hj2 : r₂.adv.deliver m j i = true
                  · simp only [hj2, ↓reduceIte] at hj ⊢
                    cases hfj2 : runState (fipExchange n) P' r₂ m j with
                    | none => simp [hfj2] at hj
                    | some sfj2 =>
                      simp only [hfj2, Option.some.injEq] at hj
                      have hjeq : runState E P r₁ m j = runState E P r₂ m j :=
                        ih (by rw [hfj1, hfj2, hj])
                      rw [hjeq]
                  · simp [hj2] at hj
              · simp only [hj1] at hj ⊢
                by_cases hj2 : r₂.adv.deliver m j i = true
                · simp only [hj2, ↓reduceIte] at hj
                  cases hfj2 : runState (fipExchange n) P' r₂ m j with
                  | none =>
                    have hal2 : r₂.adv.isAlive m j = false :=
                      (runState_eq_none_iff_isAlive_false (fipExchange n) P' r₂ m j).mp hfj2
                    have hdrop := r₂.adv.deliver_eq_false_of_isAlive_false (j := i) hal2
                    simp [hdrop] at hj2
                  | some sfj2 => simp [hfj2] at hj
                · simp [hj2]

/-! ### Lemma `lem:MT88-lem4` -/

/-- Semantic form of Lemma `lem:MT88-lem4` (Moses–Tuttle): in any SBA protocol, if a nonfailed
agent `i` decides `v` at `(r, m)`, then `C_N (∃ v)` holds at `(r, m)`. -/
theorem commonKnowledge_existsInitVal_of_isDeciding {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    (hSBA : IsSBA t E P) {r : RunId n t} {m : ℕ} {i : Fin n} {v : Fin 2}
    (hdec : isDeciding E P i v r m) :
    CommonKnowledge E P (existsInitVal v) r m := by
  have hall_at : ∀ (r₀ : RunId n t) (m₀ : ℕ), (∃ j, isDeciding E P j v r₀ m₀) →
      ∀ j ∈ r₀.adv.nonfailed m₀, isDeciding E P j v r₀ m₀ := by
    intro r₀ m₀ ⟨j₀, hj₀⟩ j hj
    obtain ⟨w, hw⟩ := (simultaneity_iff t E P).mp hSBA.simultaneity r₀ m₀ j₀ j v hj₀ hj
    have hvw : v = w := (agreement_iff t E P).mp hSBA.agreement r₀ m₀ m₀ j₀ j v w hj₀ hw
    rwa [hvw]
  have hstep_pres : ∀ (r₁ r₂ : RunId n t) (m₁ m₂ : ℕ),
      (∀ j ∈ r₁.adv.nonfailed m₁, isDeciding E P j v r₁ m₁) →
      NStep E P r₁ m₁ r₂ m₂ →
      (∀ j ∈ r₂.adv.nonfailed m₂, isDeciding E P j v r₂ m₂) ∧
        existsInitVal v r₂ m₂ := by
    intro r₁ r₂ m₁ m₂ hall₁ hst
    obtain ⟨a, ha, hind⟩ := (nStep_iff E P r₁ m₁ r₂ m₂).mp hst
    obtain ⟨s, hs1, hPs⟩ := (isDeciding_iff E P a v r₁ m₁).mp (hall₁ a ha)
    have hs2 : runState E P r₂ m₂ a = some s :=
      Eq.trans (Eq.symm ((indist_iff E P a r₁ m₁ r₂ m₂).mp hind)) hs1
    have hdec2 : isDeciding E P a v r₂ m₂ := (isDeciding_iff E P a v r₂ m₂).mpr ⟨s, hs2, hPs⟩
    exact ⟨hall_at r₂ m₂ ⟨a, hdec2⟩, (validity_iff t E P).mp hSBA.validity r₂ m₂ a v hdec2⟩
  have hprop : ∀ (k : ℕ) (r₁ r₂ : RunId n t) (m₁ m₂ : ℕ),
      (∀ j ∈ r₁.adv.nonfailed m₁, isDeciding E P j v r₁ m₁) →
      NReach E P k r₁ m₁ r₂ m₂ →
      (∀ j ∈ r₂.adv.nonfailed m₂, isDeciding E P j v r₂ m₂) ∧
        (1 ≤ k → existsInitVal v r₂ m₂) := by
    intro k
    induction k with
    | zero =>
      intro r₁ r₂ m₁ m₂ hall₁ hr0
      cases hr0
      exact ⟨hall₁, fun h ↦ by omega⟩
    | succ k ih =>
      intro r₁ r₂ m₁ m₂ hall₁ hr1
      cases hr1 with
      | succ hst hre =>
        obtain ⟨hall_mid, hex_mid⟩ := hstep_pres _ _ _ _ hall₁ hst
        cases k with
        | zero =>
          cases hre
          exact ⟨hall_mid, fun _ ↦ hex_mid⟩
        | succ k' =>
          obtain ⟨hall_end, hex_end⟩ := ih _ _ _ _ hall_mid hre
          exact ⟨hall_end, fun _ ↦ hex_end (Nat.succ_pos k')⟩
  rw [commonKnowledge_iff]
  intro k hk
  rw [iterEveryoneKnows_iff_nReach]
  intro r' m' hreach
  exact (hprop k r r' m m' (hall_at r m ⟨i, hdec⟩) hreach).2 hk

/-- Lemma `lem:MT88-lem4` (`sec:optimality`, lines 654–662, citing Moses–Tuttle [MT88]):
for any run `r` of an SBA protocol generating interpreted system `I` and any `i ∈ N(r, m)`,
if `(I, r, m) ⊨ deciding_i(v)` then `(I, r, m) ⊨ C_N (∃ v)`. (Note that `deciding_i(v)` already
entails `i ∈ N(r, m)`.) -/
theorem mt88_lem4 {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (hSBA : IsSBA t E P) (r : RunId n t) (m : ℕ) (i : Fin n) (v : Fin 2)
    (hdec : (Formula.deciding i v).Satisfies E P r m) :
    (Formula.commonKnowledge (Formula.existsVal v)).Satisfies E P r m := by
  rw [Formula.satisfies_deciding] at hdec
  rw [Formula.satisfies_commonKnowledge]
  exact (commonKnowledge_congr E P (fun r' m' ↦ Formula.satisfies_existsVal E P v r' m') r m).mpr
    (commonKnowledge_existsInitVal_of_isDeciding hSBA hdec)

/-! ### Lemma `lem:FIP decision time` (Silencing-Chain Indistinguishability) -/

/-- Modify adversary `F` so that agent `x` is silent (crashed, sending nothing) from round
`r + 1` (0-indexed step `r`) onward. -/
private def silenceFrom {n t : ℕ} (F : Adversary n t) (r : ℕ) (x : Fin n)
    (hcard : (F.faultySet ∪ {x}).card ≤ t) : Adversary n t where
  deliver k i j := if i = x ∧ r ≤ k then false else F.deliver k i j
  crash_of_drop k i j h := by
    split_ifs at h ⊢ with hix
    · rfl
    · exact F.crash_of_drop k i j h
  stay_crashed k k' i j hlt h := by
    by_cases h1 : i = x ∧ r ≤ k
    · have h2 : i = x ∧ r ≤ k' := ⟨h1.1, by omega⟩
      simp [h2]
    · simp only [h1, ↓reduceIte] at h
      have hF := F.stay_crashed k k' i j hlt h
      by_cases h2 : i = x ∧ r ≤ k'
      · simp [h2]
      · simp [h2, hF]
  card_faulty_le S hS := by
    have hsub : S ⊆ F.faultySet ∪ {x} := by
      intro i hi
      obtain ⟨k, hk⟩ := hS i hi
      rw [Finset.mem_union, Finset.mem_singleton, F.mem_faultySet]
      by_cases hix : i = x
      · exact Or.inr hix
      · simp only [hix, false_and, ↓reduceIte] at hk
        exact Or.inl ⟨k, hk⟩
    exact le_trans (Finset.card_le_card hsub) hcard

/-- Modify adversary `F` so that agent `x` crashes at step `r` delivering only to recipients in
`S \ {x}`, and sends nothing in all steps `k > r`. -/
private def crashAtWithRecv {n t : ℕ} (F : Adversary n t) (r : ℕ) (x : Fin n)
    (S : Finset (Fin n)) (hcard : (F.faultySet ∪ {x}).card ≤ t) : Adversary n t where
  deliver k i j :=
    if i = x ∧ k = r then
      F.deliver k i j && decide (j ∈ S ∧ j ≠ x)
    else if i = x ∧ r < k then
      false
    else
      F.deliver k i j
  crash_of_drop k i j h := by
    by_cases h1 : i = x ∧ k = r
    · simp [h1]
    · by_cases h2 : i = x ∧ r < k
      · simp [h2]
      · simp only [h1, h2, ↓reduceIte] at h ⊢
        exact F.crash_of_drop k i j h
  stay_crashed k k' i j hlt h := by
    split_ifs at h ⊢ with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try rfl
    all_goals try omega
    all_goals (have hF := F.stay_crashed k k' i j hlt h; simp [hF])
  card_faulty_le T hT := by
    have hsub : T ⊆ F.faultySet ∪ {x} := by
      intro i hi
      obtain ⟨k, hk⟩ := hT i hi
      rw [Finset.mem_union, Finset.mem_singleton, F.mem_faultySet]
      by_cases hix : i = x
      · exact Or.inr hix
      · simp only [hix, false_and, ↓reduceIte] at hk
        exact Or.inl ⟨k, hk⟩
    exact le_trans (Finset.card_le_card hsub) hcard

private theorem faultySet_crashAtWithRecv_subset {n t : ℕ} (F : Adversary n t) (r : ℕ)
    (x : Fin n) (S : Finset (Fin n)) (hcard : (F.faultySet ∪ {x}).card ≤ t) :
    (crashAtWithRecv F r x S hcard).faultySet ⊆ F.faultySet ∪ {x} := by
  intro i hi
  rw [Adversary.mem_faultySet] at hi
  obtain ⟨k, hk⟩ := hi
  rw [Finset.mem_union, Finset.mem_singleton, F.mem_faultySet]
  by_cases hix : i = x
  · exact Or.inr hix
  · simp only [crashAtWithRecv, hix, false_and, ↓reduceIte] at hk
    exact Or.inl ⟨k, hk⟩

private theorem runState_eq_of_agree_except {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r₁ r₂ : RunId n t) (y : Fin n) (m : ℕ)
    (hinit : ∀ z ≠ y, r₁.initVal z = r₂.initVal z)
    (hdel : ∀ k < m, ∀ a z, z ≠ y →
      (a = y → r₁.adv.deliver k y z = false ∧ r₂.adv.deliver k y z = false) ∧
      (a ≠ y → r₁.adv.deliver k a z = r₂.adv.deliver k a z)) :
    ∀ z ≠ y, runState E P r₁ m z = runState E P r₂ m z := by
  induction m with
  | zero =>
    intro z hz
    simp only [runState_zero, hinit z hz]
  | succ m ih =>
    intro z hz
    have hih : ∀ w ≠ y, runState E P r₁ m w = runState E P r₂ m w :=
      ih fun k hk a w hw ↦ hdel k (Nat.lt_succ_of_lt hk) a w hw
    have hzz : r₁.adv.deliver m z z = r₂.adv.deliver m z z :=
      (hdel m (Nat.lt_succ_self m) z z hz).2 hz
    simp only [runState_succ, hih z hz, hzz]
    cases hst : runState E P r₂ m z with
    | none => rfl
    | some sz =>
      cases hd : r₂.adv.deliver m z z with
      | false => simp
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, Option.some.injEq]
        congr 1
        funext a
        by_cases hay : a = y
        · subst hay
          obtain ⟨hy1, hy2⟩ := (hdel m (Nat.lt_succ_self m) a z hz).1 rfl
          simp [hy1, hy2]
        · have haz := (hdel m (Nat.lt_succ_self m) a z hz).2 hay
          rw [haz, hih a hay]

private theorem runState_eq_of_agree_before_and_except {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r₁ r₂ : RunId n t) (r : ℕ) (y : Fin n) (m : ℕ)
    (hinit : r₁.initVal = r₂.initVal)
    (hbefore : ∀ k < r, ∀ a z, r₁.adv.deliver k a z = r₂.adv.deliver k a z)
    (hat : ∀ a z, z ≠ y → r₁.adv.deliver r a z = r₂.adv.deliver r a z)
    (hafter : ∀ k, r < k → k < m → ∀ a z, z ≠ y →
      (a = y → r₁.adv.deliver k y z = false ∧ r₂.adv.deliver k y z = false) ∧
      (a ≠ y → r₁.adv.deliver k a z = r₂.adv.deliver k a z)) :
    ∀ z ≠ y, runState E P r₁ m z = runState E P r₂ m z := by
  have hpre : ∀ k ≤ r, ∀ z, runState E P r₁ k z = runState E P r₂ k z := by
    intro k hk
    induction k with
    | zero =>
      intro z
      simp [runState_zero, hinit]
    | succ k ih =>
      intro z
      have hklt : k < r := by omega
      have hih := ih (by omega)
      simp only [runState_succ, hih, hbefore k hklt]
  induction m with
  | zero =>
    intro z _
    simp [runState_zero, hinit]
  | succ m ih =>
    intro z hz
    by_cases hmr : m < r
    · exact hpre (m + 1) (by omega) z
    · by_cases hmeq : m = r
      · subst hmeq
        have hprev := hpre m (le_refl m)
        simp only [runState_succ, hprev, hat _ z hz]
      · have hgt : r < m := by omega
        have hih : ∀ w ≠ y, runState E P r₁ m w = runState E P r₂ m w :=
          ih fun k h1 h2 a w hw ↦ hafter k h1 (Nat.lt_succ_of_lt h2) a w hw
        have hzz := (hafter m hgt (Nat.lt_succ_self m) z z hz).2 hz
        simp only [runState_succ, hih z hz, hzz]
        cases hst : runState E P r₂ m z with
        | none => rfl
        | some sz =>
          cases hd : r₂.adv.deliver m z z with
          | false => simp
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte, Option.some.injEq]
            congr 1
            funext a
            by_cases hay : a = y
            · subst hay
              obtain ⟨hy1, hy2⟩ := (hafter m hgt (Nat.lt_succ_self m) a z hz).1 rfl
              simp [hy1, hy2]
            · have haz := (hafter m hgt (Nat.lt_succ_self m) a z hz).2 hay
              rw [haz, hih a hay]

private theorem exists_agent_not_mem {n : ℕ} (S : Finset (Fin n)) (h : S.card < n) :
    ∃ z : Fin n, z ∉ S := by
  by_contra hall
  push Not at hall
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [huniv, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Reverse-induction silencing lemma: when `m ≤ t` and `m + 2 ≤ n`, for any `r < m`, any
adversary `F` whose faulty set has size `≤ r` and consists solely of agents already crashed by
time `r`, and any non-faulty agent `x`, `(v, F)` is `N`-connected at time `m` to
`(v, silenceFrom F r x)`. -/
private theorem nConnected_silenceFrom {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (m : ℕ) (hmt : m ≤ t) (hmn : m + 2 ≤ n) :
    ∀ d : ℕ, d ≤ m → ∀ r : ℕ, r + d = m → 1 ≤ d →
      ∀ (v : Fin n → Fin 2) (F : Adversary n t),
        F.faultySet.card ≤ r →
        (∀ i ∈ F.faultySet, F.isAlive r i = false) →
        ∀ (x : Fin n), x ∉ F.faultySet →
        ∀ (hcard : (F.faultySet ∪ {x}).card ≤ t),
      NConnected E P ⟨v, F⟩ m ⟨v, silenceFrom F r x hcard⟩ m := by
  intro d
  induction d with
  | zero => intro _ _ _ h1; omega
  | succ d ih =>
    intro hdm r hrd _ v F hFcard hFcrashed x hx hcard
    -- Step 1: Connect F to crashAtWithRecv F r x Finset.univ
    have hF_to_all :
        NConnected E P ⟨v, F⟩ m ⟨v, crashAtWithRecv F r x Finset.univ hcard⟩ m := by
      have hcardUx : (F.faultySet ∪ {x}).card < n := by
        have := Finset.card_union_le F.faultySet {x}
        simp only [Finset.card_singleton] at this
        omega
      obtain ⟨z, hz⟩ := exists_agent_not_mem (F.faultySet ∪ {x}) hcardUx
      have hzx : z ≠ x := fun h ↦ hz (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hzF : z ∉ F.faultySet := fun h ↦ hz (Finset.mem_union_left _ h)
      have hzal : z ∈ F.nonfailed m := by
        rw [F.mem_nonfailed, F.isAlive_iff_forall_lt]
        intro k _
        by_contra hne
        exact hzF ((F.mem_faultySet z).mpr ⟨k, Bool.eq_false_iff.mpr hne⟩)
      cases d with
      | zero =>
        apply NConnected.of_step
        refine NStep.mk z hzal ((indist_iff E P z _ _ _ _).mpr ?_)
        exact runState_eq_of_agree_before_and_except E P ⟨v, F⟩
          ⟨v, crashAtWithRecv F r x Finset.univ hcard⟩ r x m rfl
          (fun k hk a w ↦ by
            have h1 : ¬ (a = x ∧ k = r) := by omega
            have h2 : ¬ (a = x ∧ r < k) := by omega
            simp only [crashAtWithRecv, h1, h2, ↓reduceIte])
          (fun a w hw ↦ by
            by_cases hax : a = x
            · subst hax
              simp [crashAtWithRecv, hw]
            · simp [crashAtWithRecv, hax])
          (fun k hk1 hk2 ↦ by omega) z hzx
      | succ d' =>
        have hconn1 := ih (by omega) (r + 1) (by omega) (Nat.succ_pos d') v F
          (by omega)
          (fun i hi ↦ by
            have h0 := hFcrashed i hi
            by_contra hne
            have ht : F.isAlive (r + 1) i = true := Bool.eq_true_of_not_eq_false hne
            have := F.isAlive_of_le (Nat.le_succ r) ht
            simp [h0] at this)
          x hx hcard
        have hzal1 : z ∈ (silenceFrom F (r + 1) x hcard).nonfailed m := by
          rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
          intro k _
          simp only [silenceFrom, hzx, false_and, ↓reduceIte]
          by_contra hne
          exact hzF ((F.mem_faultySet z).mpr ⟨k, Bool.eq_false_iff.mpr hne⟩)
        have hstep : NStep E P ⟨v, silenceFrom F (r + 1) x hcard⟩ m
            ⟨v, crashAtWithRecv F r x Finset.univ hcard⟩ m := by
          refine NStep.mk z hzal1 ((indist_iff E P z _ _ _ _).mpr ?_)
          exact runState_eq_of_agree_before_and_except E P
            ⟨v, silenceFrom F (r + 1) x hcard⟩
            ⟨v, crashAtWithRecv F r x Finset.univ hcard⟩ r x m rfl
            (fun k hk a w ↦ by
              have h0 : ¬ (a = x ∧ r + 1 ≤ k) := by omega
              have h1 : ¬ (a = x ∧ k = r) := by omega
              have h2 : ¬ (a = x ∧ r < k) := by omega
              simp only [silenceFrom, crashAtWithRecv, h0, h1, h2, ↓reduceIte])
            (fun a w hw ↦ by
              have h0 : ¬ (r + 1 ≤ r) := by omega
              by_cases hax : a = x
              · subst hax
                simp only [silenceFrom, crashAtWithRecv, true_and, h0, ↓reduceIte,
                  Finset.mem_univ, decide_eq_true_eq.mpr hw, Bool.and_true]
              · simp only [silenceFrom, crashAtWithRecv, hax, false_and, ↓reduceIte])
            (fun k hk1 _ a w _ ↦ by
              constructor
              · intro hay
                subst hay
                have hle : r + 1 ≤ k := by omega
                have hne : k ≠ r := by omega
                simp only [silenceFrom, crashAtWithRecv, true_and, hle, hne, hk1, ↓reduceIte,
                  and_self]
              · intro hay
                simp only [silenceFrom, crashAtWithRecv, hay, false_and, ↓reduceIte]) z hzx
        exact hconn1.trans (NConnected.of_step hstep)
    -- Step 2: Remove recipients S one by one until S = ∅
    have hremove : ∀ S : Finset (Fin n),
        NConnected E P ⟨v, crashAtWithRecv F r x S hcard⟩ m
          ⟨v, crashAtWithRecv F r x ∅ hcard⟩ m := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact NConnected.refl _ _ _ _
      | @insert y S hy ihS =>
        refine NConnected.trans ?_ ihS
        let FS := crashAtWithRecv F r x (insert y S) hcard
        let FS' := crashAtWithRecv F r x S hcard
        change NConnected E P ⟨v, FS⟩ m ⟨v, FS'⟩ m
        by_cases hyx : y = x
        · subst hyx
          have heq : FS = FS' := by
            ext k a w
            simp only [FS, FS', crashAtWithRecv]
            by_cases h1 : a = y ∧ k = r
            · simp only [h1, and_self, ↓reduceIte, Finset.mem_insert]
              by_cases hwy : w = y <;> simp [hwy]
            · simp [h1]
          rw [heq]
          exact NConnected.refl _ _ _ _
        · by_cases hyF : y ∈ F.faultySet
          · have hcardUx : (F.faultySet ∪ {x}).card < n := by
              have := Finset.card_union_le F.faultySet {x}
              simp only [Finset.card_singleton] at this
              omega
            obtain ⟨z, hz⟩ := exists_agent_not_mem (F.faultySet ∪ {x}) hcardUx
            have hzy : z ≠ y := fun h ↦ hz (Finset.mem_union_left _ (h ▸ hyF))
            have hzx : z ≠ x := fun h ↦ hz (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
            have hzF : z ∉ F.faultySet := fun h ↦ hz (Finset.mem_union_left _ h)
            have hzal : z ∈ FS.nonfailed m := by
              rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
              intro k _
              simp only [FS, crashAtWithRecv, hzx, false_and, ↓reduceIte]
              by_contra hne
              exact hzF ((F.mem_faultySet z).mpr ⟨k, Bool.eq_false_iff.mpr hne⟩)
            apply NConnected.of_step
            refine NStep.mk z hzal ((indist_iff E P z _ _ _ _).mpr ?_)
            have hydead : F.isAlive r y = false := hFcrashed y hyF
            exact runState_eq_of_agree_before_and_except E P ⟨v, FS⟩ ⟨v, FS'⟩ r y m rfl
              (fun k hk a w ↦ by
                have h1 : ¬ (a = x ∧ k = r) := by omega
                have h2 : ¬ (a = x ∧ r < k) := by omega
                simp only [FS, FS', crashAtWithRecv, h1, h2, ↓reduceIte])
              (fun a w hw ↦ by
                by_cases hax : a = x
                · subst hax
                  simp [FS, FS', crashAtWithRecv, hw]
                · simp [FS, FS', crashAtWithRecv, hax])
              (fun k hk1 _ a w _ ↦ by
                constructor
                · intro hay
                  subst hay
                  have hne : ¬ (a = x ∧ k = r) := by omega
                  have hlt : ¬ (a = x ∧ r < k) := fun h ↦ hyx h.1
                  have hdeadk : F.deliver k a w = false := by
                    cases hr : r with
                    | zero => simp [hr] at hydead
                    | succ r' =>
                      exact F.stay_crashed r' k a w (by omega) (by simpa [hr] using hydead)
                  simp only [FS, FS', crashAtWithRecv, hne, hlt, ↓reduceIte, hdeadk, and_self]
                · intro hay
                  have hne : ¬ (a = x ∧ k = r) := by omega
                  simp only [FS, FS', crashAtWithRecv, hne, ↓reduceIte]) z hzy
          · have hcardUxy : (F.faultySet ∪ {x} ∪ {y}).card < n := by
              have h1 := Finset.card_union_le (F.faultySet ∪ {x}) {y}
              have h2 := Finset.card_union_le F.faultySet {x}
              simp only [Finset.card_singleton] at h1 h2
              omega
            obtain ⟨z, hz⟩ := exists_agent_not_mem (F.faultySet ∪ {x} ∪ {y}) hcardUxy
            have hzy : z ≠ y := fun h ↦ hz (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
            have hzx : z ≠ x := fun h ↦
              hz (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
            have hzF : z ∉ F.faultySet := fun h ↦
              hz (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            cases d with
            | zero =>
              have hzal : z ∈ FS.nonfailed m := by
                rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
                intro k _
                simp only [FS, crashAtWithRecv, hzx, false_and, ↓reduceIte]
                by_contra hne
                exact hzF ((F.mem_faultySet z).mpr ⟨k, Bool.eq_false_iff.mpr hne⟩)
              apply NConnected.of_step
              refine NStep.mk z hzal ((indist_iff E P z _ _ _ _).mpr ?_)
              exact runState_eq_of_agree_before_and_except E P ⟨v, FS⟩ ⟨v, FS'⟩ r y m rfl
                (fun k hk a w ↦ by
                  have h1 : ¬ (a = x ∧ k = r) := by omega
                  have h2 : ¬ (a = x ∧ r < k) := by omega
                  simp only [FS, FS', crashAtWithRecv, h1, h2, ↓reduceIte])
                (fun a w hw ↦ by
                  by_cases hax : a = x
                  · subst hax
                    simp [FS, FS', crashAtWithRecv, hw]
                  · simp [FS, FS', crashAtWithRecv, hax])
                (fun k hk1 hk2 ↦ by omega) z hzy
            | succ d' =>
              have hFS_sub : FS.faultySet ⊆ F.faultySet ∪ {x} :=
                faultySet_crashAtWithRecv_subset F r x (insert y S) hcard
              have hFS'_sub : FS'.faultySet ⊆ F.faultySet ∪ {x} :=
                faultySet_crashAtWithRecv_subset F r x S hcard
              have hcard_base : (F.faultySet ∪ {x}).card ≤ r + 1 := by
                have := Finset.card_union_le F.faultySet {x}
                simp only [Finset.card_singleton] at this
                omega
              have hFS_card : FS.faultySet.card ≤ r + 1 :=
                le_trans (Finset.card_le_card hFS_sub) hcard_base
              have hFS'_card : FS'.faultySet.card ≤ r + 1 :=
                le_trans (Finset.card_le_card hFS'_sub) hcard_base
              have hFS_y : y ∉ FS.faultySet := fun h ↦ by
                have := hFS_sub h
                simp [hyF, hyx] at this
              have hFS'_y : y ∉ FS'.faultySet := fun h ↦ by
                have := hFS'_sub h
                simp [hyF, hyx] at this
              have hcard_y1 : (FS.faultySet ∪ {y}).card ≤ t := by
                have := Finset.card_union_le FS.faultySet {y}
                simp only [Finset.card_singleton] at this
                omega
              have hcard_y2 : (FS'.faultySet ∪ {y}).card ≤ t := by
                have := Finset.card_union_le FS'.faultySet {y}
                simp only [Finset.card_singleton] at this
                omega
              have hcr1 : ∀ i ∈ FS.faultySet, FS.isAlive (r + 1) i = false := by
                intro i hi
                have hmem := hFS_sub hi
                rw [Finset.mem_union, Finset.mem_singleton] at hmem
                rcases hmem with hiF | rfl
                · have h0 := hFcrashed i hiF
                  have hdrop := F.deliver_eq_false_of_isAlive_false (j := i) h0
                  simp only [FS, Adversary.isAlive_succ, crashAtWithRecv]
                  by_cases hix : i = x
                  · simp [hix]
                  · simp [hix, hdrop]
                · simp [FS, Adversary.isAlive_succ, crashAtWithRecv]
              have hcr2 : ∀ i ∈ FS'.faultySet, FS'.isAlive (r + 1) i = false := by
                intro i hi
                have hmem := hFS'_sub hi
                rw [Finset.mem_union, Finset.mem_singleton] at hmem
                rcases hmem with hiF | rfl
                · have h0 := hFcrashed i hiF
                  have hdrop := F.deliver_eq_false_of_isAlive_false (j := i) h0
                  simp only [FS', Adversary.isAlive_succ, crashAtWithRecv]
                  by_cases hix : i = x
                  · simp [hix]
                  · simp [hix, hdrop]
                · simp [FS', Adversary.isAlive_succ, crashAtWithRecv]
              have h1 := ih (by omega) (r + 1) (by omega) (Nat.succ_pos d') v FS
                hFS_card hcr1 y hFS_y hcard_y1
              have h2 := ih (by omega) (r + 1) (by omega) (Nat.succ_pos d') v FS'
                hFS'_card hcr2 y hFS'_y hcard_y2
              have hzal : z ∈ (silenceFrom FS (r + 1) y hcard_y1).nonfailed m := by
                rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
                intro k _
                simp only [silenceFrom, FS, crashAtWithRecv, hzy, hzx, false_and, ↓reduceIte]
                by_contra hne
                exact hzF ((F.mem_faultySet z).mpr ⟨k, Bool.eq_false_iff.mpr hne⟩)
              have hmid : NStep E P ⟨v, silenceFrom FS (r + 1) y hcard_y1⟩ m
                  ⟨v, silenceFrom FS' (r + 1) y hcard_y2⟩ m := by
                refine NStep.mk z hzal ((indist_iff E P z _ _ _ _).mpr ?_)
                exact runState_eq_of_agree_before_and_except E P
                  ⟨v, silenceFrom FS (r + 1) y hcard_y1⟩
                  ⟨v, silenceFrom FS' (r + 1) y hcard_y2⟩ r y m rfl
                  (fun k hk a w ↦ by
                    have h0 : ¬ (a = y ∧ r + 1 ≤ k) := by omega
                    have h1' : ¬ (a = x ∧ k = r) := by omega
                    have h2' : ¬ (a = x ∧ r < k) := by omega
                    simp only [silenceFrom, FS, FS', crashAtWithRecv, h0, h1', h2', ↓reduceIte])
                  (fun a w hw ↦ by
                    have h0 : ¬ (a = y ∧ r + 1 ≤ r) := by omega
                    by_cases hax : a = x
                    · subst hax
                      simp only [silenceFrom, FS, FS', crashAtWithRecv, h0, ↓reduceIte,
                        and_self, Finset.mem_insert, hw, false_or]
                    · simp only [silenceFrom, FS, FS', crashAtWithRecv, h0, hax, false_and,
                        ↓reduceIte])
                  (fun k hk1 _ a w _ ↦ by
                    constructor
                    · intro hay
                      subst hay
                      have hle : r + 1 ≤ k := by omega
                      simp [silenceFrom, hle]
                    · intro hay
                      have h1' : ¬ (a = x ∧ k = r) := by omega
                      simp [silenceFrom, FS, FS', crashAtWithRecv, hay, h1']) z hzy
              exact h1.trans ((NConnected.of_step hmid).trans h2.symm)
    -- Step 3: crashAtWithRecv F r x ∅ equals silenceFrom F r x
    have hempty_eq : crashAtWithRecv F r x ∅ hcard = silenceFrom F r x hcard := by
      ext k a w
      simp only [crashAtWithRecv, silenceFrom]
      by_cases hax : a = x
      · subst hax
        by_cases hkr : k = r
        · subst hkr
          simp
        · by_cases hlt : r < k
          · have hle : r ≤ k := by omega
            simp [hkr, hlt, hle]
          · have hnotle : ¬ r ≤ k := by omega
            simp [hkr, hlt, hnotle]
      · simp [hax]
    rw [← hempty_eq]
    exact hF_to_all.trans (hremove Finset.univ)

/-- Any two failure-free runs are `N`-connected at any time `m < min (t + 1) (n - 1)` in any
protocol `(P, E)` under `Crash_t`. -/
theorem nConnected_failureFree_of_lt_min {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (v₁ v₂ : Fin n → Fin 2) {m : ℕ} (hm : m < min (t + 1) (n - 1)) :
    NConnected E P ⟨v₁, Adversary.failureFree n t⟩ m ⟨v₂, Adversary.failureFree n t⟩ m := by
  have hmt : m ≤ t := by omega
  have hmn : m + 2 ≤ n := by omega
  have hflip : ∀ (v : Fin n → Fin 2) (a : Fin n) (b : Fin 2),
      NConnected E P ⟨v, Adversary.failureFree n t⟩ m
        ⟨Function.update v a b, Adversary.failureFree n t⟩ m := by
    intro v a b
    have hcarda : ({a} : Finset (Fin n)).card < n := by
      simp only [Finset.card_singleton]
      omega
    obtain ⟨z, hz⟩ := exists_agent_not_mem {a} hcarda
    have hza : z ≠ a := fun h ↦ hz (Finset.mem_singleton.mpr h)
    cases m with
    | zero =>
      apply NConnected.of_step
      refine NStep.mk z (by simp [Adversary.mem_nonfailed]) ((indist_iff E P z _ _ _ _).mpr ?_)
      simp [runState_zero, Function.update_of_ne hza]
    | succ m' =>
      have hff_empty : (Adversary.failureFree n t).faultySet = ∅ := by
        ext i
        simp [Adversary.mem_faultySet]
      have hcard : ((Adversary.failureFree n t).faultySet ∪ {a}).card ≤ t := by
        rw [hff_empty, Finset.empty_union, Finset.card_singleton]
        omega
      have ha_not : a ∉ (Adversary.failureFree n t).faultySet := by
        simp [hff_empty]
      have h1 := nConnected_silenceFrom E P (m' + 1) hmt hmn (m' + 1) (le_refl _) 0
        (by omega) (Nat.succ_pos m') v (Adversary.failureFree n t)
        (by simp [hff_empty]) (fun i hi ↦ by simp [hff_empty] at hi) a ha_not hcard
      have h2 := nConnected_silenceFrom E P (m' + 1) hmt hmn (m' + 1) (le_refl _) 0
        (by omega) (Nat.succ_pos m') (Function.update v a b) (Adversary.failureFree n t)
        (by simp [hff_empty]) (fun i hi ↦ by simp [hff_empty] at hi) a ha_not hcard
      have hzal : z ∈ (silenceFrom (Adversary.failureFree n t) 0 a hcard).nonfailed (m' + 1) := by
        rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
        intro k _
        simp [silenceFrom, hza]
      have hmid : NStep E P
          ⟨v, silenceFrom (Adversary.failureFree n t) 0 a hcard⟩ (m' + 1)
          ⟨Function.update v a b, silenceFrom (Adversary.failureFree n t) 0 a hcard⟩ (m' + 1) := by
        refine NStep.mk z hzal ((indist_iff E P z _ _ _ _).mpr ?_)
        exact runState_eq_of_agree_except E P
          ⟨v, silenceFrom (Adversary.failureFree n t) 0 a hcard⟩
          ⟨Function.update v a b, silenceFrom (Adversary.failureFree n t) 0 a hcard⟩
          a (m' + 1)
          (fun w hw ↦ (Function.update_of_ne hw b v).symm)
          (fun k _ u w _ ↦ ⟨fun hu ↦ by subst hu; simp [silenceFrom], fun _ ↦ rfl⟩)
          z hza
      exact h1.trans ((NConnected.of_step hmid).trans h2.symm)
  have hstep_set : ∀ S : Finset (Fin n),
      NConnected E P ⟨v₁, Adversary.failureFree n t⟩ m
        ⟨fun i ↦ if i ∈ S then v₂ i else v₁ i, Adversary.failureFree n t⟩ m := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact NConnected.refl _ _ _ _
    | @insert a S ha ihS =>
      refine ihS.trans ?_
      have hupd : (fun i ↦ if i ∈ insert a S then v₂ i else v₁ i) =
          Function.update (fun i ↦ if i ∈ S then v₂ i else v₁ i) a (v₂ a) := by
        funext i
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia]
      rw [hupd]
      exact hflip (fun i ↦ if i ∈ S then v₂ i else v₁ i) a (v₂ a)
  have hall := hstep_set Finset.univ
  simpa using hall

/-- Lemma `lem:FIP decision time` (`sec:optimality`, lines 676–683, citing Dwork–Moses [DM90]):
for any failure-free run `r` of a protocol `(P, E)` in `Crash_t` and any time
`m < min (t + 1) (n - 1)`, neither `C_N (∃ 0)` nor `C_N (∃ 1)` holds at `(r, m)`. -/
theorem fip_decision_time {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (hff : r.adv.IsFailureFree) {m : ℕ}
    (hm : m < min (t + 1) (n - 1)) :
    ((Formula.not (Formula.commonKnowledge (Formula.existsVal 0))).and
      (Formula.not (Formula.commonKnowledge (Formula.existsVal 1)))).Satisfies E P r m := by
  have hn : 0 < n := by omega
  have hreq : r = ⟨r.initVal, Adversary.failureFree n t⟩ := by
    ext i
    · rfl
    · exact congrFun (congrFun (congrFun (congrArg Adversary.deliver
        (r.adv.eq_failureFree_of_isFailureFree hff)) _) _) _
  have hne : ((Adversary.failureFree n t).nonfailed m).Nonempty := by
    refine ⟨⟨0, hn⟩, ?_⟩
    rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
    intro k _
    exact Adversary.failureFree_deliver n t k ⟨0, hn⟩ ⟨0, hn⟩
  rw [hreq]
  simp only [Formula.satisfies_and, Formula.satisfies_not, Formula.satisfies_commonKnowledge]
  constructor
  · intro hck
    have hconn := nConnected_failureFree_of_lt_min E P r.initVal (fun _ ↦ 1) hm
    have hsat := commonKnowledge_eval_of_nConnected hne hck hconn
    rw [Formula.satisfies_existsVal, existsInitVal_iff] at hsat
    obtain ⟨j, hj⟩ := hsat
    simp at hj
  · intro hck
    have hconn := nConnected_failureFree_of_lt_min E P r.initVal (fun _ ↦ 0) hm
    have hsat := commonKnowledge_eval_of_nConnected hne hck hconn
    rw [Formula.satisfies_existsVal, existsInitVal_iff] at hsat
    obtain ⟨j, hj⟩ := hsat
    simp at hj

/-! ### Environment Propositions and Lemma `lem:MT88 FIP best` -/

/-- A formula `φ` is **about the environment** (`sec:optimality`, lines 687–691) if its truth
value at corresponding points `(r, m)` is the same in every interpreted system `I_{P, E, Crash_t}`.
-/
def Formula.AboutEnvironment (n t : ℕ) (φ : Formula n) : Prop :=
  ∀ {State₁ Msg₁ State₂ Msg₂ : Fin n → Type}
    (E₁ : Exchange n State₁ Msg₁) (P₁ : DecisionProtocol n State₁)
    (E₂ : Exchange n State₂ Msg₂) (P₂ : DecisionProtocol n State₂)
    (r : RunId n t) (m : ℕ),
    φ.Satisfies E₁ P₁ r m ↔ φ.Satisfies E₂ P₂ r m

/-- Characterization of `Formula.AboutEnvironment`. -/
theorem Formula.aboutEnvironment_iff (n t : ℕ) (φ : Formula n) :
    φ.AboutEnvironment n t ↔
      ∀ {State₁ Msg₁ State₂ Msg₂ : Fin n → Type}
        (E₁ : Exchange n State₁ Msg₁) (P₁ : DecisionProtocol n State₁)
        (E₂ : Exchange n State₂ Msg₂) (P₂ : DecisionProtocol n State₂)
        (r : RunId n t) (m : ℕ),
        φ.Satisfies E₁ P₁ r m ↔ φ.Satisfies E₂ P₂ r m := by rfl

/-- `Formula.existsVal v` is about the environment. -/
theorem Formula.existsVal_aboutEnvironment (n t : ℕ) (v : Fin 2) :
    (Formula.existsVal v : Formula n).AboutEnvironment n t := by
  rw [Formula.aboutEnvironment_iff]
  intro _ _ _ _ E₁ P₁ E₂ P₂ r m
  simp only [Formula.satisfies_existsVal]

/-- Lemma `lem:MT88 FIP best` (`sec:optimality`, lines 693–707, citing Moses–Tuttle [MT88,
Corollary 6]): if `φ` is about the environment and `(I_{P, E}, r, m) ⊨ C_N φ`, then
`(I_{P', E_FIP}, r, m) ⊨ C_N φ` for the corresponding run of the full-information protocol. -/
theorem mt88_fip_best {n t : ℕ} {State Msg : Fin n → Type}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (P' : DecisionProtocol n (fun _ ↦ FIPState n))
    (φ : Formula n) (hEnv : φ.AboutEnvironment n t)
    (r : RunId n t) (m : ℕ)
    (hck : (Formula.commonKnowledge φ).Satisfies E P r m) :
    (Formula.commonKnowledge φ).Satisfies (fipExchange n) P' r m := by
  have hreach_lift : ∀ (k : ℕ) (r₁ r₂ : RunId n t) (m₁ m₂ : ℕ),
      NReach (fipExchange n) P' k r₁ m₁ r₂ m₂ → NReach E P k r₁ m₁ r₂ m₂ := by
    intro k
    induction k with
    | zero =>
      intro r₁ r₂ m₁ m₂ hr
      cases hr
      exact .zero _ _
    | succ k ih =>
      intro r₁ r₂ m₁ m₂ hr
      cases hr with
      | succ hstep hrest =>
        obtain ⟨i, hi, hind⟩ := (nStep_iff (fipExchange n) P' _ _ _ _).mp hstep
        have hmEq := hind.time_eq hi
        subst hmEq
        have hindE : Indist E P i r₁ m₁ _ m₁ :=
          (indist_iff E P i _ _ _ _).mpr
            (fip_refines_any E P P' ((indist_iff (fipExchange n) P' i _ _ _ _).mp hind))
        exact .succ (NStep.mk i hi hindE) (ih _ _ _ _ hrest)
  rw [Formula.satisfies_commonKnowledge, commonKnowledge_iff] at hck ⊢
  intro k hk
  rw [iterEveryoneKnows_iff_nReach]
  intro r' m' hreach
  have hreachE := hreach_lift k r r' m m' hreach
  have hsat := (iterEveryoneKnows_iff_nReach E P k _ r m).mp (hck k hk) r' m' hreachE
  exact ((Formula.aboutEnvironment_iff n t φ).mp hEnv E P (fipExchange n) P' r' m').mp hsat

/-! ### Information-Exchange Comparison (`lem:reachable info` and `thm:less info no CK`) -/

/-- `E₁` **stores at least as much information as** `E₂` (`sec:optimality`, lines 711–721)
for action-independent exchanges `E₁, E₂` if `(r₁, m) ~_i (r₂, m)` in `I_{E₁}` implies
`(r₁, m) ~_i (r₂, m)` in `I_{E₂}` for all corresponding runs, times `m`, and agents `i`. -/
def StoresAtLeastAsMuch {n : ℕ} (t : ℕ) {State₁ Msg₁ State₂ Msg₂ : Fin n → Type*}
    (E₁ : Exchange n State₁ Msg₁) (E₂ : Exchange n State₂ Msg₂) : Prop :=
  ∀ (r₁ r₂ : RunId n t) (m : ℕ) (i : Fin n),
    exchangeState E₁ r₁ m i = exchangeState E₁ r₂ m i →
    exchangeState E₂ r₁ m i = exchangeState E₂ r₂ m i

/-- Characterization of `StoresAtLeastAsMuch`. -/
theorem storesAtLeastAsMuch_iff {n : ℕ} (t : ℕ) {State₁ Msg₁ State₂ Msg₂ : Fin n → Type*}
    (E₁ : Exchange n State₁ Msg₁) (E₂ : Exchange n State₂ Msg₂) :
    StoresAtLeastAsMuch t E₁ E₂ ↔
      ∀ (r₁ r₂ : RunId n t) (m : ℕ) (i : Fin n),
        exchangeState E₁ r₁ m i = exchangeState E₁ r₂ m i →
        exchangeState E₂ r₁ m i = exchangeState E₂ r₂ m i := Iff.rfl

/-- `StoresAtLeastAsMuch` is reflexive (`sec:optimality`, line 722). -/
theorem storesAtLeastAsMuch_refl {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) : StoresAtLeastAsMuch t E E :=
  fun _ _ _ _ h ↦ h

/-- `StoresAtLeastAsMuch` is transitive (`sec:optimality`, line 722). -/
theorem storesAtLeastAsMuch_trans {n : ℕ} (t : ℕ)
    {State₁ Msg₁ State₂ Msg₂ State₃ Msg₃ : Fin n → Type*}
    {E₁ : Exchange n State₁ Msg₁} {E₂ : Exchange n State₂ Msg₂} {E₃ : Exchange n State₃ Msg₃}
    (h₁₂ : StoresAtLeastAsMuch t E₁ E₂) (h₂₃ : StoresAtLeastAsMuch t E₂ E₃) :
    StoresAtLeastAsMuch t E₁ E₃ :=
  fun r₁ r₂ m i h ↦ h₂₃ r₁ r₂ m i (h₁₂ r₁ r₂ m i h)

/-- Lemma `lem:reachable info` (`sec:optimality`, lines 725–740): if `E₁` stores at least as much
information as `E₂` and `(r', m)` is `N`-reachable from `(r, m)` in `k` steps in `I_{E₁}`, then
`(r', m)` is `N`-reachable from `(r, m)` in `k` steps in `I_{E₂}`. -/
theorem reachable_info {n t : ℕ} {State₁ Msg₁ State₂ Msg₂ : Fin n → Type*}
    {E₁ : Exchange n State₁ Msg₁} {E₂ : Exchange n State₂ Msg₂}
    (hOrd : StoresAtLeastAsMuch t E₁ E₂)
    {k : ℕ} {r r' : RunId n t} {m : ℕ}
    (hreach : NReach E₁ DecisionProtocol.noop k r m r' m) :
    NReach E₂ DecisionProtocol.noop k r m r' m := by
  have hgen : ∀ (k : ℕ) (r₁ : RunId n t) (m₁ : ℕ) (r₂ : RunId n t) (m₂ : ℕ),
      NReach E₁ DecisionProtocol.noop k r₁ m₁ r₂ m₂ →
      NReach E₂ DecisionProtocol.noop k r₁ m₁ r₂ m₂ := by
    intro k
    induction k with
    | zero =>
      intro r₁ m₁ r₂ m₂ hr
      cases hr
      exact .zero _ _
    | succ k ih =>
      intro r₁ m₁ r₂ m₂ hr
      cases hr with
      | succ hstep hrest =>
        rename_i rMid _
        obtain ⟨i, hi, hind⟩ := (nStep_iff E₁ DecisionProtocol.noop _ _ _ _).mp hstep
        have hmEq := hind.time_eq hi
        subst hmEq
        have hind₁ : exchangeState E₁ r₁ m₁ i = exchangeState E₁ rMid m₁ i := by
          rw [exchangeState_eq_runState, exchangeState_eq_runState]
          exact (indist_iff E₁ DecisionProtocol.noop i _ _ _ _).mp hind
        have hind₂ : Indist E₂ DecisionProtocol.noop i r₁ m₁ rMid m₁ := by
          rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState]
          exact hOrd r₁ rMid m₁ i hind₁
        exact .succ (NStep.mk i hi hind₂) (ih _ _ _ _ hrest)
  exact hgen k r m r' m hreach

/-- Semantic form of Proposition `thm:less info no CK`: if `E₁` stores at least as much
information as `E₂`, then `¬ C_N φ` in `I_{E₁}` implies `¬ C_N φ` in `I_{E₂}` for any point
proposition `φ : RunId n t → ℕ → Prop`. -/
theorem less_info_no_ck_sem {n t : ℕ} {State₁ Msg₁ State₂ Msg₂ : Fin n → Type*}
    {E₁ : Exchange n State₁ Msg₁} {E₂ : Exchange n State₂ Msg₂}
    (hOrd : StoresAtLeastAsMuch t E₁ E₂)
    (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ)
    (hno : ¬ CommonKnowledge E₁ DecisionProtocol.noop φ r m) :
    ¬ CommonKnowledge E₂ DecisionProtocol.noop φ r m := by
  intro hck₂
  apply hno
  rw [commonKnowledge_iff] at hck₂ ⊢
  intro k hk
  rw [iterEveryoneKnows_iff_nReach]
  intro r' m' hreach
  have hmEq := hreach.time_eq
  subst hmEq
  have hreach₂ := reachable_info hOrd hreach
  exact (iterEveryoneKnows_iff_nReach E₂ DecisionProtocol.noop k φ r m).mp (hck₂ k hk) r' m hreach₂

/-- Proposition `thm:less info no CK` (`sec:optimality`, lines 745–755): if `φ` is about the
environment and `E₁` stores at least as much information as `E₂`, then
`(I_{E₁}, r, m) ⊨ ¬ C_N φ` implies `(I_{E₂}, r, m) ⊨ ¬ C_N φ`. -/
theorem less_info_no_ck {n t : ℕ} {State₁ Msg₁ State₂ Msg₂ : Fin n → Type}
    {E₁ : Exchange n State₁ Msg₁} {E₂ : Exchange n State₂ Msg₂}
    (hOrd : StoresAtLeastAsMuch t E₁ E₂)
    (φ : Formula n) (hEnv : φ.AboutEnvironment n t)
    (r : RunId n t) (m : ℕ)
    (hno : (Formula.not (Formula.commonKnowledge φ)).Satisfies E₁ DecisionProtocol.noop r m) :
    (Formula.not (Formula.commonKnowledge φ)).Satisfies E₂ DecisionProtocol.noop r m := by
  simp only [Formula.satisfies_not, Formula.satisfies_commonKnowledge] at hno ⊢
  intro hck₂
  apply hno
  rw [commonKnowledge_iff] at hck₂ ⊢
  intro k hk
  rw [iterEveryoneKnows_iff_nReach]
  intro r' m' hreach
  have hmEq := hreach.time_eq
  subst hmEq
  have hreach₂ := reachable_info hOrd hreach
  have hsat₂ := (iterEveryoneKnows_iff_nReach E₂ DecisionProtocol.noop k _ r m).mp
    (hck₂ k hk) r' m hreach₂
  exact ((Formula.aboutEnvironment_iff n t φ).mp hEnv
    E₁ DecisionProtocol.noop E₂ DecisionProtocol.noop r' m).mpr hsat₂

/-! ### Knowledge-Based Program `P^opt` and Optimality Theorems -/

/-- Action selected by Program 1 (`\kbp^\opt_i`, `sec:optimality`, lines 777–784) at point `(r, m)`
in `I_{P, E, Crash_t}`:
- if `K_i (C_N (∃ 0))` then `decide 0`
- else if `K_i (C_N (∃ 1))` then `decide 1`
- else `noop`. -/
noncomputable def kbpOptAction {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (r : RunId n t) (m : ℕ) : Action := by
  classical
  exact
    if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m then
      Action.decide 0
    else if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m then
      Action.decide 1
    else
      Action.noop

/-- `kbpOptAction` returns `decide 0` whenever `K_i (C_N (∃ 0))` holds. -/
theorem kbpOptAction_eq_decide_zero {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (r : RunId n t) (m : ℕ)
    (h0 : (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m) :
    kbpOptAction E P i r m = Action.decide 0 := by
  classical
  change (if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m
    then Action.decide 0
    else if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m
    then Action.decide 1 else Action.noop) = Action.decide 0
  simp [h0]

/-- `kbpOptAction` returns `decide 1` when `¬ K_i (C_N (∃ 0))` and `K_i (C_N (∃ 1))`. -/
theorem kbpOptAction_eq_decide_one {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (r : RunId n t) (m : ℕ)
    (h0 : ¬ (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m)
    (h1 : (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m) :
    kbpOptAction E P i r m = Action.decide 1 := by
  classical
  change (if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m
    then Action.decide 0
    else if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m
    then Action.decide 1 else Action.noop) = Action.decide 1
  simp [h0, h1]

/-- `kbpOptAction` returns `noop` when neither `K_i (C_N (∃ 0))` nor `K_i (C_N (∃ 1))` holds. -/
theorem kbpOptAction_eq_noop {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (r : RunId n t) (m : ℕ)
    (h0 : ¬ (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m)
    (h1 : ¬ (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m) :
    kbpOptAction E P i r m = Action.noop := by
  classical
  change (if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m
    then Action.decide 0
    else if (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m
    then Action.decide 1 else Action.noop) = Action.noop
  simp [h0, h1]

/-- The action selected by `kbpOptAction` depends only on agent `i`'s local state (`sec:optimality`,
lines 803–804). -/
theorem kbpOptAction_eq_of_indist {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    {i : Fin n} {r₁ r₂ : RunId n t} {m₁ m₂ : ℕ}
    (hind : Indist E P i r₁ m₁ r₂ m₂) :
    kbpOptAction E P i r₁ m₁ = kbpOptAction E P i r₂ m₂ := by
  have hk_iff : ∀ v : Fin 2,
      (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies E P r₁ m₁ ↔
      (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies E P r₂ m₂ := by
    intro v
    simp only [Formula.satisfies_knows, knows_iff]
    exact ⟨fun h r' m' h2 ↦ h r' m' (hind.trans h2),
           fun h r' m' h1 ↦ h r' m' (hind.symm.trans h1)⟩
  classical
  simp only [kbpOptAction, hk_iff 0, hk_iff 1]

/-- A decision protocol `P` **implements** Program 1 (`\kbp^\opt`) with respect to information
exchange `E` in `Crash_t` (`sec:optimality`, lines 805–807) if at every point `(r, m)` and every
nonfailed agent `i ∈ N(r, m)`, `P_i(r_i(m))` equals the action prescribed by `\kbp^\opt_i`. -/
def ImplementsKbpOpt {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  ∀ (r : RunId n t) (m : ℕ) (i : Fin n) (s : State i),
    runState E P r m i = some s → P i s = kbpOptAction E P i r m

/-- Characterization of `ImplementsKbpOpt`. -/
theorem implementsKbpOpt_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    ImplementsKbpOpt t E P ↔
      ∀ (r : RunId n t) (m : ℕ) (i : Fin n) (s : State i),
        runState E P r m i = some s → P i s = kbpOptAction E P i r m := by rfl

/-- Section 3 Theorem (`sec:optimality`, lines 819–824): if `P` implements `\kbp^\opt` with
respect to information exchange `E` in `Crash_t` and satisfies Self-Agreement, then `P` is an
SBA protocol. -/
theorem isSBA_of_implementsKbpOpt {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    (hImpl : ImplementsKbpOpt t E P) (hSelf : SelfAgreement t E P) :
    IsSBA t E P := by
  have hsame : ∀ (r : RunId n t) (m : ℕ) (i j : Fin n) (v : Fin 2),
      isDeciding E P i v r m → j ∈ r.adv.nonfailed m → isDeciding E P j v r m := by
    intro r m i j v hdec hj
    obtain ⟨si, hsi, hPi⟩ := (isDeciding_iff E P i v r m).mp hdec
    have hi : i ∈ r.adv.nonfailed m :=
      (runState_ne_none_iff_mem_nonfailed E P r m i).mp (by simp [hsi])
    have hjne : runState E P r m j ≠ none :=
      (runState_ne_none_iff_mem_nonfailed E P r m j).mpr hj
    obtain ⟨sj, hsj⟩ := Option.ne_none_iff_exists'.mp hjne
    have hact_i : Action.decide v = kbpOptAction E P i r m := hPi.symm.trans (hImpl r m i si hsi)
    have hact_j : P j sj = kbpOptAction E P j r m := hImpl r m j sj hsj
    rw [isDeciding_iff]
    refine ⟨sj, hsj, ?_⟩
    rw [hact_j]
    classical
    simp only [kbpOptAction] at hact_i ⊢
    have h0_iff :
        (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m ↔
        (Formula.knows j (Formula.commonKnowledge (Formula.existsVal 0))).Satisfies E P r m := by
      rw [Formula.satisfies_knows_commonKnowledge_existsVal E P 0 hi,
          Formula.satisfies_knows_commonKnowledge_existsVal E P 0 hj]
    have h1_iff :
        (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m ↔
        (Formula.knows j (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies E P r m := by
      rw [Formula.satisfies_knows_commonKnowledge_existsVal E P 1 hi,
          Formula.satisfies_knows_commonKnowledge_existsVal E P 1 hj]
    rw [← h0_iff, ← h1_iff]
    exact hact_i.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [agreement_iff]
    intro r m₁ m₂ i j v v' hdec₁ hdec₂
    rcases le_total m₁ m₂ with hle | hle
    · obtain ⟨sj, hsj, _⟩ := (isDeciding_iff E P j v' r m₂).mp hdec₂
      have hj₂ : j ∈ r.adv.nonfailed m₂ :=
        (runState_ne_none_iff_mem_nonfailed E P r m₂ j).mp (by simp [hsj])
      have hj₁ : j ∈ r.adv.nonfailed m₁ := r.adv.nonfailed_anti hle hj₂
      have hdec_j₁ : isDeciding E P j v r m₁ := hsame r m₁ i j v hdec₁ hj₁
      exact (selfAgreement_iff t E P).mp hSelf r m₁ m₂ j v v' hle hdec_j₁ hdec₂
    · obtain ⟨si, hsi, _⟩ := (isDeciding_iff E P i v r m₁).mp hdec₁
      have hi₁ : i ∈ r.adv.nonfailed m₁ :=
        (runState_ne_none_iff_mem_nonfailed E P r m₁ i).mp (by simp [hsi])
      have hi₂ : i ∈ r.adv.nonfailed m₂ := r.adv.nonfailed_anti hle hi₁
      have hdec_i₂ : isDeciding E P i v' r m₂ := hsame r m₂ j i v' hdec₂ hi₂
      exact ((selfAgreement_iff t E P).mp hSelf r m₂ m₁ i v' v hle hdec_i₂ hdec₁).symm
  · rw [validity_iff]
    intro r m i v hdec
    obtain ⟨si, hsi, hPi⟩ := (isDeciding_iff E P i v r m).mp hdec
    have hi : i ∈ r.adv.nonfailed m :=
      (runState_ne_none_iff_mem_nonfailed E P r m i).mp (by simp [hsi])
    have hact : Action.decide v = kbpOptAction E P i r m := hPi.symm.trans (hImpl r m i si hsi)
    classical
    simp only [kbpOptAction] at hact
    split_ifs at hact with h0 h1
    · have hv : v = 0 := Action.decide.inj hact
      subst hv
      rw [Formula.satisfies_knows_commonKnowledge_existsVal E P 0 hi] at h0
      exact eval_of_commonKnowledge hi h0
    · have hv : v = 1 := Action.decide.inj hact
      subst hv
      rw [Formula.satisfies_knows_commonKnowledge_existsVal E P 1 hi] at h1
      exact eval_of_commonKnowledge hi h1
  · rw [simultaneity_iff]
    intro r m i j v hdec hj
    exact ⟨v, hsame r m i j v hdec hj⟩

/-- Theorem `thm:optimal-sba` (`sec:optimality`, lines 839–845): if an SBA protocol `P` implements
`\kbp^\opt` with respect to an action-independent information exchange `E` in `Crash_t`, then `P`
is an optimum SBA protocol with respect to `E` in `Crash_t`. -/
theorem isOptimumSBA_of_implementsKbpOpt {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    (hSBA : IsSBA t E P) (hImpl : ImplementsKbpOpt t E P) (hInd : E.ActionIndependent) :
    IsOptimumSBA t E P := by
  rw [isOptimumSBA_iff]
  refine ⟨hSBA, fun P' hSBA' ↦ ?_⟩
  rw [protLe_iff]
  intro r m i v hdec'
  obtain ⟨s, hs', _⟩ := (isDeciding_iff E P' i v r m).mp hdec'
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed E P' r m i).mp (by simp [hs'])
  have hs : runState E P r m i = some s := by
    rwa [runState_eq_of_actionIndependent E hInd P P' r m i]
  have hck' : CommonKnowledge E P' (existsInitVal v) r m :=
    commonKnowledge_existsInitVal_of_isDeciding hSBA' hdec'
  have hck : CommonKnowledge E P (existsInitVal v) r m :=
    (commonKnowledge_eq_of_actionIndependent E hInd P P' (existsInitVal v) r m).mpr hck'
  have hckF : (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies E P r m :=
    (Formula.satisfies_knows_commonKnowledge_existsVal E P v hi).mpr hck
  have hPi : P i s = kbpOptAction E P i r m := hImpl r m i s hs
  classical
  simp only [kbpOptAction] at hPi
  split_ifs at hPi with h0 h1
  · exact ⟨0, (isDeciding_iff E P i 0 r m).mpr ⟨s, hs, hPi⟩⟩
  · exact ⟨1, (isDeciding_iff E P i 1 r m).mpr ⟨s, hs, hPi⟩⟩
  · match v with
    | ⟨0, _⟩ => exact absurd hckF h0
    | ⟨1, _⟩ => exact absurd hckF h1

end

end Papers.arxiv_2511_22380
