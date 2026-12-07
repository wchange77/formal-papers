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

public import Mathlib.Data.Finset.Union
public import Papers.arxiv_2511_22380.Framework
public import Papers.arxiv_2511_22380.Optimality
public import Papers.arxiv_2511_22380.FloodSet
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Counting FloodSet Extensions and Optimality

This module formalizes Section 5 (`sec:counting`) of Alpturer, van der Meyden, Ruj, and Wong,
*Optimality of Simultaneous Consensus with Limited Information Exchange (Extended Abstract)*
(`arXiv:2511.22380`), proved unconditionally under standard Lean axioms.

## Main definitions

- `missingCount` and `missingHistory`: per-round and historical missing-message counts.
- `CountState`, `countExchange` (`\exchange^{\counting}`), and `countDecision` (Program 4).
- `CountPRState`, `countPRExchange` (`\exchange^{\counting(pr)}`), and `countPRDecision`
  (Program 5).

## Main results

- `floodset_info_order`: Lemma `lem:floodset info order` (L1052–1060),
  `\exchange^{\counting(pr)} ≥ \exchange^{\counting} ≥ \exchange^\flood`.
- `count_ck_iff`: Section 5 Theorem 1 (L1064–1074), characterizing common knowledge in Counting
  FloodSet by `m ≥ min (t + 1) (n - 1) ∨ h ≥ n - 1`.
- `countPR_ck_iff`: Section 5 Theorem 2 (L1075–1085), characterizing common knowledge in Counting
  FloodSet with perfect recall by `m ≥ min (t + 1) (n - 1) ∨ ∃ k ∈ [1, m], h[k] ≥ n - 1`.
- `count_isOptimumSBA` and `countPR_isOptimumSBA`: optimality of both counting protocols with
  respect to their information exchanges (L1088–1092).
-/

namespace Papers.arxiv_2511_22380

public section

/-! ### Missing-Message Counts and Histories -/

/-- Number of missing messages observed by agent `i` in round `m` under adversary `F`
(`0` at time `0`, and `#{j | F.deliver (m - 1) j i = false}` at time `m ≥ 1`). -/
def missingCount {n t : ℕ} (F : Adversary n t) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | m + 1, i => (Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = false).card

/-- At time `0`, `missingCount` is `0`. -/
@[simp]
theorem missingCount_zero {n t : ℕ} (F : Adversary n t) (i : Fin n) :
    missingCount F 0 i = 0 := by rfl

/-- At round `m + 1`, `missingCount` equals the number of senders `j` with
`F.deliver m j i = false`. -/
theorem missingCount_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    missingCount F (m + 1) i =
      (Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = false).card := by rfl

/-- Every agent missed by `i` at time `m` belongs to `F.crashedBy m`. -/
theorem missingCount_le_card_crashedBy {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    missingCount F m i ≤ (F.crashedBy m).card := by
  cases m with
  | zero => simp
  | succ m =>
    rw [missingCount_succ]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [F.mem_crashedBy, F.isAlive_succ]
    exact F.crash_of_drop m j i hj

/-- Every agent crashed by time `m` is missed by every agent in round `m + 1`. -/
theorem card_crashedBy_le_missingCount_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    (F.crashedBy m).card ≤ missingCount F (m + 1) i := by
  rw [missingCount_succ]
  apply Finset.card_le_card
  intro j hj
  rw [F.mem_crashedBy] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact F.deliver_eq_false_of_isAlive_false hj

/-- `missingCount F m i ≤ t` always holds under `Crash_t`. -/
theorem missingCount_le_t {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    missingCount F m i ≤ t :=
  le_trans (missingCount_le_card_crashedBy F m i) (F.card_crashedBy_le m)

/-- `missingCount F m i` is monotonically non-decreasing in `m`. -/
theorem missingCount_mono {n t : ℕ} (F : Adversary n t) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : Fin n) :
    missingCount F m₁ i ≤ missingCount F m₂ i := by
  cases m₁ with
  | zero => simp
  | succ k₁ =>
    cases m₂ with
    | zero => omega
    | succ k₂ =>
      by_cases heq : k₁ = k₂
      · subst heq; exact le_refl _
      · have hlt : k₁ < k₂ := by omega
        rw [missingCount_succ, missingCount_succ]
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact F.stay_crashed k₁ k₂ j i hlt (F.crash_of_drop k₁ j i hj)

/-- If a nonfailed agent `i ∈ N(F, m)` observes at least `n - 1` missing messages at time `m`,
then `i` is the unique nonfailed agent at time `m` (`N(F, m) = {i}`). -/
theorem nonfailed_eq_singleton_of_missingCount_ge {n t : ℕ} (F : Adversary n t) {m : ℕ} {i : Fin n}
    (hi : i ∈ F.nonfailed m) (hge : n - 1 ≤ missingCount F m i) :
    F.nonfailed m = {i} := by
  have hcr : n - 1 ≤ (F.crashedBy m).card := le_trans hge (missingCount_le_card_crashedBy F m i)
  have hsum := F.card_nonfailed_add_card_crashedBy m
  have hle1 : (F.nonfailed m).card ≤ 1 := by omega
  ext j
  simp only [Finset.mem_singleton]
  exact ⟨fun hj ↦ Finset.card_le_one.mp hle1 j hj i hi, fun hj ↦ hj ▸ hi⟩

/-- In a failure-free run, `missingCount` is always `0`. -/
@[simp]
theorem missingCount_failureFree (n t m : ℕ) (i : Fin n) :
    missingCount (Adversary.failureFree n t) m i = 0 := by
  cases m with
  | zero => rfl
  | succ m => simp [missingCount_succ]

/-- The history list `[missingCount F 0 i, ..., missingCount F m i]` of length `m + 1`. -/
def missingHistory {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) : List ℕ :=
  (List.range (m + 1)).map fun k ↦ missingCount F k i

/-- At time `0`, `missingHistory F 0 i = [0]`. -/
@[simp]
theorem missingHistory_zero {n t : ℕ} (F : Adversary n t) (i : Fin n) :
    missingHistory F 0 i = [0] := by
  simp [missingHistory, missingCount_zero F]

/-- At time `m + 1`, `missingHistory` appends `missingCount F (m + 1) i`. -/
theorem missingHistory_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    missingHistory F (m + 1) i = missingHistory F m i ++ [missingCount F (m + 1) i] := by
  change (List.range (m + 1 + 1)).map (fun k ↦ missingCount F k i) =
    missingHistory F m i ++ [missingCount F (m + 1) i]
  simp [missingHistory, List.range_succ]

/-- Length of `missingHistory F m i` is `m + 1`. -/
@[simp]
theorem missingHistory_length {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    (missingHistory F m i).length = m + 1 := by
  change ((List.range (m + 1)).map fun k ↦ missingCount F k i).length = m + 1
  simp

/-- Direct element lookup (`k < (missingHistory F m i).length`) in `missingHistory F m i`. -/
theorem missingHistory_getElem {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) {k : ℕ}
    (hk : k < (missingHistory F m i).length) :
    (missingHistory F m i)[k]'hk = missingCount F k i := by
  have hlt : k < (List.range (m + 1)).length := by
    simpa [missingHistory_length F m i] using hk
  simp only [missingHistory, List.getElem_map]
  exact congrArg (fun j ↦ missingCount F j i) (List.getElem_range hlt)

/-- Lookup `k`-th entry (`k ≤ m`) in `missingHistory F m i`. -/
theorem missingHistory_getD {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) {k : ℕ}
    (hk : k ≤ m) :
    (missingHistory F m i).getD k 0 = missingCount F k i := by
  have hlt : k < (missingHistory F m i).length := by simp; omega
  rw [List.getD, List.getElem?_eq_getElem hlt]
  simp [missingHistory]

/-- Last entry of `missingHistory F m i` is `missingCount F m i`. -/
theorem missingHistory_getLast {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    (missingHistory F m i).getD m 0 = missingCount F m i :=
  missingHistory_getD F m i (le_refl m)

/-! ### Counting FloodSet (`\exchange^{\counting}`) -/

/-- Nonfailed local state `⟨W_i, h_i, m, v_i⟩` in Counting FloodSet (`sec:counting`, L1000–1006). -/
@[ext]
structure CountState : Type where
  /-- Set `W_i` of distinct initial values seen so far. -/
  vals : Finset (Fin 2)
  /-- Number `h_i` of missing messages during the last round (`0` initially). -/
  missing : ℕ
  /-- Current round number `m`. -/
  time : ℕ
  /-- Initial value `v_i` of the owning agent. -/
  initVal : Fin 2
  deriving DecidableEq

/-- The Counting FloodSet information-exchange protocol `\exchange^{\counting}`
(`sec:counting`, L1000–1014). -/
def countExchange (n : ℕ) : Exchange n (fun _ ↦ CountState) (fun _ ↦ Finset (Fin 2)) :=
  fun _ ↦
    { init := fun v ↦ ⟨{v}, 0, 0, v⟩
      init_injective := fun _ _ h ↦ by injection h
      time := CountState.time
      time_init := fun _ ↦ rfl
      send := fun s _ _ ↦ some s.vals
      update := fun s _ recv ↦
        ⟨s.vals ∪ Finset.univ.biUnion fun j ↦ (recv j).getD ∅,
         (Finset.univ.filter fun j : Fin n ↦ (recv j).isNone).card,
         s.time + 1, s.initVal⟩
      time_update := fun _ _ _ ↦ rfl }

/-- Initial state in `countExchange`. -/
@[simp]
theorem countExchange_init (n : ℕ) (i : Fin n) (v : Fin 2) :
    (countExchange n i).init v = ⟨{v}, 0, 0, v⟩ := by rfl

/-- Sent message in `countExchange`. -/
@[simp]
theorem countExchange_send (n : ℕ) (i : Fin n) (s : CountState) (a : Action) (j : Fin n) :
    (countExchange n i).send s a j = some s.vals := by rfl

/-- State update in `countExchange`. -/
@[simp]
theorem countExchange_update (n : ℕ) (i : Fin n) (s : CountState) (a : Action)
    (recv : Fin n → Option (Finset (Fin 2))) :
    (countExchange n i).update s a recv =
      ⟨s.vals ∪ Finset.univ.biUnion fun j ↦ (recv j).getD ∅,
       (Finset.univ.filter fun j : Fin n ↦ (recv j).isNone).card,
       s.time + 1, s.initVal⟩ := by rfl

/-- `countExchange` does not transmit information about actions. -/
theorem countExchange_actionIndependent (n : ℕ) : (countExchange n).ActionIndependent := by
  rw [Exchange.actionIndependent_iff]
  intro _ _ _ _
  exact ⟨rfl, fun _ ↦ rfl⟩

private theorem mem_nonfailed_of_deliver_true {n t : ℕ} {F : Adversary n t} {m : ℕ} {k i : Fin n}
    (hki : F.deliver m k i = true) : k ∈ F.nonfailed m := by
  rw [F.mem_nonfailed]
  by_contra hne
  have hdrop := F.deliver_eq_false_of_isAlive_false (j := i) (Bool.eq_false_iff.mpr hne)
  simp [hdrop] at hki

/-- Exact state characterization of `countExchange` at every nonfailed point `(r, m)`:
`r_i(m) = ⟨W_i(r, m), missingCount r.adv m i, m, r.initVal i⟩`. -/
theorem countExchange_state_eq {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed m) :
    exchangeState (countExchange n) r m i =
      some ⟨floodVals r m i, missingCount r.adv m i, m, r.initVal i⟩ := by
  induction m generalizing i with
  | zero =>
    simp [exchangeState_eq_runState, runState_zero]
  | succ m ih =>
    have hi_m : i ∈ r.adv.nonfailed m := r.adv.nonfailed_anti (Nat.le_succ m) hi
    have hdel_ii : r.adv.deliver m i i = true := by
      have := (r.adv.mem_nonfailed (m + 1) i).mp hi
      rwa [r.adv.isAlive_succ] at this
    have hprev := ih i hi_m
    rw [exchangeState_eq_runState] at hprev ⊢
    rw [runState_succ, hprev]
    simp only [hdel_ii, Bool.true_eq_false, ↓reduceIte, countExchange_send, countExchange_update]
    congr 1; congr 1
    · rw [floodVals_succ r m i hi]
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro (hv | ⟨k, hk⟩)
        · exact ⟨i, hdel_ii, hv⟩
        · by_cases hki : r.adv.deliver m k i = true
          · simp only [hki, ↓reduceIte] at hk
            have hst_k := ih k (mem_nonfailed_of_deliver_true hki)
            rw [exchangeState_eq_runState] at hst_k
            simp only [hst_k, Option.getD_some] at hk
            exact ⟨k, hki, hk⟩
          · simp [hki] at hk
      · rintro ⟨k, hki, hvk⟩
        right; refine ⟨k, ?_⟩
        simp only [hki, ↓reduceIte]
        have hst_k := ih k (mem_nonfailed_of_deliver_true hki)
        rw [exchangeState_eq_runState] at hst_k
        simpa [hst_k] using hvk
    · rw [missingCount_succ]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hki : r.adv.deliver m k i = true
      · have hst_k := ih k (mem_nonfailed_of_deliver_true hki)
        rw [exchangeState_eq_runState] at hst_k
        simp [hki, hst_k]
      · have hkf : r.adv.deliver m k i = false := Bool.eq_false_iff.mpr hki
        simp [hkf]

/-- Counting FloodSet decision protocol (Program 4, `alg:count`, L1034–1041). -/
def countDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ CountState) :=
  fun _ s ↦
    if min (t + 1) (n - 1) ≤ s.time then Action.decide (minVal s.vals)
    else if n - 1 ≤ s.missing then Action.decide (minVal s.vals)
    else Action.noop

/-! ### Counting FloodSet with Perfect Recall (`\exchange^{\counting(pr)}`) -/

/-- Nonfailed local state `⟨W_i, h_i, m, v_i⟩` in Counting FloodSet with perfect recall
(`sec:counting`, L1016–1028), where `history` stores `[h_i[0], h_i[1], ..., h_i[m]]`. -/
@[ext]
structure CountPRState : Type where
  /-- Set `W_i` of distinct initial values seen so far. -/
  vals : Finset (Fin 2)
  /-- Full history vector `h_i` of missing-message counts in rounds `0, 1, ..., m`. -/
  history : List ℕ
  /-- Current round number `m`. -/
  time : ℕ
  /-- Initial value `v_i` of the owning agent. -/
  initVal : Fin 2
  deriving DecidableEq

/-- The Counting FloodSet with perfect recall information-exchange protocol
`\exchange^{\counting(pr)}` (`sec:counting`, L1016–1030). -/
def countPRExchange (n : ℕ) : Exchange n (fun _ ↦ CountPRState) (fun _ ↦ Finset (Fin 2)) :=
  fun _ ↦
    { init := fun v ↦ ⟨{v}, [0], 0, v⟩
      init_injective := fun _ _ h ↦ by injection h
      time := CountPRState.time
      time_init := fun _ ↦ rfl
      send := fun s _ _ ↦ some s.vals
      update := fun s _ recv ↦
        ⟨s.vals ∪ Finset.univ.biUnion fun j ↦ (recv j).getD ∅,
         s.history ++ [(Finset.univ.filter fun j : Fin n ↦ (recv j).isNone).card],
         s.time + 1, s.initVal⟩
      time_update := fun _ _ _ ↦ rfl }

/-- Initial state in `countPRExchange`. -/
@[simp]
theorem countPRExchange_init (n : ℕ) (i : Fin n) (v : Fin 2) :
    (countPRExchange n i).init v = ⟨{v}, [0], 0, v⟩ := by rfl

/-- Sent message in `countPRExchange`. -/
@[simp]
theorem countPRExchange_send (n : ℕ) (i : Fin n) (s : CountPRState) (a : Action) (j : Fin n) :
    (countPRExchange n i).send s a j = some s.vals := by rfl

/-- State update in `countPRExchange`. -/
@[simp]
theorem countPRExchange_update (n : ℕ) (i : Fin n) (s : CountPRState) (a : Action)
    (recv : Fin n → Option (Finset (Fin 2))) :
    (countPRExchange n i).update s a recv =
      ⟨s.vals ∪ Finset.univ.biUnion fun j ↦ (recv j).getD ∅,
       s.history ++ [(Finset.univ.filter fun j : Fin n ↦ (recv j).isNone).card],
       s.time + 1, s.initVal⟩ := by rfl

/-- `countPRExchange` does not transmit information about actions. -/
theorem countPRExchange_actionIndependent (n : ℕ) : (countPRExchange n).ActionIndependent := by
  rw [Exchange.actionIndependent_iff]
  intro _ _ _ _
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- Exact state characterization of `countPRExchange` at every nonfailed point `(r, m)`:
`r_i(m) = ⟨W_i(r, m), missingHistory r.adv m i, m, r.initVal i⟩`. -/
theorem countPRExchange_state_eq {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed m) :
    exchangeState (countPRExchange n) r m i =
      some ⟨floodVals r m i, missingHistory r.adv m i, m, r.initVal i⟩ := by
  induction m generalizing i with
  | zero =>
    simp [exchangeState_eq_runState, runState_zero]
  | succ m ih =>
    have hi_m : i ∈ r.adv.nonfailed m := r.adv.nonfailed_anti (Nat.le_succ m) hi
    have hdel_ii : r.adv.deliver m i i = true := by
      have := (r.adv.mem_nonfailed (m + 1) i).mp hi
      rwa [r.adv.isAlive_succ] at this
    have hprev := ih i hi_m
    rw [exchangeState_eq_runState] at hprev ⊢
    rw [runState_succ, hprev]
    simp only [hdel_ii, Bool.true_eq_false, ↓reduceIte, countPRExchange_send,
      countPRExchange_update]
    congr 1; congr 1
    · rw [floodVals_succ r m i hi]
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro (hv | ⟨k, hk⟩)
        · exact ⟨i, hdel_ii, hv⟩
        · by_cases hki : r.adv.deliver m k i = true
          · simp only [hki, ↓reduceIte] at hk
            have hst_k := ih k (mem_nonfailed_of_deliver_true hki)
            rw [exchangeState_eq_runState] at hst_k
            simp only [hst_k, Option.getD_some] at hk
            exact ⟨k, hki, hk⟩
          · simp [hki] at hk
      · rintro ⟨k, hki, hvk⟩
        right; refine ⟨k, ?_⟩
        simp only [hki, ↓reduceIte]
        have hst_k := ih k (mem_nonfailed_of_deliver_true hki)
        rw [exchangeState_eq_runState] at hst_k
        simpa [hst_k] using hvk
    · rw [missingHistory_succ, missingCount_succ]
      congr 1; congr 1; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hki : r.adv.deliver m k i = true
      · have hst_k := ih k (mem_nonfailed_of_deliver_true hki)
        rw [exchangeState_eq_runState] at hst_k
        simp [hki, hst_k]
      · have hkf : r.adv.deliver m k i = false := Bool.eq_false_iff.mpr hki
        simp [hkf]

/-- Counting FloodSet (perfect recall) decision protocol (Program 5, `alg:perfect`, L1043–1050). -/
def countPRDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ CountPRState) :=
  fun _ s ↦
    if min (t + 1) (n - 1) ≤ s.time then Action.decide (minVal s.vals)
    else if ∃ k : Fin (s.time + 1), n - 1 ≤ s.history.getD k.val 0 then
      Action.decide (minVal s.vals)
    else Action.noop

/-! ### Lemma `lem:floodset info order` -/

/-- Part 1 of Lemma `lem:floodset info order`: `\exchange^{\counting(pr)}` stores at least as
much information as `\exchange^{\counting}`. -/
theorem countPR_storesAtLeastAsMuch_count (n t : ℕ) :
    StoresAtLeastAsMuch t (countPRExchange n) (countExchange n) := by
  rw [storesAtLeastAsMuch_iff]
  intro r₁ r₂ m i h
  by_cases hi₁ : i ∈ r₁.adv.nonfailed m
  · have hne₂ : exchangeState (countPRExchange n) r₂ m i ≠ none := by
      rw [← h, exchangeState_eq_runState]
      exact (runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mpr hi₁
    have hi₂ : i ∈ r₂.adv.nonfailed m :=
      (runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp (by rwa [← exchangeState_eq_runState])
    rw [countPRExchange_state_eq r₁ m i hi₁, countPRExchange_state_eq r₂ m i hi₂,
        Option.some.injEq] at h
    have hW : floodVals r₁ m i = floodVals r₂ m i := congrArg CountPRState.vals h
    have hH : missingHistory r₁.adv m i = missingHistory r₂.adv m i :=
      congrArg CountPRState.history h
    have hV : r₁.initVal i = r₂.initVal i := congrArg CountPRState.initVal h
    have hM : missingCount r₁.adv m i = missingCount r₂.adv m i := by
      rw [← missingHistory_getLast r₁.adv m i, ← missingHistory_getLast r₂.adv m i, hH]
    rw [countExchange_state_eq r₁ m i hi₁, countExchange_state_eq r₂ m i hi₂, hW, hM, hV]
  · have hnone₁ : exchangeState (countPRExchange n) r₁ m i = none := by
      rw [exchangeState_eq_runState]
      by_contra hne
      exact hi₁ ((runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp hne)
    have hnone₂ : exchangeState (countPRExchange n) r₂ m i = none := h.symm.trans hnone₁
    have hi₂ : i ∉ r₂.adv.nonfailed m := fun hi₂ ↦ by
      have hne := (runState_ne_none_iff_mem_nonfailed (countPRExchange n)
        DecisionProtocol.noop r₂ m i).mpr hi₂
      rw [← exchangeState_eq_runState] at hne
      exact hne hnone₂
    have hc₁ : exchangeState (countExchange n) r₁ m i = none := by
      rw [exchangeState_eq_runState]
      by_contra hne
      exact hi₁ ((runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp hne)
    have hc₂ : exchangeState (countExchange n) r₂ m i = none := by
      rw [exchangeState_eq_runState]
      by_contra hne
      exact hi₂ ((runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp hne)
    rw [hc₁, hc₂]

/-- Part 2 of Lemma `lem:floodset info order`: `\exchange^{\counting}` stores at least as much
information as `\exchange^\flood`. -/
theorem count_storesAtLeastAsMuch_flood (n t : ℕ) :
    StoresAtLeastAsMuch t (countExchange n) (floodExchange n) := by
  rw [storesAtLeastAsMuch_iff]
  intro r₁ r₂ m i h
  by_cases hi₁ : i ∈ r₁.adv.nonfailed m
  · have hne₂ : exchangeState (countExchange n) r₂ m i ≠ none := by
      rw [← h, exchangeState_eq_runState]
      exact (runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mpr hi₁
    have hi₂ : i ∈ r₂.adv.nonfailed m :=
      (runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp (by rwa [← exchangeState_eq_runState])
    rw [countExchange_state_eq r₁ m i hi₁, countExchange_state_eq r₂ m i hi₂,
        Option.some.injEq] at h
    have hW : floodVals r₁ m i = floodVals r₂ m i := congrArg CountState.vals h
    have hV : r₁.initVal i = r₂.initVal i := congrArg CountState.initVal h
    rw [floodExchange_state_eq r₁ m i hi₁, floodExchange_state_eq r₂ m i hi₂, hW, hV]
  · have hnone₁ : exchangeState (countExchange n) r₁ m i = none := by
      rw [exchangeState_eq_runState]
      by_contra hne
      exact hi₁ ((runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp hne)
    have hnone₂ : exchangeState (countExchange n) r₂ m i = none := h.symm.trans hnone₁
    have hi₂ : i ∉ r₂.adv.nonfailed m := fun hi₂ ↦ by
      have hne := (runState_ne_none_iff_mem_nonfailed (countExchange n)
        DecisionProtocol.noop r₂ m i).mpr hi₂
      rw [← exchangeState_eq_runState] at hne
      exact hne hnone₂
    have hf₁ : exchangeState (floodExchange n) r₁ m i = none := by
      rw [exchangeState_eq_runState]
      by_contra hne
      exact hi₁ ((runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp hne)
    have hf₂ : exchangeState (floodExchange n) r₂ m i = none := by
      rw [exchangeState_eq_runState]
      by_contra hne
      exact hi₂ ((runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp hne)
    rw [hf₁, hf₂]

/-- Lemma `lem:floodset info order` (`sec:counting`, lines 1052–1060):
`\exchange^{\counting(pr)}` stores at least as much information as `\exchange^{\counting}`,
which in turn stores at least as much information as `\exchange^\flood`. -/
theorem floodset_info_order (n t : ℕ) :
    StoresAtLeastAsMuch t (countPRExchange n) (countExchange n) ∧
    StoresAtLeastAsMuch t (countExchange n) (floodExchange n) :=
  ⟨countPR_storesAtLeastAsMuch_count n t, count_storesAtLeastAsMuch_flood n t⟩

/-! ### Right-Shift Construction for Counting FloodSet with Perfect Recall -/

/-- Auxiliary card identity: in a nodup list `L`, the number of elements `a ∈ L` with
`L.idxOf a < c` equals `c` whenever `c ≤ L.length`. -/
private theorem card_filter_idxOf_lt {α : Type*} [Fintype α] [DecidableEq α]
    (L : List α) (hnd : L.Nodup) {c : ℕ} (hc : c ≤ L.length) :
    (Finset.univ.filter fun a : α ↦ a ∈ L ∧ L.idxOf a < c).card = c := by
  have hset : (Finset.univ.filter fun a : α ↦ a ∈ L ∧ L.idxOf a < c) = (L.take c).toFinset := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨haL, hlt⟩
      have hidx : L[L.idxOf a]'(List.idxOf_lt_length_of_mem haL) = a :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem haL)
      rw [← hidx]
      have hlt' : L.idxOf a < (L.take c).length := by simp [List.length_take]; omega
      have hget : (L.take c)[L.idxOf a]'hlt' = L[L.idxOf a]'(List.idxOf_lt_length_of_mem haL) :=
        List.getElem_take
      rw [← hget]
      exact List.getElem_mem hlt'
    · intro ha
      have haL : a ∈ L := List.mem_of_mem_take ha
      refine ⟨haL, ?_⟩
      obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
      have hkL : k < L.length := by
        have := List.length_take (l := L) (i := c)
        omega
      have hkc : k < c := by
        have := List.length_take (l := L) (i := c)
        omega
      have hgetL : L[k]'hkL = a := by
        rw [← hka]
        exact List.getElem_take.symm
      have hidxk : L.idxOf a = k := by
        rw [← hgetL]
        exact List.Nodup.idxOf_getElem hnd k hkL
      omega
  rw [hset, List.toFinset_card_of_nodup (hnd.take), List.length_take, Nat.min_eq_left hc]

/-- Given a non-decreasing count profile `g : ℕ → ℕ` with `g 0 = 0` and `∀ k, g k ≤ min t (n - 2)`,
and distinct agents `i ≠ j`, construct an adversary `shiftAdv` in `Crash_t` under which:
- neither `i` nor `j` ever crashes,
- in every round `k + 1`, `i` misses exactly `g (k + 1)` messages,
- in every round `k + 1`, `j` misses exactly `g k` messages (right-shifted by one round!). -/
private noncomputable def shiftAdv {n t : ℕ} (i j : Fin n) (hij : i ≠ j)
    (g : ℕ → ℕ) (_hg0 : g 0 = 0) (hgmono : ∀ k₁ k₂, k₁ ≤ k₂ → g k₁ ≤ g k₂)
    (hgt : ∀ k, g k ≤ t) (hgn : ∀ k, g k ≤ n - 2) : Adversary n t := by
  let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
  let L : List (Fin n) := rest.toList
  have hnd : L.Nodup := Finset.nodup_toList rest
  have hlen : L.length = n - 2 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (by simp [hij.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  exact
    { deliver := fun k a b ↦
        if a ∈ L ∧ L.idxOf a < g k then false
        else if a ∈ L ∧ L.idxOf a < g (k + 1) then decide (b ≠ i ∧ b ≠ a)
        else true
      crash_of_drop := fun k a b h ↦ by
        by_cases h1 : a ∈ L ∧ L.idxOf a < g k
        · simp [h1]
        · by_cases h2 : a ∈ L ∧ L.idxOf a < g (k + 1)
          · simp [h2]
          · simp [h1, h2] at h
      stay_crashed := fun k k' a b hlt h ↦ by
        have hstep : g (k + 1) ≤ g k' := hgmono (k + 1) k' (by omega)
        have hkk1 : g k ≤ g (k + 1) := hgmono k (k + 1) (Nat.le_succ k)
        have hk' : a ∈ L ∧ L.idxOf a < g k' := by
          by_cases h1 : a ∈ L ∧ L.idxOf a < g k
          · exact ⟨h1.1, lt_of_lt_of_le (lt_of_lt_of_le h1.2 hkk1) hstep⟩
          · by_cases h2 : a ∈ L ∧ L.idxOf a < g (k + 1)
            · exact ⟨h2.1, lt_of_lt_of_le h2.2 hstep⟩
            · simp [h1, h2] at h
        simp [hk']
      card_faulty_le := fun S hS ↦ by
        classical
        let wit : Fin n → ℕ := fun a ↦
          if h : ∃ k, (if a ∈ L ∧ L.idxOf a < g k then false
              else if a ∈ L ∧ L.idxOf a < g (k + 1) then decide (a ≠ i ∧ a ≠ a)
              else true) = false then Classical.choose h else 0
        let K : ℕ := S.sup wit + 1
        have hsub : S ⊆ Finset.univ.filter fun a : Fin n ↦ a ∈ L ∧ L.idxOf a < g K := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hex : ∃ k, (if a ∈ L ∧ L.idxOf a < g k then false
              else if a ∈ L ∧ L.idxOf a < g (k + 1) then decide (a ≠ i ∧ a ≠ a)
              else true) = false := hS a ha
          have hwk := Classical.choose_spec hex
          have hleK : Classical.choose hex + 1 ≤ K := by
            have hle : wit a ≤ S.sup wit := Finset.le_sup ha
            have hdef : wit a = Classical.choose hex := by simp only [wit, hex, ↓reduceDIte]
            omega
          have hgK : g (Classical.choose hex + 1) ≤ g K := hgmono _ _ hleK
          by_cases h1 : a ∈ L ∧ L.idxOf a < g (Classical.choose hex)
          · exact ⟨h1.1, lt_of_lt_of_le h1.2 (le_trans (hgmono _ _ (Nat.le_succ _)) hgK)⟩
          · by_cases h2 : a ∈ L ∧ L.idxOf a < g (Classical.choose hex + 1)
            · exact ⟨h2.1, lt_of_lt_of_le h2.2 hgK⟩
            · simp only [h1, h2, ↓reduceIte, Bool.true_eq_false] at hwk
        have hcard1 := Finset.card_le_card hsub
        have hgK_le : g K ≤ L.length := by have := hgn K; omega
        rw [card_filter_idxOf_lt L hnd hgK_le] at hcard1
        exact le_trans hcard1 (hgt K) }

private theorem shiftAdv_nonfailed_left {n t : ℕ} (i j : Fin n) (hij : i ≠ j)
    (g : ℕ → ℕ) (hg0 : g 0 = 0) (hgmono : ∀ k₁ k₂, k₁ ≤ k₂ → g k₁ ≤ g k₂)
    (hgt : ∀ k, g k ≤ t) (hgn : ∀ k, g k ≤ n - 2) (m : ℕ) :
    i ∈ (shiftAdv i j hij g hg0 hgmono hgt hgn).nonfailed m := by
  rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
  intro k _
  have hi_not : i ∉ ((Finset.univ.erase i).erase j).toList := by simp
  simp [shiftAdv, hi_not]

private theorem shiftAdv_nonfailed_right {n t : ℕ} (i j : Fin n) (hij : i ≠ j)
    (g : ℕ → ℕ) (hg0 : g 0 = 0) (hgmono : ∀ k₁ k₂, k₁ ≤ k₂ → g k₁ ≤ g k₂)
    (hgt : ∀ k, g k ≤ t) (hgn : ∀ k, g k ≤ n - 2) (m : ℕ) :
    j ∈ (shiftAdv i j hij g hg0 hgmono hgt hgn).nonfailed m := by
  rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
  intro k _
  have hj_not : j ∉ ((Finset.univ.erase i).erase j).toList := by simp
  simp [shiftAdv, hj_not]

private theorem shiftAdv_missingCount_left {n t : ℕ} (i j : Fin n) (hij : i ≠ j)
    (g : ℕ → ℕ) (hg0 : g 0 = 0) (hgmono : ∀ k₁ k₂, k₁ ≤ k₂ → g k₁ ≤ g k₂)
    (hgt : ∀ k, g k ≤ t) (hgn : ∀ k, g k ≤ n - 2) (k : ℕ) :
    missingCount (shiftAdv i j hij g hg0 hgmono hgt hgn) k i = g k := by
  cases k with
  | zero => simp [hg0]
  | succ k =>
    let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
    let L : List (Fin n) := rest.toList
    have hnd : L.Nodup := Finset.nodup_toList rest
    have hlen : L.length = n - 2 := by
      rw [Finset.length_toList, Finset.card_erase_of_mem (by simp [hij.symm]),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [missingCount_succ]
    have hfilt : (Finset.univ.filter fun a : Fin n ↦
        (shiftAdv i j hij g hg0 hgmono hgt hgn).deliver k a i = false) =
        (Finset.univ.filter fun a : Fin n ↦ a ∈ L ∧ L.idxOf a < g (k + 1)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmono := hgmono k (k + 1) (Nat.le_succ k)
      change (if a ∈ L ∧ L.idxOf a < g k then false
        else if a ∈ L ∧ L.idxOf a < g (k + 1) then decide (i ≠ i ∧ i ≠ a)
        else true) = false ↔ a ∈ L ∧ L.idxOf a < g (k + 1)
      by_cases h1 : a ∈ L ∧ L.idxOf a < g k
      · simp [h1, lt_of_lt_of_le h1.2 hmono]
      · by_cases h2 : a ∈ L ∧ L.idxOf a < g (k + 1)
        · simp [h2]
        · simp [h1, h2]
    rw [hfilt]
    exact card_filter_idxOf_lt L hnd (by have := hgn (k + 1); omega)

private theorem shiftAdv_missingCount_right {n t : ℕ} (i j : Fin n) (hij : i ≠ j)
    (g : ℕ → ℕ) (hg0 : g 0 = 0) (hgmono : ∀ k₁ k₂, k₁ ≤ k₂ → g k₁ ≤ g k₂)
    (hgt : ∀ k, g k ≤ t) (hgn : ∀ k, g k ≤ n - 2) (k : ℕ) :
    missingCount (shiftAdv i j hij g hg0 hgmono hgt hgn) (k + 1) j = g k := by
  let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
  let L : List (Fin n) := rest.toList
  have hnd : L.Nodup := Finset.nodup_toList rest
  have hlen : L.length = n - 2 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (by simp [hij.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [missingCount_succ]
  have hfilt : (Finset.univ.filter fun a : Fin n ↦
      (shiftAdv i j hij g hg0 hgmono hgt hgn).deliver k a j = false) =
      (Finset.univ.filter fun a : Fin n ↦ a ∈ L ∧ L.idxOf a < g k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if a ∈ L ∧ L.idxOf a < g k then false
      else if a ∈ L ∧ L.idxOf a < g (k + 1) then decide (j ≠ i ∧ j ≠ a)
      else true) = false ↔ a ∈ L ∧ L.idxOf a < g k
    by_cases h1 : a ∈ L ∧ L.idxOf a < g k
    · simp [h1]
    · by_cases h2 : a ∈ L ∧ L.idxOf a < g (k + 1)
      · have hja : j ≠ a := by
          intro heq
          subst heq
          have hjmem : j ∈ rest := Finset.mem_toList.mp h2.1
          simp [rest] at hjmem
        simp [hij.symm, hja, h2]
      · simp [h1, h2]
  rw [hfilt]
  exact card_filter_idxOf_lt L hnd (by have := hgn k; omega)

/-- One-step right-shift in Counting FloodSet with perfect recall: if `i ∈ N(r, m)`, `j ≠ i`,
and `missingCount r.adv m i ≤ min t (n - 2)`, then there is a run `r'` indistinguishable to `i`
at time `m` in which `j ∈ N(r', m)` has right-shifted missing-message counts:
`missingCount r'.adv 0 j = 0` and `missingCount r'.adv (k + 1) j = missingCount r.adv k i` for
all `k < m`. -/
private theorem countPR_right_shift_step {n t : ℕ} (r : RunId n t) (m : ℕ) (i j : Fin n)
    (hij : i ≠ j) (hi : i ∈ r.adv.nonfailed m) (hbd : missingCount r.adv m i ≤ n - 2) :
    ∃ r' : RunId n t,
      NStep (countPRExchange n) DecisionProtocol.noop r m r' m ∧
      j ∈ r'.adv.nonfailed m ∧
      (∀ k ≤ m, missingCount r'.adv k j = if k = 0 then 0 else missingCount r.adv (k - 1) i) := by
  let g : ℕ → ℕ := fun k ↦ missingCount r.adv (min k m) i
  have hg0 : g 0 = 0 := by simp [g]
  have hgmono : ∀ k₁ k₂, k₁ ≤ k₂ → g k₁ ≤ g k₂ := fun k₁ k₂ hle ↦
    missingCount_mono r.adv (min_le_min_right m hle) i
  have hgt : ∀ k, g k ≤ t := fun k ↦ missingCount_le_t r.adv (min k m) i
  have hgn : ∀ k, g k ≤ n - 2 := fun k ↦
    le_trans (missingCount_mono r.adv (Nat.min_le_right k m) i) hbd
  let F' : Adversary n t := shiftAdv i j hij g hg0 hgmono hgt hgn
  let v_i : Fin 2 := r.initVal i
  let w_i : Fin 2 := flipVal v_i
  let init' : Fin n → Fin 2 :=
    if w_i ∈ floodVals r m i then Function.update (fun _ ↦ v_i) j w_i else fun _ ↦ v_i
  let r' : RunId n t := ⟨init', F'⟩
  have hi' : i ∈ r'.adv.nonfailed m := shiftAdv_nonfailed_left i j hij g hg0 hgmono hgt hgn m
  have hj' : j ∈ r'.adv.nonfailed m := shiftAdv_nonfailed_right i j hij g hg0 hgmono hgt hgn m
  have hinit_i : r'.initVal i = v_i := by
    simp only [r', init']
    split_ifs
    · exact Function.update_of_ne hij w_i (fun _ ↦ v_i)
    · rfl
  have hW_eq : floodVals r' m i = floodVals r m i := by
    by_cases hw : w_i ∈ floodVals r m i
    · have hm1 : 1 ≤ m := by
        cases m with
        | zero =>
          simp only [floodVals_zero, Finset.mem_singleton] at hw
          exact absurd hw (flipVal_ne v_i)
        | succ _ => exact Nat.succ_pos _
      -- `j` never crashes in `F'`, so in round 1 `j` delivers `w_i` to `i`
      have hj_del : ∀ s, r'.adv.deliver s j i = true := fun s ↦ by
        have hj_al := shiftAdv_nonfailed_right i j hij g hg0 hgmono hgt hgn (s + 1)
        exact F'.deliver_eq_true_of_isAlive_succ ((F'.mem_nonfailed (s + 1) j).mp hj_al)
      have hw_in : ∀ s, 1 ≤ s → s ≤ m → w_i ∈ floodVals r' s i := by
        intro s hs1 hsm
        induction s with
        | zero => omega
        | succ s ih =>
          have his : i ∈ r'.adv.nonfailed (s + 1) :=
            shiftAdv_nonfailed_left i j hij g hg0 hgmono hgt hgn (s + 1)
          rw [floodVals_succ r' s i his, Finset.mem_biUnion]
          cases s with
          | zero =>
            refine ⟨j, by simp [hj_del 0], ?_⟩
            simp [r', init', hw]
          | succ s' =>
            have hdel_ii : r'.adv.deliver (s' + 1) i i = true := by
              have := (r'.adv.mem_nonfailed (s' + 2) i).mp his
              rwa [r'.adv.isAlive_succ] at this
            exact ⟨i, by simp [hdel_ii], ih (Nat.succ_pos s') (by omega)⟩
      have hw' : w_i ∈ floodVals r' m i := hw_in m hm1 (le_refl m)
      have hv' : v_i ∈ floodVals r' m i := by
        rw [← hinit_i]
        exact initVal_mem_floodVals r' m i hi'
      ext x
      constructor
      · intro _
        by_cases hxv : x = v_i
        · exact hxv ▸ initVal_mem_floodVals r m i hi
        · exact eq_flipVal_of_ne hxv ▸ hw
      · intro _
        by_cases hxv : x = v_i
        · exact hxv ▸ hv'
        · exact eq_flipVal_of_ne hxv ▸ hw'
    · have hW_r : floodVals r m i = {v_i} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by
            by_contra hne
            have hxw : x = w_i := eq_flipVal_of_ne hne
            exact hw (hxw ▸ hx),
          fun hx ↦ hx ▸ initVal_mem_floodVals r m i hi⟩
      have hW_r' : floodVals r' m i = {v_i} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          obtain ⟨a, ha⟩ :=
            (existsInitVal_iff x r' m).mp (mem_floodVals_imp_existsInitVal r' m i hx)
          simp only [r', init', hw, ↓reduceIte] at ha
          exact ha.symm
        · intro hx
          rw [hx, ← hinit_i]
          exact initVal_mem_floodVals r' m i hi'
      rw [hW_r, hW_r']
  have hhist_eq : missingHistory r'.adv m i = missingHistory r.adv m i := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hkm : k ≤ m := by simp only [missingHistory_length] at hk1; omega
    rw [missingHistory_getElem r'.adv m i hk1, missingHistory_getElem r.adv m i hk2,
        shiftAdv_missingCount_left]
    simp [g, Nat.min_eq_left hkm]
  have hind : Indist (countPRExchange n) DecisionProtocol.noop i r m r' m := by
    rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
        countPRExchange_state_eq r m i hi, countPRExchange_state_eq r' m i hi',
        hW_eq, hhist_eq, hinit_i]
  refine ⟨r', NStep.mk i hi hind, hj', fun k hkm ↦ ?_⟩
  cases k with
  | zero => simp
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [shiftAdv_missingCount_right]
    simp [g, Nat.min_eq_left (by omega : k' ≤ m)]

/-- In Counting FloodSet with perfect recall, if `m < min (t + 1) (n - 1)`, `i ∈ N(r, m)`, and
`missingCount r.adv m i < n - 1`, then `(r, m)` is `N`-connected to a failure-free run at time
`m`. -/
private theorem countPR_nConnected_failureFree {n t : ℕ} (r : RunId n t) {m : ℕ}
    (hm : m < min (t + 1) (n - 1)) {i : Fin n} (hi : i ∈ r.adv.nonfailed m)
    (hsmall : missingCount r.adv m i < n - 1) :
    ∃ r_ff : RunId n t, r_ff.adv.IsFailureFree ∧
      NConnected (countPRExchange n) DecisionProtocol.noop r m r_ff m := by
  have hn2 : 2 ≤ n := by omega
  have hother : ∀ a : Fin n, ∃ b : Fin n, a ≠ b := by
    intro a
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a} := fun b _ ↦
      Finset.mem_singleton.mpr (hno b).symm
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
    omega
  -- By induction on `d` (number of tail entries `> m - d` not yet known to be 0),
  -- reach a run where `missingCount` is `0` for all `k ≤ m`.
  have hzero_reach : ∀ d : ℕ, d ≤ m → ∀ (r₀ : RunId n t) (a : Fin n),
      a ∈ r₀.adv.nonfailed m →
      missingCount r₀.adv m a ≤ n - 2 →
      (∀ k, k + d ≤ m → missingCount r₀.adv k a = 0) →
      ∃ (r₁ : RunId n t) (b : Fin n),
        b ∈ r₁.adv.nonfailed m ∧
        (∀ k ≤ m, missingCount r₁.adv k b = 0) ∧
        NConnected (countPRExchange n) DecisionProtocol.noop r₀ m r₁ m := by
    intro d
    induction d with
    | zero =>
      intro _ r₀ a ha _ hzero
      exact ⟨r₀, a, ha, fun k hk ↦ hzero k (by omega), NConnected.refl _ _ _ _⟩
    | succ d ih =>
      intro hdm r₀ a ha hbd hzero
      obtain ⟨b, hab⟩ := hother a
      obtain ⟨rMid, hstep, hbMid, hcntMid⟩ := countPR_right_shift_step r₀ m a b hab ha hbd
      have hbdMid : missingCount rMid.adv m b ≤ n - 2 := by
        rw [hcntMid m (le_refl m)]
        split_ifs
        · omega
        · exact le_trans (missingCount_mono r₀.adv (Nat.sub_le m 1) a) hbd
      have hzeroMid : ∀ k, k + d ≤ m → missingCount rMid.adv k b = 0 := by
        intro k hk
        rw [hcntMid k (by omega)]
        split_ifs with hk0
        · rfl
        · exact hzero (k - 1) (by omega)
      obtain ⟨r₁, c, hc₁, hzero₁, hconn₁⟩ := ih (by omega) rMid b hbMid hbdMid hzeroMid
      exact ⟨r₁, c, hc₁, hzero₁, (NConnected.of_step hstep).trans hconn₁⟩
  have hbd0 : missingCount r.adv m i ≤ n - 2 := by omega
  obtain ⟨r₁, b, hb₁, hzero₁, hconn₁⟩ := hzero_reach m (le_refl m) r i hi hbd0
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      rw [hk0]
      exact missingCount_zero r.adv i)
  -- One final `~_b` step from `r₁` (which has all-zero missingHistory) to a failure-free run
  obtain ⟨c, hbc⟩ := hother b
  let v_b : Fin 2 := r₁.initVal b
  let w_b : Fin 2 := flipVal v_b
  let init_ff : Fin n → Fin 2 :=
    if w_b ∈ floodVals r₁ m b then Function.update (fun _ ↦ v_b) c w_b else fun _ ↦ v_b
  let r_ff : RunId n t := ⟨init_ff, Adversary.failureFree n t⟩
  have hb_ff : b ∈ r_ff.adv.nonfailed m := by
    rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
    intro k _; exact Adversary.failureFree_deliver n t k b b
  have hinit_b : r_ff.initVal b = v_b := by
    simp only [r_ff, init_ff]
    split_ifs
    · exact Function.update_of_ne hbc w_b (fun _ ↦ v_b)
    · rfl
  have hW_ff : floodVals r_ff m b = floodVals r₁ m b := by
    by_cases hw : w_b ∈ floodVals r₁ m b
    · have hm1 : 1 ≤ m := by
        cases m with
        | zero =>
          simp only [floodVals_zero, Finset.mem_singleton] at hw
          exact absurd hw (flipVal_ne v_b)
        | succ _ => exact Nat.succ_pos _
      rw [floodVals_failureFree_of_pos init_ff hm1 b]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        rw [← ha]
        simp only [init_ff, hw, ↓reduceIte]
        by_cases hac : a = c
        · subst hac; simp [hw]
        · simp [Function.update_of_ne hac, v_b, initVal_mem_floodVals r₁ m b hb₁]
      · intro hx
        by_cases hxv : x = v_b
        · exact ⟨b, by rw [hxv]; simp only [init_ff, hw, ↓reduceIte, Function.update_of_ne hbc]⟩
        · have hxw : x = w_b := eq_flipVal_of_ne hxv
          exact ⟨c, by rw [hxw]; simp only [init_ff, hw, ↓reduceIte, Function.update_self]⟩
    · have hW_s : floodVals r₁ m b = {v_b} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by
            by_contra hne
            have hxw : x = w_b := eq_flipVal_of_ne hne
            exact hw (hxw ▸ hx),
          fun hx ↦ hx ▸ initVal_mem_floodVals r₁ m b hb₁⟩
      rw [hW_s]
      cases m with
      | zero => rw [floodVals_zero, hinit_b]
      | succ m' =>
        rw [floodVals_failureFree_of_pos init_ff (Nat.succ_pos m') b]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, init_ff, hw,
          ↓reduceIte]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨b, h.symm⟩⟩
  have hhist_ff : missingHistory r_ff.adv m b = missingHistory r₁.adv m b := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hkm : k ≤ m := by simp only [missingHistory_length] at hk1; omega
    rw [missingHistory_getElem r_ff.adv m b hk1, missingHistory_getElem r₁.adv m b hk2,
        hzero₁ k hkm]
    exact missingCount_failureFree n t k b
  have hind : Indist (countPRExchange n) DecisionProtocol.noop b r₁ m r_ff m := by
    rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
        countPRExchange_state_eq r₁ m b hb₁, countPRExchange_state_eq r_ff m b hb_ff,
        hW_ff, hhist_ff, hinit_b]
  exact ⟨r_ff, Adversary.failureFree_isFailureFree n t,
    hconn₁.trans (NConnected.of_step (NStep.mk b hb₁ hind))⟩

/-! ### Main Theorems of Section 5 (`count_ck_iff` and `countPR_ck_iff`) -/

/-- Whenever `m ≥ min (t + 1) (n - 1)` or `missingCount r.adv m i ≥ n - 1` (with `1 ≤ m`),
common knowledge of `∃ v` holds in `countExchange` iff `v ∈ floodVals r m i`. -/
theorem count_ck_val_iff_of_cond {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m)
    (hcond : min (t + 1) (n - 1) ≤ m ∨ n - 1 ≤ missingCount r.adv m i) (v : Fin 2) :
    CommonKnowledge (countExchange n) DecisionProtocol.noop (existsInitVal v) r m ↔
      v ∈ floodVals r m i := by
  constructor
  · intro hck
    by_contra hnot
    -- Change all initial values to `flipVal v`, keeping the EXACT SAME adversary `r.adv`!
    let w : Fin 2 := flipVal v
    have hvi : r.initVal i = w :=
      eq_flipVal_of_ne (fun h ↦ hnot (h ▸ initVal_mem_floodVals r m i hi))
    have hW : floodVals r m i = {w} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ eq_flipVal_of_ne (fun h ↦ hnot (h ▸ hx)),
             fun hx ↦ hx ▸ hvi ▸ initVal_mem_floodVals r m i hi⟩
    let r' : RunId n t := ⟨fun _ ↦ w, r.adv⟩
    have hW' : floodVals r' m i = {w} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨a, ha⟩ := (existsInitVal_iff x r' m).mp (mem_floodVals_imp_existsInitVal r' m i hx)
        exact ha.symm
      · intro hx
        exact hx ▸ initVal_mem_floodVals r' m i hi
    have hind : Indist (countExchange n) DecisionProtocol.noop i r m r' m := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          countExchange_state_eq r m i hi, countExchange_state_eq r' m i hi]
      simp [r', hW, hW', hvi]
    have hex := (commonKnowledge_iff_nConnected (countExchange n) DecisionProtocol.noop ht
      (existsInitVal v) r m).mp hck r' m (NConnected.of_step (NStep.mk i hi hind))
    obtain ⟨j, hj⟩ := (existsInitVal_iff v r' m).mp hex
    exact flipVal_ne v hj
  · intro hv
    rcases hcond with hm | hmiss
    · -- Already common knowledge in FloodSet, lift via `count_storesAtLeastAsMuch_flood`
      have hck_fl := (flood_ck_val_iff_of_ge_min ht r hm hi v).mpr hv
      by_contra hno
      exact less_info_no_ck_sem (count_storesAtLeastAsMuch_flood n t) (existsInitVal v) r m hno
        hck_fl
    · cases m with
      | zero =>
        simp only [missingCount_zero] at hmiss
        have hm0 : min (t + 1) (n - 1) ≤ 0 := by omega
        have hck_fl := (flood_ck_val_iff_of_ge_min ht r hm0 hi v).mpr hv
        by_contra hno
        exact less_info_no_ck_sem (count_storesAtLeastAsMuch_flood n t) (existsInitVal v) r 0 hno
          hck_fl
      | succ m' =>
        -- Since `missingCount ≥ n - 1` at `m' + 1 ≥ 1`, `N(r, m' + 1) = {i}` is invariant!
        rw [commonKnowledge_iff_nConnected (countExchange n) DecisionProtocol.noop ht]
        have hprop : ∀ (k : ℕ) (r₁ r₂ : RunId n t) (m₁ m₂ : ℕ),
            m₁ = m' + 1 →
            r₁.adv.nonfailed m₁ = {i} →
            exchangeState (countExchange n) r₁ m₁ i = exchangeState (countExchange n) r (m' + 1) i →
            NReach (countExchange n) DecisionProtocol.noop k r₁ m₁ r₂ m₂ →
            m₂ = m' + 1 ∧ r₂.adv.nonfailed m₂ = {i} ∧
              exchangeState (countExchange n) r₂ m₂ i =
                exchangeState (countExchange n) r (m' + 1) i := by
          intro k
          induction k with
          | zero =>
            intro r₁ r₂ m₁ m₂ hm1 hnf1 hst1 hr
            cases hr
            exact ⟨hm1, hnf1, hst1⟩
          | succ k ih =>
            intro r₁ r₂ m₁ m₂ hm1 hnf1 hst1 hr
            cases hr with
            | succ hstep hrest =>
              rename_i rMid mMid
              obtain ⟨a, ha, hind⟩ :=
                (nStep_iff (countExchange n) DecisionProtocol.noop _ _ _ _).mp hstep
              have hai : a = i := Finset.mem_singleton.mp (hnf1 ▸ ha)
              rw [hai] at ha hind
              have hmMid : m₁ = mMid := hind.time_eq ha
              rw [← hmMid] at hind hrest
              rw [hm1] at hind ha hrest hst1
              have hiMid : i ∈ rMid.adv.nonfailed (m' + 1) := hind.mem_nonfailed ha
              have hstMid : exchangeState (countExchange n) rMid (m' + 1) i =
                  exchangeState (countExchange n) r (m' + 1) i := by
                have heq := (indist_iff (countExchange n) DecisionProtocol.noop i _ _ _ _).mp hind
                rw [← exchangeState_eq_runState, ← exchangeState_eq_runState] at heq
                exact heq.symm.trans hst1
              have hmissMid : missingCount rMid.adv (m' + 1) i = missingCount r.adv (m' + 1) i := by
                rw [countExchange_state_eq rMid (m' + 1) i hiMid,
                    countExchange_state_eq r (m' + 1) i hi, Option.some.injEq] at hstMid
                exact congrArg CountState.missing hstMid
              have hnfMid : rMid.adv.nonfailed (m' + 1) = {i} :=
                nonfailed_eq_singleton_of_missingCount_ge rMid.adv hiMid (hmissMid ▸ hmiss)
              exact ih rMid r₂ (m' + 1) m₂ rfl hnfMid hstMid hrest
        intro r' m'₁ hconn
        obtain ⟨k, hk⟩ := (nConnected_iff _ _ _ _ _ _).mp hconn
        have hnf0 : r.adv.nonfailed (m' + 1) = {i} :=
          nonfailed_eq_singleton_of_missingCount_ge r.adv hi hmiss
        obtain ⟨hmEq, hnf', hst'⟩ := hprop k r r' (m' + 1) m'₁ rfl hnf0 rfl hk
        subst hmEq
        have hi' : i ∈ r'.adv.nonfailed (m' + 1) := by rw [hnf']; exact Finset.mem_singleton_self i
        rw [countExchange_state_eq r' (m' + 1) i hi',
            countExchange_state_eq r (m' + 1) i hi, Option.some.injEq] at hst'
        have hW' : floodVals r' (m' + 1) i = floodVals r (m' + 1) i := congrArg CountState.vals hst'
        exact mem_floodVals_imp_existsInitVal r' (m' + 1) i (hW' ▸ hv)

/-- Section 5 Theorem 2 (`sec:counting`, lines 1075–1085): in Counting FloodSet with perfect
recall (`\exchange^{\counting(pr)}`) under `t < n`, when `r_i(m) = ⟨W, h, m, v_i⟩` (so
`i ∈ N(r, m)`), we have `(I, r, m) ⊨ ⋁_{v ∈ Values} C_N (∃ v)` if and only if
`m ≥ min (t + 1) (n - 1)` or there exists `1 ≤ k ≤ m` such that `h[k] ≥ n - 1`. -/
theorem countPR_ck_iff {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) {i : Fin n}
    {W : Finset (Fin 2)} {h : List ℕ} {v_i : Fin 2}
    (hstate : exchangeState (countPRExchange n) r m i = some ⟨W, h, m, v_i⟩) :
    ((Formula.commonKnowledge (Formula.existsVal 0)).or
      (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
        (countPRExchange n) DecisionProtocol.noop r m ↔
      min (t + 1) (n - 1) ≤ m ∨ ∃ k, 1 ≤ k ∧ k ≤ m ∧ n - 1 ≤ h.getD k 0 := by
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed (countPRExchange n) DecisionProtocol.noop r m i).mp
      (by rw [← exchangeState_eq_runState, hstate]; simp)
  have hst := countPRExchange_state_eq r m i hi
  rw [hstate, Option.some.injEq] at hst
  have hH : h = missingHistory r.adv m i := congrArg CountPRState.history hst
  simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
  constructor
  · intro hck
    by_contra hneg
    push Not at hneg
    obtain ⟨hlt, hno_k⟩ := hneg
    have hsmall : missingCount r.adv m i < n - 1 := by
      cases m with
      | zero => simp; omega
      | succ m' =>
        have hk := hno_k (m' + 1) (Nat.succ_pos m') (le_refl _)
        rw [hH, missingHistory_getD r.adv (m' + 1) i (le_refl _)] at hk
        exact hk
    obtain ⟨r_ff, hff, hconn⟩ := countPR_nConnected_failureFree r hlt hi hsmall
    have hno := fip_decision_time (countPRExchange n) DecisionProtocol.noop r_ff hff hlt
    simp only [Formula.satisfies_and, Formula.satisfies_not,
      Formula.satisfies_commonKnowledge_existsVal] at hno
    rcases hck with hck0 | hck1
    · exact hno.1 ((commonKnowledge_invariant_nConnected ht hconn).mp hck0)
    · exact hno.2 ((commonKnowledge_invariant_nConnected ht hconn).mp hck1)
  · intro hcond
    have hcond_c : min (t + 1) (n - 1) ≤ m ∨ n - 1 ≤ missingCount r.adv m i := by
      rcases hcond with hm | ⟨k, _, hkm, hge⟩
      · exact Or.inl hm
      · right
        rw [hH, missingHistory_getD r.adv m i hkm] at hge
        exact le_trans hge (missingCount_mono r.adv hkm i)
    have hmem := minVal_mem (floodVals_nonempty r m i hi)
    rcases fin2_eq_zero_or_one (minVal (floodVals r m i)) with h0 | h1
    · left
      have hck_c := (count_ck_val_iff_of_cond ht r m hi hcond_c 0).mpr (h0 ▸ hmem)
      by_contra hno
      exact less_info_no_ck_sem (countPR_storesAtLeastAsMuch_count n t) (existsInitVal 0) r m hno
        hck_c
    · right
      have hck_c := (count_ck_val_iff_of_cond ht r m hi hcond_c 1).mpr (h1 ▸ hmem)
      by_contra hno
      exact less_info_no_ck_sem (countPR_storesAtLeastAsMuch_count n t) (existsInitVal 1) r m hno
        hck_c

/-- Section 5 Theorem 1 (`sec:counting`, lines 1064–1074): in Counting FloodSet
(`\exchange^{\counting}`) under `t < n`, when `r_i(m) = ⟨W, h, m, v_i⟩` (so `i ∈ N(r, m)`),
we have `(I, r, m) ⊨ ⋁_{v ∈ Values} C_N (∃ v)` if and only if
`m ≥ min (t + 1) (n - 1)` or `h ≥ n - 1`. -/
theorem count_ck_iff {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) {i : Fin n}
    {W : Finset (Fin 2)} {h : ℕ} {v_i : Fin 2}
    (hstate : exchangeState (countExchange n) r m i = some ⟨W, h, m, v_i⟩) :
    ((Formula.commonKnowledge (Formula.existsVal 0)).or
      (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
        (countExchange n) DecisionProtocol.noop r m ↔
      min (t + 1) (n - 1) ≤ m ∨ n - 1 ≤ h := by
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed (countExchange n) DecisionProtocol.noop r m i).mp
      (by rw [← exchangeState_eq_runState, hstate]; simp)
  have hst := countExchange_state_eq r m i hi
  rw [hstate, Option.some.injEq] at hst
  have hM : h = missingCount r.adv m i := congrArg CountState.missing hst
  simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
  constructor
  · intro hck
    -- Transfer `¬ C_N` from `countPRExchange` via `countPR_storesAtLeastAsMuch_count`
    have hck_pr : ((Formula.commonKnowledge (Formula.existsVal 0)).or
        (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
          (countPRExchange n) DecisionProtocol.noop r m := by
      simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
      rcases hck with hck0 | hck1
      · left; by_contra hno
        exact less_info_no_ck_sem (countPR_storesAtLeastAsMuch_count n t) _ r m hno hck0
      · right; by_contra hno
        exact less_info_no_ck_sem (countPR_storesAtLeastAsMuch_count n t) _ r m hno hck1
    have hpr_iff := (countPR_ck_iff ht r m (countPRExchange_state_eq r m i hi)).mp hck_pr
    rcases hpr_iff with hm | ⟨k, _, hkm, hge⟩
    · exact Or.inl hm
    · right
      rw [missingHistory_getD r.adv m i hkm] at hge
      exact hM ▸ le_trans hge (missingCount_mono r.adv hkm i)
  · intro hcond
    have hcond' : min (t + 1) (n - 1) ≤ m ∨ n - 1 ≤ missingCount r.adv m i := hM ▸ hcond
    have hmem := minVal_mem (floodVals_nonempty r m i hi)
    rcases fin2_eq_zero_or_one (minVal (floodVals r m i)) with h0 | h1
    · exact Or.inl ((count_ck_val_iff_of_cond ht r m hi hcond' 0).mpr (h0 ▸ hmem))
    · exact Or.inr ((count_ck_val_iff_of_cond ht r m hi hcond' 1).mpr (h1 ▸ hmem))

/-! ### Optimality of Counting FloodSet and Counting FloodSet (Perfect Recall) -/

/-- Per-value common-knowledge characterization for `countPRExchange` when the stopping condition
holds. -/
private theorem countPR_ck_val_iff_of_cond {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ)
    {i : Fin n} (hi : i ∈ r.adv.nonfailed m)
    (hcond : min (t + 1) (n - 1) ≤ m ∨ n - 1 ≤ missingCount r.adv m i) (v : Fin 2) :
    CommonKnowledge (countPRExchange n) DecisionProtocol.noop (existsInitVal v) r m ↔
      v ∈ floodVals r m i := by
  constructor
  · intro hck
    by_contra hnot
    let w : Fin 2 := flipVal v
    have hvi : r.initVal i = w :=
      eq_flipVal_of_ne (fun h ↦ hnot (h ▸ initVal_mem_floodVals r m i hi))
    have hW : floodVals r m i = {w} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ eq_flipVal_of_ne (fun h ↦ hnot (h ▸ hx)),
             fun hx ↦ hx ▸ hvi ▸ initVal_mem_floodVals r m i hi⟩
    let r' : RunId n t := ⟨fun _ ↦ w, r.adv⟩
    have hW' : floodVals r' m i = {w} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨a, ha⟩ := (existsInitVal_iff x r' m).mp (mem_floodVals_imp_existsInitVal r' m i hx)
        exact ha.symm
      · intro hx
        exact hx ▸ initVal_mem_floodVals r' m i hi
    have hind : Indist (countPRExchange n) DecisionProtocol.noop i r m r' m := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          countPRExchange_state_eq r m i hi, countPRExchange_state_eq r' m i hi]
      simp [r', hW, hW', hvi]
    have hex := (commonKnowledge_iff_nConnected (countPRExchange n) DecisionProtocol.noop ht
      (existsInitVal v) r m).mp hck r' m (NConnected.of_step (NStep.mk i hi hind))
    obtain ⟨j, hj⟩ := (existsInitVal_iff v r' m).mp hex
    exact flipVal_ne v hj
  · intro hv
    have hck_c := (count_ck_val_iff_of_cond ht r m hi hcond v).mpr hv
    by_contra hno
    exact less_info_no_ck_sem (countPR_storesAtLeastAsMuch_count n t) (existsInitVal v) r m hno
      hck_c

/-- Program 4 (`countDecision`) implements `\kbp^\opt` with respect to `\exchange^{\counting}`. -/
theorem count_implementsKbpOpt {n t : ℕ} (ht : t < n) :
    ImplementsKbpOpt t (countExchange n) (countDecision n t) := by
  rw [implementsKbpOpt_iff]
  intro r m i s hs
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed (countExchange n) (countDecision n t) r m i).mp
      (by simp [hs])
  have hst : s = ⟨floodVals r m i, missingCount r.adv m i, m, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (countExchange n) (countExchange_actionIndependent n)
      (countDecision n t) r m i
    rw [hs, countExchange_state_eq r m i hi] at heq
    exact Option.some.inj heq
  have hck_iff : ∀ v : Fin 2,
      (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies
        (countExchange n) (countDecision n t) r m ↔
      CommonKnowledge (countExchange n) DecisionProtocol.noop (existsInitVal v) r m := by
    intro v
    rw [Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hi]
    exact commonKnowledge_eq_of_actionIndependent (countExchange n)
      (countExchange_actionIndependent n) (countDecision n t) DecisionProtocol.noop
      (existsInitVal v) r m
  subst hst
  simp only [countDecision]
  by_cases hcond : min (t + 1) (n - 1) ≤ m ∨ n - 1 ≤ missingCount r.adv m i
  · have hite : (if min (t + 1) (n - 1) ≤ m then Action.decide (minVal (floodVals r m i))
        else if n - 1 ≤ missingCount r.adv m i then Action.decide (minVal (floodVals r m i))
        else Action.noop) = Action.decide (minVal (floodVals r m i)) := by
      rcases hcond with h1 | h2
      · simp [h1]
      · by_cases h1 : min (t + 1) (n - 1) ≤ m <;> simp [h1, h2]
    rw [hite]
    by_cases h0 : (0 : Fin 2) ∈ floodVals r m i
    · rw [minVal_of_zero_mem h0]
      symm
      apply kbpOptAction_eq_decide_zero
      rw [hck_iff 0, count_ck_val_iff_of_cond ht r m hi hcond 0]
      exact h0
    · rw [minVal_of_zero_not_mem h0]
      have h1 : (1 : Fin 2) ∈ floodVals r m i := by
        have hmem := minVal_mem (floodVals_nonempty r m i hi)
        rwa [minVal_of_zero_not_mem h0] at hmem
      symm
      apply kbpOptAction_eq_decide_one
      · rw [hck_iff 0, count_ck_val_iff_of_cond ht r m hi hcond 0]; exact h0
      · rw [hck_iff 1, count_ck_val_iff_of_cond ht r m hi hcond 1]; exact h1
  · push Not at hcond
    have h1 : ¬ min (t + 1) (n - 1) ≤ m := by omega
    have h2 : ¬ n - 1 ≤ missingCount r.adv m i := by omega
    simp only [h1, h2, ↓reduceIte]
    have hno : ¬ (CommonKnowledge (countExchange n) DecisionProtocol.noop (existsInitVal 0) r m ∨
        CommonKnowledge (countExchange n) DecisionProtocol.noop (existsInitVal 1) r m) := by
      intro hor
      have hres := (count_ck_iff ht r m (countExchange_state_eq r m i hi)).mp
        (by
          simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
          exact hor)
      rcases hres with ha | hb
      · exact h1 ha
      · exact h2 hb
    symm
    apply kbpOptAction_eq_noop
    · rw [hck_iff 0]; exact fun h ↦ hno (Or.inl h)
    · rw [hck_iff 1]; exact fun h ↦ hno (Or.inr h)

/-- `countDecision` satisfies Self-Agreement. -/
theorem count_selfAgreement {n t : ℕ} :
    SelfAgreement t (countExchange n) (countDecision n t) := by
  rw [selfAgreement_iff]
  intro r m₁ m₂ i v v' hle hdec₁ hdec₂
  obtain ⟨s₁, hs₁, hP₁⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₁
  obtain ⟨s₂, hs₂, hP₂⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₂
  have hi₁ : i ∈ r.adv.nonfailed m₁ :=
    (runState_ne_none_iff_mem_nonfailed (countExchange n) (countDecision n t) r m₁ i).mp
      (by simp [hs₁])
  have hi₂ : i ∈ r.adv.nonfailed m₂ :=
    (runState_ne_none_iff_mem_nonfailed (countExchange n) (countDecision n t) r m₂ i).mp
      (by simp [hs₂])
  have hst₁ : s₁ = ⟨floodVals r m₁ i, missingCount r.adv m₁ i, m₁, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (countExchange n) (countExchange_actionIndependent n)
      (countDecision n t) r m₁ i
    rw [hs₁, countExchange_state_eq r m₁ i hi₁] at heq
    exact Option.some.inj heq
  have hst₂ : s₂ = ⟨floodVals r m₂ i, missingCount r.adv m₂ i, m₂, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (countExchange n) (countExchange_actionIndependent n)
      (countDecision n t) r m₂ i
    rw [hs₂, countExchange_state_eq r m₂ i hi₂] at heq
    exact Option.some.inj heq
  subst hst₁; subst hst₂
  simp only [countDecision] at hP₁ hP₂
  have hcond₁ : min (t + 1) (n - 1) ≤ m₁ ∨ n - 1 ≤ missingCount r.adv m₁ i := by
    by_contra hno
    push Not at hno
    have h1 : ¬ min (t + 1) (n - 1) ≤ m₁ := by omega
    have h2 : ¬ n - 1 ≤ missingCount r.adv m₁ i := by omega
    simp [h1, h2] at hP₁
  have hv₁ : v = minVal (floodVals r m₁ i) := by
    split_ifs at hP₁
    · exact (Action.decide.inj hP₁).symm
    · exact (Action.decide.inj hP₁).symm
  have hv₂ : v' = minVal (floodVals r m₂ i) := by
    split_ifs at hP₂
    · exact (Action.decide.inj hP₂).symm
    · exact (Action.decide.inj hP₂).symm
  have heq_m₁ : ∀ a ∈ r.adv.nonfailed m₁, ∀ b ∈ r.adv.nonfailed m₁,
      floodVals r m₁ a = floodVals r m₁ b := by
    rcases hcond₁ with hm₁ | hmiss₁
    · exact fun a ha b hb ↦ floodVals_eq_of_ge_min r hm₁ ha hb
    · cases m₁ with
      | zero =>
        simp only [missingCount_zero] at hmiss₁
        exact fun a ha b hb ↦ floodVals_eq_of_ge_min r (by omega) ha hb
      | succ m₁' =>
        have hnf := nonfailed_eq_singleton_of_missingCount_ge r.adv hi₁ hmiss₁
        intro a ha b hb
        rw [hnf, Finset.mem_singleton] at ha hb
        rw [ha, hb]
  rw [hv₁, hv₂, lynch_lem2_stable r m₁ heq_m₁ m₂ hle i hi₂]

/-- `countDecision` satisfies Termination. -/
theorem count_termination {n t : ℕ} :
    Termination t (countExchange n) (countDecision n t) := by
  rw [termination_iff]
  intro r i
  refine ⟨min (t + 1) (n - 1), ?_⟩
  by_cases hi : i ∈ r.adv.nonfailed (min (t + 1) (n - 1))
  · right
    have hs := countExchange_state_eq r (min (t + 1) (n - 1)) i hi
    rw [← runState_eq_exchangeState (countExchange n) (countExchange_actionIndependent n)
      (countDecision n t)] at hs
    refine ⟨minVal (floodVals r (min (t + 1) (n - 1)) i), (isDeciding_iff _ _ _ _ _ _).mpr
      ⟨_, hs, ?_⟩⟩
    simp [countDecision]
  · exact Or.inl hi

/-- Section 5 Optimality Corollary 1 (`sec:counting`, lines 1088–1092): under `t < n`,
Counting FloodSet (`countDecision`) is an optimum SBA protocol with respect to
`\exchange^{\counting}` in `Crash_t`. -/
theorem count_isOptimumSBA {n t : ℕ} (ht : t < n) :
    IsOptimumSBA t (countExchange n) (countDecision n t) :=
  isOptimumSBA_of_implementsKbpOpt
    (isSBA_of_implementsKbpOpt (count_implementsKbpOpt ht) count_selfAgreement)
    (count_implementsKbpOpt ht)
    (countExchange_actionIndependent n)

/-- Program 5 (`countPRDecision`) implements `\kbp^\opt` with respect to
`\exchange^{\counting(pr)}`. -/
theorem countPR_implementsKbpOpt {n t : ℕ} (ht : t < n) :
    ImplementsKbpOpt t (countPRExchange n) (countPRDecision n t) := by
  rw [implementsKbpOpt_iff]
  intro r m i s hs
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed (countPRExchange n) (countPRDecision n t) r m i).mp
      (by simp [hs])
  have hst : s = ⟨floodVals r m i, missingHistory r.adv m i, m, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (countPRExchange n) (countPRExchange_actionIndependent n)
      (countPRDecision n t) r m i
    rw [hs, countPRExchange_state_eq r m i hi] at heq
    exact Option.some.inj heq
  have hck_iff : ∀ v : Fin 2,
      (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies
        (countPRExchange n) (countPRDecision n t) r m ↔
      CommonKnowledge (countPRExchange n) DecisionProtocol.noop (existsInitVal v) r m := by
    intro v
    rw [Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hi]
    exact commonKnowledge_eq_of_actionIndependent (countPRExchange n)
      (countPRExchange_actionIndependent n) (countPRDecision n t) DecisionProtocol.noop
      (existsInitVal v) r m
  have hex_iff : (∃ k : Fin (m + 1), n - 1 ≤ (missingHistory r.adv m i).getD k.val 0) ↔
      n - 1 ≤ missingCount r.adv m i := by
    constructor
    · rintro ⟨k, hge⟩
      have hkm : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
      rw [missingHistory_getD r.adv m i hkm] at hge
      exact le_trans hge (missingCount_mono r.adv hkm i)
    · intro hge
      exact ⟨⟨m, Nat.lt_succ_self m⟩, by rw [missingHistory_getLast]; exact hge⟩
  subst hst
  simp only [countPRDecision, hex_iff]
  by_cases hcond : min (t + 1) (n - 1) ≤ m ∨ n - 1 ≤ missingCount r.adv m i
  · have hite : (if min (t + 1) (n - 1) ≤ m then Action.decide (minVal (floodVals r m i))
        else if n - 1 ≤ missingCount r.adv m i then Action.decide (minVal (floodVals r m i))
        else Action.noop) = Action.decide (minVal (floodVals r m i)) := by
      rcases hcond with h1 | h2
      · simp [h1]
      · by_cases h1 : min (t + 1) (n - 1) ≤ m <;> simp [h1, h2]
    rw [hite]
    by_cases h0 : (0 : Fin 2) ∈ floodVals r m i
    · rw [minVal_of_zero_mem h0]
      symm
      apply kbpOptAction_eq_decide_zero
      rw [hck_iff 0, countPR_ck_val_iff_of_cond ht r m hi hcond 0]
      exact h0
    · rw [minVal_of_zero_not_mem h0]
      have h1 : (1 : Fin 2) ∈ floodVals r m i := by
        have hmem := minVal_mem (floodVals_nonempty r m i hi)
        rwa [minVal_of_zero_not_mem h0] at hmem
      symm
      apply kbpOptAction_eq_decide_one
      · rw [hck_iff 0, countPR_ck_val_iff_of_cond ht r m hi hcond 0]; exact h0
      · rw [hck_iff 1, countPR_ck_val_iff_of_cond ht r m hi hcond 1]; exact h1
  · push Not at hcond
    have h1 : ¬ min (t + 1) (n - 1) ≤ m := by omega
    have h2 : ¬ n - 1 ≤ missingCount r.adv m i := by omega
    simp only [h1, h2, ↓reduceIte]
    have hno : ¬ (CommonKnowledge (countPRExchange n) DecisionProtocol.noop (existsInitVal 0) r m ∨
        CommonKnowledge (countPRExchange n) DecisionProtocol.noop (existsInitVal 1) r m) := by
      intro hor
      have hres := (countPR_ck_iff ht r m (countPRExchange_state_eq r m i hi)).mp
        (by
          simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
          exact hor)
      rcases hres with ha | ⟨k, _, hkm, hge⟩
      · exact h1 ha
      · rw [missingHistory_getD r.adv m i hkm] at hge
        exact h2 (le_trans hge (missingCount_mono r.adv hkm i))
    symm
    apply kbpOptAction_eq_noop
    · rw [hck_iff 0]; exact fun h ↦ hno (Or.inl h)
    · rw [hck_iff 1]; exact fun h ↦ hno (Or.inr h)

/-- `countPRDecision` satisfies Self-Agreement. -/
theorem countPR_selfAgreement {n t : ℕ} :
    SelfAgreement t (countPRExchange n) (countPRDecision n t) := by
  rw [selfAgreement_iff]
  intro r m₁ m₂ i v v' hle hdec₁ hdec₂
  obtain ⟨s₁, hs₁, hP₁⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₁
  obtain ⟨s₂, hs₂, hP₂⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₂
  have hi₁ : i ∈ r.adv.nonfailed m₁ :=
    (runState_ne_none_iff_mem_nonfailed (countPRExchange n) (countPRDecision n t) r m₁ i).mp
      (by simp [hs₁])
  have hi₂ : i ∈ r.adv.nonfailed m₂ :=
    (runState_ne_none_iff_mem_nonfailed (countPRExchange n) (countPRDecision n t) r m₂ i).mp
      (by simp [hs₂])
  have hst₁ : s₁ = ⟨floodVals r m₁ i, missingHistory r.adv m₁ i, m₁, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (countPRExchange n) (countPRExchange_actionIndependent n)
      (countPRDecision n t) r m₁ i
    rw [hs₁, countPRExchange_state_eq r m₁ i hi₁] at heq
    exact Option.some.inj heq
  have hst₂ : s₂ = ⟨floodVals r m₂ i, missingHistory r.adv m₂ i, m₂, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (countPRExchange n) (countPRExchange_actionIndependent n)
      (countPRDecision n t) r m₂ i
    rw [hs₂, countPRExchange_state_eq r m₂ i hi₂] at heq
    exact Option.some.inj heq
  subst hst₁; subst hst₂
  simp only [countPRDecision] at hP₁ hP₂
  have hcond₁ : min (t + 1) (n - 1) ≤ m₁ ∨ n - 1 ≤ missingCount r.adv m₁ i := by
    by_cases h1 : min (t + 1) (n - 1) ≤ m₁
    · exact Or.inl h1
    · by_cases h2 : ∃ k : Fin (m₁ + 1), n - 1 ≤ (missingHistory r.adv m₁ i).getD k.val 0
      · right
        obtain ⟨k, hge⟩ := h2
        have hkm : k.val ≤ m₁ := Nat.lt_succ_iff.mp k.isLt
        rw [missingHistory_getD r.adv m₁ i hkm] at hge
        exact le_trans hge (missingCount_mono r.adv hkm i)
      · simp only [h1, h2, ↓reduceIte] at hP₁
        cases hP₁
  have hv₁ : v = minVal (floodVals r m₁ i) := by
    split_ifs at hP₁
    · exact (Action.decide.inj hP₁).symm
    · exact (Action.decide.inj hP₁).symm
  have hv₂ : v' = minVal (floodVals r m₂ i) := by
    split_ifs at hP₂
    · exact (Action.decide.inj hP₂).symm
    · exact (Action.decide.inj hP₂).symm
  have heq_m₁ : ∀ a ∈ r.adv.nonfailed m₁, ∀ b ∈ r.adv.nonfailed m₁,
      floodVals r m₁ a = floodVals r m₁ b := by
    rcases hcond₁ with hm₁ | hmiss₁
    · exact fun a ha b hb ↦ floodVals_eq_of_ge_min r hm₁ ha hb
    · cases m₁ with
      | zero =>
        simp only [missingCount_zero] at hmiss₁
        exact fun a ha b hb ↦ floodVals_eq_of_ge_min r (by omega) ha hb
      | succ m₁' =>
        have hnf := nonfailed_eq_singleton_of_missingCount_ge r.adv hi₁ hmiss₁
        intro a ha b hb
        rw [hnf, Finset.mem_singleton] at ha hb
        rw [ha, hb]
  rw [hv₁, hv₂, lynch_lem2_stable r m₁ heq_m₁ m₂ hle i hi₂]

/-- `countPRDecision` satisfies Termination. -/
theorem countPR_termination {n t : ℕ} :
    Termination t (countPRExchange n) (countPRDecision n t) := by
  rw [termination_iff]
  intro r i
  refine ⟨min (t + 1) (n - 1), ?_⟩
  by_cases hi : i ∈ r.adv.nonfailed (min (t + 1) (n - 1))
  · right
    have hs := countPRExchange_state_eq r (min (t + 1) (n - 1)) i hi
    rw [← runState_eq_exchangeState (countPRExchange n) (countPRExchange_actionIndependent n)
      (countPRDecision n t)] at hs
    refine ⟨minVal (floodVals r (min (t + 1) (n - 1)) i), (isDeciding_iff _ _ _ _ _ _).mpr
      ⟨_, hs, ?_⟩⟩
    simp [countPRDecision]
  · exact Or.inl hi

/-- Section 5 Optimality Corollary 2 (`sec:counting`, lines 1088–1092): under `t < n`,
Counting FloodSet with perfect recall (`countPRDecision`) is an optimum SBA protocol with
respect to `\exchange^{\counting(pr)}` in `Crash_t`. -/
theorem countPR_isOptimumSBA {n t : ℕ} (ht : t < n) :
    IsOptimumSBA t (countPRExchange n) (countPRDecision n t) :=
  isOptimumSBA_of_implementsKbpOpt
    (isSBA_of_implementsKbpOpt (countPR_implementsKbpOpt ht) countPR_selfAgreement)
    (countPR_implementsKbpOpt ht)
    (countPRExchange_actionIndependent n)

end

end Papers.arxiv_2511_22380
