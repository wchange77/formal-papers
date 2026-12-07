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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# FloodSet Protocol and Optimality

This module formalizes Section 4 (`sec:floodset`) of Alpturer, van der Meyden, Ruj, and Wong,
*Optimality of Simultaneous Consensus with Limited Information Exchange (Extended Abstract)*
(`arXiv:2511.22380`), proved unconditionally under standard Lean axioms.

## Main definitions

- `FloodState`, `floodExchange` (`\exchange^\flood`): the FloodSet information-exchange protocol.
- `minVal` and `flipVal`: binary value helpers on `Fin 2`.
- `floodDecision` (`P^\flood`, Program 2) and `floodPlusDecision` (`P^{\flood+}`, Program 3).
- `floodVals`: the set `W_i(r, m)` of values seen by agent `i` at `(r, m)`.

## Main results

- `lynch_lem1`: Lemma `lem:lynch1` (Lynch, Lemma 6.1), a clean round equalizes `W_i(r, m)`.
- `lynch_lem2_stable` and `lynch_lem2`: Lemma `lem:lynch2` (Lynch, Lemma 6.2), agreement on
  `W_i(r, m)` persists at all later rounds.
- `flood_ck_iff`: Section 4 Theorem (L967–970), characterizing common knowledge of initial values
  in FloodSet by `m ≥ min (t + 1) (n - 1)`.
- `floodPlus_implementsKbpOpt`, `floodPlus_termination`, `floodPlus_isOptimumSBA`: optimality of
  `P^{\flood+}` with respect to `\exchange^\flood` (L973–975).
- `flood_ck_vacuous_at_t_eq_n`: boundary witness showing why the standing assumption `t < n`
  (Section 2, L343/L446) rather than `t ≤ n` (Section 4, L897) is needed.
-/

namespace Papers.arxiv_2511_22380

public section

/-- Flip a binary value in `Fin 2`: sends `0 ↦ 1` and `1 ↦ 0`. -/
def flipVal (v : Fin 2) : Fin 2 :=
  if v = 0 then 1 else 0

/-- Every element of `Fin 2` equals `0` or `1`. -/
theorem fin2_eq_zero_or_one (v : Fin 2) : v = 0 ∨ v = 1 := by
  match v with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- `flipVal v` is always distinct from `v`. -/
theorem flipVal_ne (v : Fin 2) : flipVal v ≠ v := by
  rcases fin2_eq_zero_or_one v with rfl | rfl <;> decide

/-- Any element of `Fin 2` distinct from `v` equals `flipVal v`. -/
theorem eq_flipVal_of_ne {x v : Fin 2} (h : x ≠ v) : x = flipVal v := by
  rcases fin2_eq_zero_or_one v with rfl | rfl <;>
    rcases fin2_eq_zero_or_one x with rfl | rfl <;>
    first | exact absurd rfl h | rfl

/-- Deterministic minimum of a subset of `Fin 2`: returns `0` if `0 ∈ W` and `1` otherwise.
For any nonempty `W : Finset (Fin 2)`, this is the minimum element of `W`. -/
def minVal (W : Finset (Fin 2)) : Fin 2 :=
  if (0 : Fin 2) ∈ W then 0 else 1

/-- If `0 ∈ W`, then `minVal W = 0`. -/
@[simp]
theorem minVal_of_zero_mem {W : Finset (Fin 2)} (h : (0 : Fin 2) ∈ W) : minVal W = 0 := by
  simp [minVal, h]

/-- If `0 ∉ W`, then `minVal W = 1`. -/
@[simp]
theorem minVal_of_zero_not_mem {W : Finset (Fin 2)} (h : (0 : Fin 2) ∉ W) : minVal W = 1 := by
  simp [minVal, h]

/-- For any nonempty `W : Finset (Fin 2)`, `minVal W ∈ W`. -/
theorem minVal_mem {W : Finset (Fin 2)} (hne : W.Nonempty) : minVal W ∈ W := by
  by_cases h0 : (0 : Fin 2) ∈ W
  · simp [minVal, h0]
  · obtain ⟨v, hv⟩ := hne
    rcases fin2_eq_zero_or_one v with rfl | rfl
    · exact absurd hv h0
    · simpa [minVal, h0] using hv

/-- For every `v ∈ W`, `minVal W ≤ v`. -/
theorem minVal_le {W : Finset (Fin 2)} {v : Fin 2} (hv : v ∈ W) : minVal W ≤ v := by
  by_cases h0 : (0 : Fin 2) ∈ W
  · simp [minVal, h0]
  · rcases fin2_eq_zero_or_one v with rfl | rfl
    · exact absurd hv h0
    · simp [minVal, h0]

/-- Nonfailed local state `⟨W_i, m, v_i⟩` in the FloodSet information exchange (`sec:floodset`,
lines 870–876). -/
@[ext]
structure FloodState : Type where
  /-- Set `W_i` of initial values seen so far. -/
  vals : Finset (Fin 2)
  /-- Current round number `m`. -/
  time : ℕ
  /-- Initial value `v_i` of the owning agent. -/
  initVal : Fin 2
  deriving DecidableEq

/-- The FloodSet information-exchange protocol `\exchange^\flood` (`sec:floodset`, L877–893). -/
def floodExchange (n : ℕ) : Exchange n (fun _ ↦ FloodState) (fun _ ↦ Finset (Fin 2)) :=
  fun _ ↦
    { init := fun v ↦ ⟨{v}, 0, v⟩
      init_injective := fun _ _ h ↦ by injection h
      time := FloodState.time
      time_init := fun _ ↦ rfl
      send := fun s _ _ ↦ some s.vals
      update := fun s _ recv ↦
        ⟨s.vals ∪ Finset.univ.biUnion fun j ↦ (recv j).getD ∅, s.time + 1, s.initVal⟩
      time_update := fun _ _ _ ↦ rfl }

/-- Initial state in `floodExchange`. -/
@[simp]
theorem floodExchange_init (n : ℕ) (i : Fin n) (v : Fin 2) :
    (floodExchange n i).init v = ⟨{v}, 0, v⟩ := by rfl

/-- Sent message in `floodExchange`. -/
@[simp]
theorem floodExchange_send (n : ℕ) (i : Fin n) (s : FloodState) (a : Action) (j : Fin n) :
    (floodExchange n i).send s a j = some s.vals := by rfl

/-- State update in `floodExchange`. -/
@[simp]
theorem floodExchange_update (n : ℕ) (i : Fin n) (s : FloodState) (a : Action)
    (recv : Fin n → Option (Finset (Fin 2))) :
    (floodExchange n i).update s a recv =
      ⟨s.vals ∪ Finset.univ.biUnion fun j ↦ (recv j).getD ∅, s.time + 1, s.initVal⟩ := by rfl

/-- `floodExchange` does not transmit information about actions (`sec:framework`, L440–441). -/
theorem floodExchange_actionIndependent (n : ℕ) : (floodExchange n).ActionIndependent := by
  rw [Exchange.actionIndependent_iff]
  intro _ _ _ _
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- The set `W_i(r, m)` of values known to agent `i` at point `(r, m)` in FloodSet
(returning `∅` if agent `i` has crashed). -/
def floodVals {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n) : Finset (Fin 2) :=
  match exchangeState (floodExchange n) r m i with
  | none => ∅
  | some s => s.vals

/-- At time `0`, `W_i(r, 0) = {r.initVal i}`. -/
@[simp]
theorem floodVals_zero {n t : ℕ} (r : RunId n t) (i : Fin n) :
    floodVals r 0 i = {r.initVal i} := by
  have h := runState_zero (floodExchange n) DecisionProtocol.noop r i
  simp [floodVals, exchangeState_eq_runState, h]

/-- Characterization of `exchangeState (floodExchange n)` at every nonfailed point `(r, m)`. -/
theorem floodExchange_state_eq {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed m) :
    exchangeState (floodExchange n) r m i = some ⟨floodVals r m i, m, r.initVal i⟩ := by
  have hne : runState (floodExchange n) DecisionProtocol.noop r m i ≠ none :=
    (runState_ne_none_iff_mem_nonfailed (floodExchange n) DecisionProtocol.noop r m i).mpr hi
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
  have htime : s.time = m :=
    time_of_runState_eq_some (floodExchange n) DecisionProtocol.noop r m i hs
  have hinit_all : ∀ (k : ℕ) (sk : FloodState),
      runState (floodExchange n) DecisionProtocol.noop r k i = some sk →
        sk.initVal = r.initVal i := by
    intro k
    induction k with
    | zero =>
      intro sk hsk
      simp only [runState_zero, floodExchange_init, Option.some.injEq] at hsk
      rw [← hsk]
    | succ k ih =>
      intro sk hsk
      rw [runState_succ] at hsk
      cases hprev : runState (floodExchange n) DecisionProtocol.noop r k i with
      | none => simp [hprev] at hsk
      | some sp =>
        simp only [hprev] at hsk
        cases hd : r.adv.deliver k i i with
        | false => simp [hd] at hsk
        | true =>
          simp only [hd, Bool.true_eq_false, ↓reduceIte, floodExchange_update,
            Option.some.injEq] at hsk
          rw [← hsk]
          exact ih sp hprev
  have hinit : s.initVal = r.initVal i := hinit_all m s hs
  have hvals : s.vals = floodVals r m i := by
    simp [floodVals, exchangeState_eq_runState, hs]
  rw [exchangeState_eq_runState, hs]
  congr 1
  exact FloodState.ext hvals htime hinit

/-- Recursive formula for `floodVals` at round `m + 1` for a nonfailed agent `i`:
`W_i(r, m + 1) = ⋃_{k : deliver m k i = true} W_k(r, m)`. -/
theorem floodVals_succ {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed (m + 1)) :
    floodVals r (m + 1) i =
      (Finset.univ.filter fun k : Fin n ↦ r.adv.deliver m k i = true).biUnion
        (fun k ↦ floodVals r m k) := by
  have hi_m : i ∈ r.adv.nonfailed m := r.adv.nonfailed_anti (Nat.le_succ m) hi
  have hdel_ii : r.adv.deliver m i i = true := by
    have := (r.adv.mem_nonfailed (m + 1) i).mp hi
    rwa [r.adv.isAlive_succ] at this
  have hst_m := floodExchange_state_eq r m i hi_m
  rw [exchangeState_eq_runState] at hst_m
  have hstep : runState (floodExchange n) DecisionProtocol.noop r (m + 1) i =
      some ⟨floodVals r m i ∪ Finset.univ.biUnion fun k ↦
        (if r.adv.deliver m k i = true then
          match runState (floodExchange n) DecisionProtocol.noop r m k with
          | none => none
          | some sk => some sk.vals
        else none).getD ∅, m + 1, r.initVal i⟩ := by
    rw [runState_succ, hst_m]
    simp only [hdel_ii, Bool.true_eq_false, ↓reduceIte, floodExchange_send, floodExchange_update]
    refine congrArg some (FloodState.ext ?_ rfl rfl)
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine or_congr_right (exists_congr fun a ↦ ?_)
    by_cases h : r.adv.deliver m a i = true
    · simp only [h, ↓reduceIte]
      cases runState (floodExchange n) DecisionProtocol.noop r m a <;> rfl
    · simp [h]
  have hvals : floodVals r (m + 1) i =
      floodVals r m i ∪ Finset.univ.biUnion fun k ↦
        (if r.adv.deliver m k i = true then
          match runState (floodExchange n) DecisionProtocol.noop r m k with
          | none => none
          | some sk => some sk.vals
        else none).getD ∅ := by
    simp only [floodVals, exchangeState_eq_runState, hstep]
  rw [hvals]
  ext v
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro (hv | ⟨k, hk⟩)
    · exact ⟨i, hdel_ii, hv⟩
    · by_cases hki : r.adv.deliver m k i = true
      · simp only [hki, ↓reduceIte] at hk
        cases hsk : runState (floodExchange n) DecisionProtocol.noop r m k with
        | none => simp [hsk] at hk
        | some sk =>
          simp only [hsk, Option.getD_some] at hk
          refine ⟨k, hki, ?_⟩
          simpa [floodVals, exchangeState_eq_runState, hsk] using hk
      · simp [hki] at hk
  · rintro ⟨k, hki, hvk⟩
    right
    refine ⟨k, ?_⟩
    simp only [hki, ↓reduceIte]
    cases hsk : runState (floodExchange n) DecisionProtocol.noop r m k with
    | none =>
      simp only [floodVals, exchangeState_eq_runState, hsk] at hvk
      exact absurd hvk (Finset.notMem_empty v)
    | some sk =>
      simp only [Option.getD_some]
      simpa [floodVals, exchangeState_eq_runState, hsk] using hvk

/-- Agent `i`'s own initial value always belongs to `W_i(r, m)` while `i` is nonfailed. -/
theorem initVal_mem_floodVals {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed m) : r.initVal i ∈ floodVals r m i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [floodVals_succ r m i hi]
    refine Finset.mem_biUnion.mpr ⟨i, ?_, ih (r.adv.nonfailed_anti (Nat.le_succ m) hi)⟩
    have hdel : r.adv.deliver m i i = true := by
      have := (r.adv.mem_nonfailed (m + 1) i).mp hi
      rwa [r.adv.isAlive_succ] at this
    simp [hdel]

/-- `W_i(r, m)` is nonempty for every nonfailed agent `i`. -/
theorem floodVals_nonempty {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed m) : (floodVals r m i).Nonempty :=
  ⟨r.initVal i, initVal_mem_floodVals r m i hi⟩

/-- Every value in `W_i(r, m)` is the initial value of some agent in `r`. -/
theorem mem_floodVals_imp_existsInitVal {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n) {v : Fin 2}
    (hv : v ∈ floodVals r m i) : existsInitVal v r m := by
  induction m generalizing i with
  | zero =>
    simp only [floodVals_zero, Finset.mem_singleton] at hv
    exact (existsInitVal_iff v r 0).mpr ⟨i, hv.symm⟩
  | succ m ih =>
    by_cases hi : i ∈ r.adv.nonfailed (m + 1)
    · rw [floodVals_succ r m i hi, Finset.mem_biUnion] at hv
      obtain ⟨k, _, hvk⟩ := hv
      obtain ⟨j, hj⟩ := (existsInitVal_iff v r m).mp (ih k hvk)
      exact (existsInitVal_iff v r (m + 1)).mpr ⟨j, hj⟩
    · have hnone : exchangeState (floodExchange n) r (m + 1) i = none := by
        rw [exchangeState_eq_runState]
        by_contra hne
        exact hi ((runState_ne_none_iff_mem_nonfailed _ _ _ _ _).mp hne)
      simp only [floodVals, hnone] at hv
      exact absurd hv (Finset.notMem_empty v)

/-- In a failure-free run at time `m ≥ 1`, every agent has the set of all initial values. -/
theorem floodVals_failureFree_of_pos {n t : ℕ} (v : Fin n → Fin 2) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin n) :
    floodVals ⟨v, Adversary.failureFree n t⟩ m i = Finset.univ.image v := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    have hi : i ∈ (Adversary.failureFree n t).nonfailed (m + 1) := by
      rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
      intro k _; exact Adversary.failureFree_deliver n t k i i
    rw [floodVals_succ _ m i hi]
    cases m with
    | zero =>
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        Adversary.failureFree_deliver, true_and, floodVals_zero, Finset.mem_singleton,
        Finset.mem_image]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
    | succ m' =>
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        Adversary.failureFree_deliver, true_and, ih (Nat.succ_pos m'), Finset.mem_image]
      exact ⟨fun ⟨_, j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨i, j, hj⟩⟩

/-! ### Lynch's Lemmas (`lem:lynch1` and `lem:lynch2`) -/

/-- Lemma `lem:lynch1` (`sec:floodset`, lines 931–935, citing Lynch [Lynch96, Lemma 6.1]):
if round `m` of run `r` of FloodSet is clean, then `W_i(r, m) = W_j(r, m)` for all nonfailed
agents `i, j ∈ N(r, m)`. -/
theorem lynch_lem1 {n t : ℕ} (r : RunId n t) (m : ℕ) (hclean : r.adv.CleanRound m)
    {i j : Fin n} (hi : i ∈ r.adv.nonfailed m) (hj : j ∈ r.adv.nonfailed m) :
    floodVals r m i = floodVals r m j := by
  obtain ⟨hm1, hcl⟩ := (r.adv.cleanRound_iff m).mp hclean
  cases hm : m with
  | zero => omega
  | succ k =>
    subst hm
    simp only [Nat.add_sub_cancel] at hcl
    rw [floodVals_succ r k i hi, floodVals_succ r k j hj]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hcl i hi j hj a, hcl j hj i hi a⟩

/-- Strong form of Lemma `lem:lynch2`: if all nonfailed agents at time `m` agree on `W`,
then for every `m' ≥ m` and every nonfailed agent `i ∈ N(r, m')`, `W_i(r, m') = W_i(r, m)`
(and hence all nonfailed agents at time `m'` share the exact same set `W`). -/
theorem lynch_lem2_stable {n t : ℕ} (r : RunId n t) (m : ℕ)
    (heq : ∀ i ∈ r.adv.nonfailed m, ∀ j ∈ r.adv.nonfailed m, floodVals r m i = floodVals r m j) :
    ∀ m' ≥ m, ∀ i ∈ r.adv.nonfailed m', floodVals r m' i = floodVals r m i := by
  intro m' hm'
  induction m' with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    intro i _; rfl
  | succ m' ih =>
    by_cases hlt : m ≤ m'
    · intro i hi
      have hi_m' : i ∈ r.adv.nonfailed m' := r.adv.nonfailed_anti (Nat.le_succ m') hi
      have hi_m : i ∈ r.adv.nonfailed m := r.adv.nonfailed_anti hlt hi_m'
      rw [floodVals_succ r m' i hi]
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hki, hvk⟩
        have hk_m' : k ∈ r.adv.nonfailed m' := by
          rw [r.adv.mem_nonfailed]
          by_contra hne
          have hf : r.adv.isAlive m' k = false := Bool.eq_false_iff.mpr hne
          have hdrop := r.adv.deliver_eq_false_of_isAlive_false (j := i) hf
          simp [hdrop] at hki
        have hk_m : k ∈ r.adv.nonfailed m := r.adv.nonfailed_anti hlt hk_m'
        rw [ih hlt k hk_m', heq k hk_m i hi_m] at hvk
        exact hvk
      · intro hv
        have hdel : r.adv.deliver m' i i = true := by
          have := (r.adv.mem_nonfailed (m' + 1) i).mp hi
          rwa [r.adv.isAlive_succ] at this
        refine ⟨i, hdel, ?_⟩
        rw [ih hlt i hi_m']
        exact hv
    · have hmeq : m = m' + 1 := by omega
      subst hmeq
      intro i _; rfl

/-- Lemma `lem:lynch2` (`sec:floodset`, lines 936–940, citing Lynch [Lynch96, Lemma 6.2]):
if `W_i(r, m) = W_j(r, m)` for all nonfailed agents `i, j` at time `m`, then
`W_i(r, m') = W_j(r, m')` for all `m' ≥ m` (in particular, for all `m ≤ m' ≤ t + 1`). -/
theorem lynch_lem2 {n t : ℕ} (r : RunId n t) (m : ℕ)
    (heq : ∀ i ∈ r.adv.nonfailed m, ∀ j ∈ r.adv.nonfailed m, floodVals r m i = floodVals r m j)
    {m' : ℕ} (hm1 : m ≤ m')
    {i j : Fin n} (hi : i ∈ r.adv.nonfailed m') (hj : j ∈ r.adv.nonfailed m') :
    floodVals r m' i = floodVals r m' j := by
  rw [lynch_lem2_stable r m heq m' hm1 i hi, lynch_lem2_stable r m heq m' hm1 j hj]
  exact heq i (r.adv.nonfailed_anti hm1 hi) j (r.adv.nonfailed_anti hm1 hj)

/-- By time `m ≥ min (t + 1) (n - 1)`, all nonfailed agents in FloodSet have identical `W`. -/
theorem floodVals_eq_of_ge_min {n t : ℕ} (r : RunId n t) {m : ℕ}
    (hm : min (t + 1) (n - 1) ≤ m) {i j : Fin n}
    (hi : i ∈ r.adv.nonfailed m) (hj : j ∈ r.adv.nonfailed m) :
    floodVals r m i = floodVals r m j := by
  rcases r.adv.exists_noNewCrash_or_card_nonfailed_le_one hm with ⟨s, _, hsm, hnc⟩ | hcard
  · have hcl : r.adv.CleanRound s := r.adv.cleanRound_of_noNewCrash hnc
    have heqs : ∀ a ∈ r.adv.nonfailed s, ∀ b ∈ r.adv.nonfailed s,
        floodVals r s a = floodVals r s b :=
      fun a ha b hb ↦ lynch_lem1 r s hcl ha hb
    rw [lynch_lem2_stable r s heqs m hsm i hi, lynch_lem2_stable r s heqs m hsm j hj]
    exact heqs i (r.adv.nonfailed_anti hsm hi) j (r.adv.nonfailed_anti hsm hj)
  · have hij : i = j := Finset.card_le_one.mp hcard i hi j hj
    rw [hij]

/-! ### FloodSet Decision Protocols and Main Theorem -/

/-- Original FloodSet decision protocol `P^\flood` (Program 2, `alg:lynch`, L909–915). -/
def floodDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ FloodState) :=
  fun _ s ↦ if s.time = t + 1 then Action.decide (minVal s.vals) else Action.noop

/-- Refined FloodSet decision protocol `P^{\flood+}` (Program 3, `alg:lynch+`, L958–964). -/
def floodPlusDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ FloodState) :=
  fun _ s ↦ if min (t + 1) (n - 1) ≤ s.time then Action.decide (minVal s.vals) else Action.noop

/-- At time `m ≥ min (t + 1) (n - 1)`, common knowledge of `∃ v` in FloodSet holds iff
`v ∈ W_i(r, m)` for a nonfailed agent `i ∈ N(r, m)`. -/
theorem flood_ck_val_iff_of_ge_min {n t : ℕ} (ht : t < n) (r : RunId n t) {m : ℕ}
    (hm : min (t + 1) (n - 1) ≤ m) {i : Fin n} (hi : i ∈ r.adv.nonfailed m) (v : Fin 2) :
    CommonKnowledge (floodExchange n) DecisionProtocol.noop (existsInitVal v) r m ↔
      v ∈ floodVals r m i := by
  constructor
  · intro hck
    by_contra hnot
    let w : Fin 2 := flipVal v
    have hwne : w ≠ v := flipVal_ne v
    have hvi : r.initVal i = w :=
      eq_flipVal_of_ne (fun h ↦ hnot (h ▸ initVal_mem_floodVals r m i hi))
    have hW : floodVals r m i = {w} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ eq_flipVal_of_ne (fun h ↦ hnot (h ▸ hx)),
             fun hx ↦ hx ▸ hvi ▸ initVal_mem_floodVals r m i hi⟩
    let r' : RunId n t := ⟨fun _ ↦ w, Adversary.failureFree n t⟩
    have hi' : i ∈ r'.adv.nonfailed m := by
      rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
      intro k _; exact Adversary.failureFree_deliver n t k i i
    have hW' : floodVals r' m i = {w} := by
      cases m with
      | zero => simp [r']
      | succ m' =>
        rw [floodVals_failureFree_of_pos (fun _ ↦ w) (Nat.succ_pos m') i]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨i, h.symm⟩⟩
    have hind : Indist (floodExchange n) DecisionProtocol.noop i r m r' m := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          floodExchange_state_eq r m i hi, floodExchange_state_eq r' m i hi']
      simp [r', hW, hW', hvi]
    have hconn : NConnected (floodExchange n) DecisionProtocol.noop r m r' m :=
      NConnected.of_step (NStep.mk i hi hind)
    have hex := (commonKnowledge_iff_nConnected (floodExchange n) DecisionProtocol.noop ht
      (existsInitVal v) r m).mp hck r' m hconn
    obtain ⟨j, hj⟩ := (existsInitVal_iff v r' m).mp hex
    exact hwne hj
  · intro hv
    rw [commonKnowledge_iff_nConnected (floodExchange n) DecisionProtocol.noop ht]
    have hprop : ∀ (k : ℕ) (r₁ r₂ : RunId n t) (m₁ m₂ : ℕ),
        m₁ = m →
        (∀ j ∈ r₁.adv.nonfailed m₁, floodVals r₁ m₁ j = floodVals r m i) →
        NReach (floodExchange n) DecisionProtocol.noop k r₁ m₁ r₂ m₂ →
        m₂ = m ∧ ∀ j ∈ r₂.adv.nonfailed m₂, floodVals r₂ m₂ j = floodVals r m i := by
      intro k
      induction k with
      | zero =>
        intro r₁ r₂ m₁ m₂ hm1 hall hr
        cases hr
        exact ⟨hm1, hall⟩
      | succ k ih =>
        intro r₁ r₂ m₁ m₂ hm1 hall hr
        cases hr with
        | succ hstep hrest =>
          rename_i rMid mMid
          obtain ⟨a, ha, hind⟩ :=
            (nStep_iff (floodExchange n) DecisionProtocol.noop _ _ _ _).mp hstep
          have hmMid : m₁ = mMid := hind.time_eq ha
          have haMid : a ∈ rMid.adv.nonfailed mMid := hind.mem_nonfailed ha
          have hWa : floodVals rMid mMid a = floodVals r₁ m₁ a := by
            have heq := (indist_iff (floodExchange n) DecisionProtocol.noop a _ _ _ _).mp hind
            simp only [floodVals, exchangeState_eq_runState, heq]
          have hallMid : ∀ j ∈ rMid.adv.nonfailed mMid,
              floodVals rMid mMid j = floodVals r m i := by
            intro j hj
            rw [floodVals_eq_of_ge_min rMid (by omega) hj haMid, hWa, hall a ha]
          exact ih rMid r₂ mMid m₂ (by omega) hallMid hrest
    intro r' m' hconn
    obtain ⟨k, hk⟩ := (nConnected_iff _ _ _ _ _ _).mp hconn
    obtain ⟨hm', hall'⟩ := hprop k r r' m m' rfl
      (fun j hj ↦ floodVals_eq_of_ge_min r hm hj hi) hk
    obtain ⟨j, hj⟩ := r'.adv.nonfailed_nonempty ht m'
    have hv' : v ∈ floodVals r' m' j := by
      rw [hall' j hj]
      exact hv
    exact mem_floodVals_imp_existsInitVal r' m' j hv'

/-- Section 4 Theorem (`sec:floodset`, lines 967–970): under the standing assumption `t < n`,
at any point `(r, m)` in `I_{\exchange^\flood, \Crash_t}`, we have
`(I, r, m) ⊨ ⋁_{v ∈ Values} K_i (C_N (∃ v))` for all `i ∈ N(r, m)` if and only if
`m ≥ min (t + 1) (n - 1)`. -/
theorem flood_ck_iff {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) :
    (∀ i ∈ r.adv.nonfailed m,
      ((Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).or
        (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1)))).Satisfies
          (floodExchange n) DecisionProtocol.noop r m) ↔
      min (t + 1) (n - 1) ≤ m := by
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    obtain ⟨i, hi⟩ := r.adv.nonfailed_nonempty ht m
    have hi_sat := hall i hi
    simp only [Formula.satisfies_or,
      Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hi] at hi_sat
    have hn2 : 2 ≤ n := by omega
    have hother : ∃ j : Fin n, j ≠ i := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i} := fun j _ ↦ Finset.mem_singleton.mpr (hno j)
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      omega
    obtain ⟨j, hji⟩ := hother
    let v_i : Fin 2 := r.initVal i
    let w_i : Fin 2 := flipVal v_i
    have hwne : w_i ≠ v_i := flipVal_ne v_i
    let init' : Fin n → Fin 2 :=
      if w_i ∈ floodVals r m i then Function.update (fun _ ↦ v_i) j w_i else fun _ ↦ v_i
    let r' : RunId n t := ⟨init', Adversary.failureFree n t⟩
    have hi' : i ∈ r'.adv.nonfailed m := by
      rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
      intro k _; exact Adversary.failureFree_deliver n t k i i
    have hinit_i : r'.initVal i = v_i := by
      simp only [r', init']
      split_ifs
      · exact Function.update_of_ne hji.symm w_i (fun _ ↦ v_i)
      · rfl
    have hW_eq : floodVals r' m i = floodVals r m i := by
      by_cases hw : w_i ∈ floodVals r m i
      · have hm1 : 1 ≤ m := by
          cases m with
          | zero =>
            simp only [floodVals_zero, Finset.mem_singleton] at hw
            exact absurd hw hwne
          | succ _ => exact Nat.succ_pos _
        rw [floodVals_failureFree_of_pos init' hm1 i]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha⟩
          rw [← ha]
          simp only [init', hw, ↓reduceIte]
          by_cases haj : a = j
          · subst haj; simp [hw]
          · simp [Function.update_of_ne haj, v_i, initVal_mem_floodVals r m i hi]
        · intro hx
          by_cases hxv : x = v_i
          · refine ⟨i, ?_⟩
            rw [hxv]
            simp only [init', hw, ↓reduceIte, Function.update_of_ne hji.symm]
          · have hxw : x = w_i := eq_flipVal_of_ne hxv
            refine ⟨j, ?_⟩
            simp [init', hw, hxw]
      · have hW_single : floodVals r m i = {v_i} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by
              by_contra hne
              have hxw : x = w_i := eq_flipVal_of_ne hne
              exact hw (hxw ▸ hx),
            fun hx ↦ hx ▸ initVal_mem_floodVals r m i hi⟩
        rw [hW_single]
        cases m with
        | zero => rw [floodVals_zero, hinit_i]
        | succ m' =>
          rw [floodVals_failureFree_of_pos init' (Nat.succ_pos m') i]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, init', hw,
            ↓reduceIte]
          exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨i, h.symm⟩⟩
    have hind : Indist (floodExchange n) DecisionProtocol.noop i r m r' m := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          floodExchange_state_eq r m i hi, floodExchange_state_eq r' m i hi']
      simp [hW_eq, hinit_i, v_i]
    have hconn : NConnected (floodExchange n) DecisionProtocol.noop r m r' m :=
      NConnected.of_step (NStep.mk i hi hind)
    have hno := fip_decision_time (floodExchange n) DecisionProtocol.noop r'
      (Adversary.failureFree_isFailureFree n t) hlt
    simp only [Formula.satisfies_and, Formula.satisfies_not,
      Formula.satisfies_commonKnowledge_existsVal] at hno
    rcases hi_sat with hck0 | hck1
    · exact hno.1 ((commonKnowledge_invariant_nConnected ht hconn).mp hck0)
    · exact hno.2 ((commonKnowledge_invariant_nConnected ht hconn).mp hck1)
  · intro hm i hi
    simp only [Formula.satisfies_or,
      Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hi,
      flood_ck_val_iff_of_ge_min ht r hm hi]
    have hmem := minVal_mem (floodVals_nonempty r m i hi)
    rcases fin2_eq_zero_or_one (minVal (floodVals r m i)) with h0 | h1
    · exact Or.inl (h0 ▸ hmem)
    · exact Or.inr (h1 ▸ hmem)

/-- `P^{\flood+}` implements Program 1 (`\kbp^\opt`) with respect to `\exchange^\flood` in
`Crash_t` when `t < n`. -/
theorem floodPlus_implementsKbpOpt {n t : ℕ} (ht : t < n) :
    ImplementsKbpOpt t (floodExchange n) (floodPlusDecision n t) := by
  rw [implementsKbpOpt_iff]
  intro r m i s hs
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed (floodExchange n) (floodPlusDecision n t) r m i).mp
      (by simp [hs])
  have hst : s = ⟨floodVals r m i, m, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (floodExchange n) (floodExchange_actionIndependent n)
      (floodPlusDecision n t) r m i
    rw [hs, floodExchange_state_eq r m i hi] at heq
    exact Option.some.inj heq
  have hck_iff : ∀ v : Fin 2,
      (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies
        (floodExchange n) (floodPlusDecision n t) r m ↔
      CommonKnowledge (floodExchange n) DecisionProtocol.noop (existsInitVal v) r m := by
    intro v
    rw [Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hi]
    exact commonKnowledge_eq_of_actionIndependent (floodExchange n)
      (floodExchange_actionIndependent n) (floodPlusDecision n t) DecisionProtocol.noop
      (existsInitVal v) r m
  subst hst
  simp only [floodPlusDecision]
  by_cases hm : min (t + 1) (n - 1) ≤ m
  · simp only [hm, ↓reduceIte]
    by_cases h0 : (0 : Fin 2) ∈ floodVals r m i
    · rw [minVal_of_zero_mem h0]
      symm
      apply kbpOptAction_eq_decide_zero
      rw [hck_iff 0, flood_ck_val_iff_of_ge_min ht r hm hi 0]
      exact h0
    · rw [minVal_of_zero_not_mem h0]
      have h1 : (1 : Fin 2) ∈ floodVals r m i := by
        have hmem := minVal_mem (floodVals_nonempty r m i hi)
        rwa [minVal_of_zero_not_mem h0] at hmem
      symm
      apply kbpOptAction_eq_decide_one
      · rw [hck_iff 0, flood_ck_val_iff_of_ge_min ht r hm hi 0]
        exact h0
      · rw [hck_iff 1, flood_ck_val_iff_of_ge_min ht r hm hi 1]
        exact h1
  · simp only [hm, ↓reduceIte]
    have hnot : ¬ (CommonKnowledge (floodExchange n) DecisionProtocol.noop (existsInitVal 0) r m ∨
        CommonKnowledge (floodExchange n) DecisionProtocol.noop (existsInitVal 1) r m) := by
      intro hor
      have hall : ∀ j ∈ r.adv.nonfailed m,
          ((Formula.knows j (Formula.commonKnowledge (Formula.existsVal 0))).or
            (Formula.knows j (Formula.commonKnowledge (Formula.existsVal 1)))).Satisfies
              (floodExchange n) DecisionProtocol.noop r m := by
        intro j hj
        simp only [Formula.satisfies_or,
          Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hj]
        exact hor
      exact hm ((flood_ck_iff ht r m).mp hall)
    symm
    apply kbpOptAction_eq_noop
    · rw [hck_iff 0]; exact fun h ↦ hnot (Or.inl h)
    · rw [hck_iff 1]; exact fun h ↦ hnot (Or.inr h)

/-- `P^{\flood+}` satisfies Self-Agreement. -/
theorem floodPlus_selfAgreement {n t : ℕ} :
    SelfAgreement t (floodExchange n) (floodPlusDecision n t) := by
  rw [selfAgreement_iff]
  intro r m₁ m₂ i v v' hle hdec₁ hdec₂
  obtain ⟨s₁, hs₁, hP₁⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₁
  obtain ⟨s₂, hs₂, hP₂⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₂
  have hi₁ : i ∈ r.adv.nonfailed m₁ :=
    (runState_ne_none_iff_mem_nonfailed (floodExchange n) (floodPlusDecision n t) r m₁ i).mp
      (by simp [hs₁])
  have hi₂ : i ∈ r.adv.nonfailed m₂ :=
    (runState_ne_none_iff_mem_nonfailed (floodExchange n) (floodPlusDecision n t) r m₂ i).mp
      (by simp [hs₂])
  have hst₁ : s₁ = ⟨floodVals r m₁ i, m₁, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (floodExchange n) (floodExchange_actionIndependent n)
      (floodPlusDecision n t) r m₁ i
    rw [hs₁, floodExchange_state_eq r m₁ i hi₁] at heq
    exact Option.some.inj heq
  have hst₂ : s₂ = ⟨floodVals r m₂ i, m₂, r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (floodExchange n) (floodExchange_actionIndependent n)
      (floodPlusDecision n t) r m₂ i
    rw [hs₂, floodExchange_state_eq r m₂ i hi₂] at heq
    exact Option.some.inj heq
  subst hst₁; subst hst₂
  simp only [floodPlusDecision] at hP₁ hP₂
  split_ifs at hP₁ with hm₁
  split_ifs at hP₂ with hm₂
  have hv : v = minVal (floodVals r m₁ i) := (Action.decide.inj hP₁).symm
  have hv' : v' = minVal (floodVals r m₂ i) := (Action.decide.inj hP₂).symm
  have heq_m₁ : ∀ a ∈ r.adv.nonfailed m₁, ∀ b ∈ r.adv.nonfailed m₁,
      floodVals r m₁ a = floodVals r m₁ b :=
    fun a ha b hb ↦ floodVals_eq_of_ge_min r hm₁ ha hb
  have hstab := lynch_lem2_stable r m₁ heq_m₁ m₂ hle i hi₂
  rw [hv, hv', hstab]

/-- `P^{\flood+}` satisfies Termination: every agent decides or crashes by round
`min (t + 1) (n - 1)`. -/
theorem floodPlus_termination {n t : ℕ} :
    Termination t (floodExchange n) (floodPlusDecision n t) := by
  rw [termination_iff]
  intro r i
  refine ⟨min (t + 1) (n - 1), ?_⟩
  by_cases hi : i ∈ r.adv.nonfailed (min (t + 1) (n - 1))
  · right
    have hs : runState (floodExchange n) (floodPlusDecision n t) r (min (t + 1) (n - 1)) i =
        some ⟨floodVals r (min (t + 1) (n - 1)) i, min (t + 1) (n - 1), r.initVal i⟩ := by
      rw [runState_eq_exchangeState _ (floodExchange_actionIndependent n),
          floodExchange_state_eq r _ i hi]
    refine ⟨minVal (floodVals r (min (t + 1) (n - 1)) i), (isDeciding_iff _ _ _ _ _ _).mpr
      ⟨_, hs, ?_⟩⟩
    simp [floodPlusDecision]
  · exact Or.inl hi

/-- Section 4 Optimality Corollary (`sec:floodset`, lines 973–975): under `t < n`, `P^{\flood+}`
is an optimum SBA protocol with respect to `\exchange^\flood` in `Crash_t`. -/
theorem floodPlus_isOptimumSBA {n t : ℕ} (ht : t < n) :
    IsOptimumSBA t (floodExchange n) (floodPlusDecision n t) :=
  isOptimumSBA_of_implementsKbpOpt
    (isSBA_of_implementsKbpOpt (floodPlus_implementsKbpOpt ht) floodPlus_selfAgreement)
    (floodPlus_implementsKbpOpt ht)
    (floodExchange_actionIndependent n)

/-- Boundary note for Section 4 (line 897): if `t = n` were permitted (here `n = t = 3`),
all agents may crash in round `1`, leaving `N(r, 1) = ∅`; then the universal quantification
over `i ∈ N(r, 1)` in the FloodSet theorem holds vacuously at `m = 1 < min (3 + 1) (3 - 1) = 2`.
Hence Section 2's standing assumption `t < n` (lines 343, 446) is necessary. -/
theorem flood_ck_vacuous_at_t_eq_n :
    ∃ (r : RunId 3 3) (m : ℕ),
      (∀ i ∈ r.adv.nonfailed m,
        ((Formula.knows i (Formula.commonKnowledge (Formula.existsVal 0))).or
          (Formula.knows i (Formula.commonKnowledge (Formula.existsVal 1)))).Satisfies
            (floodExchange 3) DecisionProtocol.noop r m) ∧
      ¬ (min (3 + 1) (3 - 1) ≤ m) := by
  let F : Adversary 3 3 :=
    { deliver := fun _ _ _ ↦ false
      crash_of_drop := fun _ _ _ _ ↦ rfl
      stay_crashed := fun _ _ _ _ _ _ ↦ rfl
      card_faulty_le := fun S _ ↦ by
        have := Finset.card_le_univ S
        simpa using this }
  refine ⟨⟨fun _ ↦ 0, F⟩, 1, ?_, by decide⟩
  intro i hi
  rw [Adversary.mem_nonfailed] at hi
  simp [F] at hi

end

end Papers.arxiv_2511_22380
