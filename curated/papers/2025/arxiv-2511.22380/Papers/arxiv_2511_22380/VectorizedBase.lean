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
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2511_22380.Framework
public import Papers.arxiv_2511_22380.Optimality
public import Papers.arxiv_2511_22380.FloodSet
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Vectorized FloodSet: Information Exchange, Chain Bound, and Relay Adversaries

This module formalizes the foundational machinery for Section 6 (`sec:raynal`, lines 1093–1197)
of Alpturer, van der Meyden, Ruj, and Wong, *Optimality of Simultaneous Consensus with Limited
Information Exchange (Extended Abstract)* (`arXiv:2511.22380`), proved unconditionally under
standard Lean axioms.

## Main definitions

- `VecState`, `vecExchange` (`\exchange^R`), `vecKnown`, `vecNewAgents`, `vecVals`, and `beta`
  (`\beta_i(r, m)`, the number of `\bot` entries in `V_i(r, m)`).
- `relayAdv`: canonical relay adversary for indistinguishability chains in Vectorized FloodSet.

## Main results

- `vecExchange_state_eq`: exact characterization of local states in `\exchange^R`.
- `chain_bound_of_known_not_known` and `vecKnown_eq_of_cond`: chain-bound lemma and uniformity of
  `vecKnown` whenever `m ≥ 1` and `m + max 1 (beta_i(r, m)) > min (t + 1) (n - 1)`.
- `vec_ck_val_iff_of_cond`: per-value common-knowledge characterization under the stopping
  condition.
- `relayAdv_state`: exact evolution of `(vecKnown, vecNewAgents)` under `relayAdv`.
-/

namespace Papers.arxiv_2511_22380

public section

/-! ### Vectorized FloodSet Information Exchange (`\exchange^R`) -/

/-- Nonfailed local state `⟨V_i, New_i, m⟩` in Vectorized FloodSet (`sec:raynal`, L1115–1130). -/
@[ext]
structure VecState (n : ℕ) : Type where
  /-- Agent-indexed array `V_i` of known initial values (`none` represents `\bot`). -/
  vals : Fin n → Option (Fin 2)
  /-- Set `New_i` of `(v, k)` pairs newly received during the latest round. -/
  newInfo : Finset (Fin 2 × Fin n)
  /-- Current round number `m`. -/
  time : ℕ
  deriving DecidableEq

/-- Value learned for agent `k` from received `New_j` sets (`j ≠ i`) during a round. -/
def vecRecvVal {n : ℕ} (i : Fin n)
    (recv : Fin n → Option (Finset (Fin 2 × Fin n))) (k : Fin n) : Option (Fin 2) :=
  if ∃ j : Fin n, j ≠ i ∧ ((0 : Fin 2), k) ∈ (recv j).getD ∅ then some 0
  else if ∃ j : Fin n, j ≠ i ∧ ((1 : Fin 2), k) ∈ (recv j).getD ∅ then some 1
  else none

/-- Number of unknown (`none`) entries in a state vector `V : Fin n → Option (Fin 2)`. -/
def vecMissing {n : ℕ} (V : Fin n → Option (Fin 2)) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ V k = none).card

/-- Decision value extracted from a vector `V`: `0` if some entry is `some 0`, else `1`
(Program 6, lines 1167–1168). -/
def vecMinVal {n : ℕ} (V : Fin n → Option (Fin 2)) : Fin 2 :=
  if ∃ k : Fin n, V k = some 0 then 0 else 1

/-- `vecMinVal V = 0` whenever `0` appears in `V`. -/
theorem vecMinVal_of_zero_mem {n : ℕ} {V : Fin n → Option (Fin 2)} (h : ∃ k : Fin n, V k = some 0) :
    vecMinVal V = 0 := by
  simp [vecMinVal, h]

/-- `vecMinVal V = 1` whenever `0` does not appear in `V`. -/
theorem vecMinVal_of_zero_not_mem {n : ℕ} {V : Fin n → Option (Fin 2)}
    (h : ¬ ∃ k : Fin n, V k = some 0) :
    vecMinVal V = 1 := by
  simp [vecMinVal, h]

/-- The Vectorized FloodSet information-exchange protocol `\exchange^R`
(`sec:raynal`, Program 6, lines 1138–1166). -/
def vecExchange (n : ℕ) :
    Exchange n (fun _ ↦ VecState n) (fun _ ↦ Finset (Fin 2 × Fin n)) :=
  fun i ↦
    { init := fun v ↦ ⟨fun k ↦ if k = i then some v else none, {(v, i)}, 0⟩
      init_injective := fun v₁ v₂ h ↦ by
        have hvals := congrArg (fun s : VecState n ↦ s.vals i) h
        simpa using hvals
      time := VecState.time
      time_init := fun _ ↦ rfl
      send := fun s _ j ↦ if j ≠ i ∧ s.newInfo.Nonempty then some s.newInfo else none
      update := fun s _ recv ↦
        ⟨fun k ↦ match s.vals k with
            | some v => some v
            | none => vecRecvVal i recv k,
         Finset.univ.filter fun p : Fin 2 × Fin n ↦
           s.vals p.2 = none ∧ vecRecvVal i recv p.2 = some p.1,
         s.time + 1⟩
      time_update := fun _ _ _ ↦ rfl }

/-- Initial state in `vecExchange`. -/
@[simp]
theorem vecExchange_init (n : ℕ) (i : Fin n) (v : Fin 2) :
    (vecExchange n i).init v = ⟨fun k ↦ if k = i then some v else none, {(v, i)}, 0⟩ := by rfl

/-- Sent message in `vecExchange`. -/
@[simp]
theorem vecExchange_send (n : ℕ) (i : Fin n) (s : VecState n) (a : Action) (j : Fin n) :
    (vecExchange n i).send s a j =
      if j ≠ i ∧ s.newInfo.Nonempty then some s.newInfo else none := by rfl

/-- State update in `vecExchange`. -/
@[simp]
theorem vecExchange_update (n : ℕ) (i : Fin n) (s : VecState n) (a : Action)
    (recv : Fin n → Option (Finset (Fin 2 × Fin n))) :
    (vecExchange n i).update s a recv =
      ⟨fun k ↦ match s.vals k with
          | some v => some v
          | none => vecRecvVal i recv k,
       Finset.univ.filter fun p : Fin 2 × Fin n ↦
         s.vals p.2 = none ∧ vecRecvVal i recv p.2 = some p.1,
       s.time + 1⟩ := by rfl

/-- `vecExchange` does not transmit information about actions. -/
theorem vecExchange_actionIndependent (n : ℕ) : (vecExchange n).ActionIndependent := by
  rw [Exchange.actionIndependent_iff]
  intro _ _ _ _
  exact ⟨rfl, fun _ ↦ rfl⟩

/-! ### Adversary-Only Knowledge Sets `vecKnown` and `vecNewAgents` -/

/-- Pair `(vecKnown F m i, vecNewAgents F m i)` computed purely from adversary `F`:
`vecKnown F m i` is the set of agents whose initial value reaches `i` by time `m`, and
`vecNewAgents F m i` is the subset first learned in round `m`. -/
def vecSets {n t : ℕ} (F : Adversary n t) : ℕ → Fin n → Finset (Fin n) × Finset (Fin n)
  | 0, i => ({i}, {i})
  | m + 1, i =>
    let prev := vecSets F m i
    let recv := (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ F.deliver m j i = true).biUnion
      fun j ↦ (vecSets F m j).2
    (prev.1 ∪ recv, recv \ prev.1)

/-- Set of agents `k` whose initial value agent `i` knows by time `m` under adversary `F`. -/
def vecKnown {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) : Finset (Fin n) :=
  (vecSets F m i).1

/-- Set of agents `k` whose initial value agent `i` newly learns in round `m` under `F`. -/
def vecNewAgents {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) : Finset (Fin n) :=
  (vecSets F m i).2

/-- Set of agents `k` whose initial value is sent to `i` during round `m + 1`. -/
def vecRecvAgents {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ F.deliver m j i = true).biUnion
    fun j ↦ vecNewAgents F m j

/-- Membership characterization of `vecRecvAgents`. -/
theorem mem_vecRecvAgents {n t : ℕ} (F : Adversary n t) (m : ℕ) (i k : Fin n) :
    k ∈ vecRecvAgents F m i ↔
      ∃ j : Fin n, j ≠ i ∧ F.deliver m j i = true ∧ k ∈ vecNewAgents F m j := by
  change k ∈ (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ F.deliver m j i = true).biUnion
    (fun j ↦ vecNewAgents F m j) ↔ _
  simp [Finset.mem_biUnion, and_assoc]

/-- At time `0`, `vecKnown F 0 i = {i}`. -/
@[simp]
theorem vecKnown_zero {n t : ℕ} (F : Adversary n t) (i : Fin n) :
    vecKnown F 0 i = {i} := by rfl

/-- At time `0`, `vecNewAgents F 0 i = {i}`. -/
@[simp]
theorem vecNewAgents_zero {n t : ℕ} (F : Adversary n t) (i : Fin n) :
    vecNewAgents F 0 i = {i} := by rfl

/-- Step equation for `vecKnown`. -/
theorem vecKnown_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    vecKnown F (m + 1) i = vecKnown F m i ∪ vecRecvAgents F m i := by rfl

/-- Step equation for `vecNewAgents`. -/
theorem vecNewAgents_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    vecNewAgents F (m + 1) i = vecRecvAgents F m i \ vecKnown F m i := by rfl

/-- `vecKnown F m i` is monotonically increasing in `m`. -/
theorem vecKnown_mono {n t : ℕ} (F : Adversary n t) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : Fin n) :
    vecKnown F m₁ i ⊆ vecKnown F m₂ i := by
  induction hle with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [vecKnown_succ F]
    exact Finset.Subset.trans ih Finset.subset_union_left

/-- Every agent always knows its own initial value. -/
theorem self_mem_vecKnown {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    i ∈ vecKnown F m i :=
  vecKnown_mono F (Nat.zero_le m) i (by simp)

/-- Newly learned agents at time `m` belong to `vecKnown F m i`. -/
theorem vecNewAgents_subset_vecKnown {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    vecNewAgents F m i ⊆ vecKnown F m i := by
  cases m with
  | zero => exact Finset.Subset.rfl
  | succ m =>
    rw [vecNewAgents_succ F, vecKnown_succ F]
    exact Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_right

/-- Every agent in `vecKnown F m i` was newly learned at some time `s ≤ m`. -/
theorem exists_vecNewAgents_of_mem_vecKnown {n t : ℕ} (F : Adversary n t) {m : ℕ} {i k : Fin n}
    (hk : k ∈ vecKnown F m i) : ∃ s ≤ m, k ∈ vecNewAgents F s i := by
  induction m with
  | zero => exact ⟨0, le_refl 0, hk⟩
  | succ m ih =>
    rw [vecKnown_succ, Finset.mem_union] at hk
    by_cases hprev : k ∈ vecKnown F m i
    · obtain ⟨s, hsm, hs⟩ := ih hprev
      exact ⟨s, Nat.le_succ_of_le hsm, hs⟩
    · rcases hk with h1 | h2
      · exact absurd h1 hprev
      · exact ⟨m + 1, le_refl _, by rw [vecNewAgents_succ, Finset.mem_sdiff]; exact ⟨h2, hprev⟩⟩

/-- Vector `V_i(r, m)` of agent `i` at `(r, m)` in Vectorized FloodSet. -/
def vecVals {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n) : Fin n → Option (Fin 2) :=
  fun k ↦ if k ∈ vecKnown r.adv m i then some (r.initVal k) else none

/-- Entrywise evaluation of `vecVals r m i`. -/
theorem vecVals_apply {n t : ℕ} (r : RunId n t) (m : ℕ) (i k : Fin n) :
    vecVals r m i k = if k ∈ vecKnown r.adv m i then some (r.initVal k) else none := by rfl

/-- Number `\beta_i(r, m)` of `\bot` (`none`) entries in `V_i(r, m)` (`sec:raynal`, L1174). -/
def beta {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) : ℕ :=
  (Finset.univ \ vecKnown F m i).card

/-- Characterization of `beta F m i` as the cardinality of `Finset.univ \ vecKnown F m i`. -/
theorem beta_eq_card_sdiff {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    beta F m i = (Finset.univ \ vecKnown F m i).card := by rfl

/-- `beta r.adv m i` equals `vecMissing (vecVals r m i)`. -/
theorem beta_eq_vecMissing {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n) :
    beta r.adv m i = vecMissing (vecVals r m i) := by
  rw [beta_eq_card_sdiff r.adv m i]
  unfold vecMissing vecVals
  congr 1
  ext k
  simp

/-- If `F.deliver m k i = true`, then `k` is nonfailed at time `m`. -/
theorem vec_mem_nonfailed_of_deliver_true {n t : ℕ} {F : Adversary n t} {m : ℕ} {k i : Fin n}
    (hki : F.deliver m k i = true) : k ∈ F.nonfailed m := by
  rw [F.mem_nonfailed]
  by_contra hne
  have hdrop := F.deliver_eq_false_of_isAlive_false (j := i) (Bool.eq_false_iff.mpr hne)
  simp [hdrop] at hki

/-- Exact state characterization of `vecExchange` at every nonfailed point `(r, m)`:
`V_i(r, m) = vecVals r m i` and `New_i(r, m) = (vecNewAgents r.adv m i).image (r.initVal ·, ·)`. -/
theorem vecExchange_state_eq {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed m) :
    exchangeState (vecExchange n) r m i =
      some ⟨vecVals r m i,
            (vecNewAgents r.adv m i).image (fun k ↦ (r.initVal k, k)),
            m⟩ := by
  induction m generalizing i with
  | zero =>
    rw [exchangeState_eq_runState, runState_zero, vecExchange_init]
    congr 1; congr 1
    funext k
    by_cases hki : k = i <;> simp [vecVals, hki]
  | succ m ih =>
    have hi_m : i ∈ r.adv.nonfailed m := r.adv.nonfailed_anti (Nat.le_succ m) hi
    have hdel_ii : r.adv.deliver m i i = true := by
      have := (r.adv.mem_nonfailed (m + 1) i).mp hi
      rwa [r.adv.isAlive_succ] at this
    have hprev := ih i hi_m
    rw [exchangeState_eq_runState] at hprev ⊢
    rw [runState_succ, hprev]
    simp only [hdel_ii, Bool.true_eq_false, ↓reduceIte, vecExchange_update]
    set recv : Fin n → Option (Finset (Fin 2 × Fin n)) := fun j ↦
      if r.adv.deliver m j i = true then
        match runState (vecExchange n) DecisionProtocol.noop r m j with
        | none => none
        | some sj =>
          (vecExchange n j).send sj (DecisionProtocol.noop (State := fun _ ↦ VecState n) j sj) i
      else none
    have hmem_recv : ∀ (j : Fin n) (v : Fin 2) (k : Fin n),
        (v, k) ∈ (recv j).getD ∅ ↔
          j ≠ i ∧ r.adv.deliver m j i = true ∧ k ∈ vecNewAgents r.adv m j ∧ v = r.initVal k := by
      intro j v k
      simp only [recv]
      by_cases hdel : r.adv.deliver m j i = true
      · simp only [hdel, ↓reduceIte]
        have hst_j := ih j (vec_mem_nonfailed_of_deliver_true hdel)
        rw [exchangeState_eq_runState] at hst_j
        rw [hst_j]
        simp only [vecExchange_send]
        by_cases hij : j ≠ i
        · have hji : i ≠ j := hij.symm
          by_cases hne : ((vecNewAgents r.adv m j).image fun k ↦ (r.initVal k, k)).Nonempty
          · split_ifs with hif
            · simp only [Option.getD_some, Finset.mem_image, Prod.mk.injEq, true_and]
              exact ⟨fun ⟨x, hx, hvx, hxk⟩ ↦ ⟨hij, hxk ▸ hx, hxk ▸ hvx.symm⟩,
                     fun ⟨_, hk, hv⟩ ↦ ⟨k, hk, hv.symm, rfl⟩⟩
            · exact absurd ⟨hji, hne⟩ hif
          · have hempty : vecNewAgents r.adv m j = ∅ := by
              by_contra hne'
              exact hne (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hne') _)
            simp [hji, hempty]
        · have hji : ¬ i ≠ j := fun h ↦ hij h.symm
          simp [hij, hji]
      · simp [hdel]
    have hrecvVal : ∀ k : Fin n,
        vecRecvVal i recv k =
          if k ∈ vecRecvAgents r.adv m i then some (r.initVal k) else none := by
      intro k
      unfold vecRecvVal
      by_cases hk : k ∈ vecRecvAgents r.adv m i
      · simp only [hk, ↓reduceIte]
        rw [vecRecvAgents, Finset.mem_biUnion] at hk
        obtain ⟨j, hjf, hkj⟩ := hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjf
        rcases fin2_eq_zero_or_one (r.initVal k) with h0 | h1
        · have hex0 : ∃ j', j' ≠ i ∧ ((0 : Fin 2), k) ∈ (recv j').getD ∅ :=
            ⟨j, hjf.1, (hmem_recv j 0 k).mpr ⟨hjf.1, hjf.2, hkj, h0.symm⟩⟩
          simp [hex0, h0]
        · have hno0 : ¬ ∃ j', j' ≠ i ∧ ((0 : Fin 2), k) ∈ (recv j').getD ∅ := by
            rintro ⟨j', _, hmem⟩
            have hv := ((hmem_recv j' 0 k).mp hmem).2.2.2
            rw [h1] at hv
            exact absurd hv (by decide)
          have hex1 : ∃ j', j' ≠ i ∧ ((1 : Fin 2), k) ∈ (recv j').getD ∅ :=
            ⟨j, hjf.1, (hmem_recv j 1 k).mpr ⟨hjf.1, hjf.2, hkj, h1.symm⟩⟩
          simp [hno0, hex1, h1]
      · simp only [hk, ↓reduceIte]
        have hno : ∀ v : Fin 2, ¬ ∃ j', j' ≠ i ∧ (v, k) ∈ (recv j').getD ∅ := by
          intro v ⟨j', _, hmem⟩
          obtain ⟨hj'i, hdel, hkj', _⟩ := (hmem_recv j' v k).mp hmem
          exact hk (by
            rw [vecRecvAgents, Finset.mem_biUnion]
            exact ⟨j', by simp [hj'i, hdel], hkj'⟩)
        simp [hno 0, hno 1]
    have hrecvVal_eq : ∀ (f : Fin n → Option (Finset (Fin 2 × Fin n))),
        (∀ j, f j = recv j) → ∀ k : Fin n,
          vecRecvVal i f k = if k ∈ vecRecvAgents r.adv m i then some (r.initVal k) else none := by
      intro f hf k
      rw [show f = recv from funext hf]
      exact hrecvVal k
    congr 1; congr 1
    · funext k
      rw [hrecvVal_eq _ (fun j ↦ by
        simp only [recv]; split_ifs
        · cases runState (vecExchange n) DecisionProtocol.noop r m j <;> rfl
        · rfl) k]
      unfold vecVals
      simp only [vecKnown_succ, Finset.mem_union]
      by_cases h1 : k ∈ vecKnown r.adv m i
      · simp [h1]
      · by_cases h2 : k ∈ vecRecvAgents r.adv m i <;> simp [h1, h2]
    · ext ⟨v, k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      rw [hrecvVal_eq _ (fun j ↦ by
        simp only [recv]; split_ifs
        · cases runState (vecExchange n) DecisionProtocol.noop r m j <;> rfl
        · rfl) k, vecNewAgents_succ]
      unfold vecVals
      constructor
      · rintro ⟨hnone, hsome⟩
        have hk_not : k ∉ vecKnown r.adv m i := by
          intro hmem; simp [hmem] at hnone
        by_cases hkr : k ∈ vecRecvAgents r.adv m i
        · simp only [hkr, ↓reduceIte, Option.some.injEq] at hsome
          exact ⟨k, Finset.mem_sdiff.mpr ⟨hkr, hk_not⟩, hsome, rfl⟩
        · simp [hkr] at hsome
      · rintro ⟨a, ha, hv, rfl⟩
        rw [Finset.mem_sdiff] at ha
        simp [ha.1, ha.2, hv]

/-! ### Backward Direction: Chain-Bound Lemma and Common-Knowledge Uniformity -/

/-- If agent `i` does not know `k` at time `m ≥ 1`, then `k` crashed in round 1. -/
theorem mem_crashedBy_one_of_not_mem_vecKnown {n t : ℕ} (F : Adversary n t) {m : ℕ} (hm : 1 ≤ m)
    {i k : Fin n} (hk : k ∉ vecKnown F m i) :
    k ∈ F.crashedBy 1 := by
  have hki : k ≠ i := fun heq ↦ hk (heq ▸ self_mem_vecKnown F m i)
  have hnot1 : k ∉ vecKnown F 1 i := fun h ↦ hk (vecKnown_mono F hm i h)
  have hdrop : F.deliver 0 k i = false := by
    by_contra hne
    have htrue : F.deliver 0 k i = true := Bool.eq_true_of_not_eq_false hne
    apply hnot1
    rw [vecKnown_succ, Finset.mem_union]
    right
    rw [vecRecvAgents, Finset.mem_biUnion]
    exact ⟨k, by simp [hki, htrue], by simp⟩
  rw [F.mem_crashedBy, F.isAlive_succ]
  exact F.crash_of_drop 0 k i hdrop

/-- If `x ∈ F.nonfailed s` (`1 ≤ s < m`) newly learns `k` at time `s`, while `i ∈ F.nonfailed m`
still does not know `k` at time `m`, then `x` crashes at round `s + 1`. -/
theorem crashed_next_of_vecNewAgents_not_known {n t : ℕ} (F : Adversary n t) {m s : ℕ}
    (hs : s < m) {i x k : Fin n} (hk_not : k ∉ vecKnown F m i)
    (hx_new : k ∈ vecNewAgents F s x) :
    F.isAlive (s + 1) x = false := by
  have hxi : x ≠ i := fun heq ↦
    hk_not (vecKnown_mono F (Nat.le_of_lt hs) i (heq ▸ vecNewAgents_subset_vecKnown F s x hx_new))
  by_contra hne
  have halive : F.isAlive (s + 1) x = true := Bool.eq_true_of_not_eq_false hne
  have hdel : F.deliver s x i = true := F.deliver_eq_true_of_isAlive_succ halive
  apply hk_not
  apply vecKnown_mono F hs i
  rw [vecKnown_succ, Finset.mem_union]
  right
  rw [vecRecvAgents, Finset.mem_biUnion]
  exact ⟨x, by simp [hxi, hdel], hx_new⟩

/-- Tracing a newly learned agent `k` backwards from time `s` yields a sender at every earlier
round `r ≤ s`. -/
theorem vec_exists_sender_chain {n t : ℕ} (F : Adversary n t) {k : Fin n} :
    ∀ (s : ℕ) (x : Fin n), k ∈ vecNewAgents F s x →
      ∀ r ≤ s, ∃ y : Fin n, (r < s → y ∈ F.nonfailed r) ∧ k ∈ vecNewAgents F r y := by
  intro s
  induction s with
  | zero =>
    intro x hx r hr
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨x, fun h ↦ absurd h (Nat.lt_irrefl 0), hx⟩
  | succ s ih =>
    intro x hx r hr
    by_cases hrs : r = s + 1
    · subst hrs
      exact ⟨x, fun h ↦ absurd h (Nat.lt_irrefl _), hx⟩
    · have hrs' : r ≤ s := by omega
      rw [vecNewAgents_succ, Finset.mem_sdiff, vecRecvAgents, Finset.mem_biUnion] at hx
      obtain ⟨⟨z, hzf, hkz⟩, _⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzf
      have hz_nf : z ∈ F.nonfailed s := vec_mem_nonfailed_of_deliver_true hzf.2
      by_cases hr_eq : r = s
      · subst hr_eq
        exact ⟨z, fun _ ↦ hz_nf, hkz⟩
      · obtain ⟨y, hy_nf, hky⟩ := ih z hkz r hrs'
        exact ⟨y, fun _ ↦ hy_nf (by omega), hky⟩

/-- **Chain-bound lemma**: if `i, j ∈ F.nonfailed m` (`m ≥ 1`) and `j` knows some agent `k` that
`i` does not know at time `m`, then `m + beta F m i ≤ min (t + 1) (n - 1)` (and `1 ≤ beta F m i`).
-/
theorem chain_bound_of_known_not_known {n t : ℕ} (F : Adversary n t) {m : ℕ} (hm : 1 ≤ m)
    {i j k : Fin n} (hi : i ∈ F.nonfailed m) (hj : j ∈ F.nonfailed m)
    (hkj : k ∈ vecKnown F m j) (hki : k ∉ vecKnown F m i) :
    1 ≤ beta F m i ∧ m + beta F m i ≤ min (t + 1) (n - 1) := by
  have hij : i ≠ j := fun heq ↦ hki (heq ▸ hkj)
  let A : Finset (Fin n) := Finset.univ \ vecKnown F m i
  have hAcard : A.card = beta F m i := rfl
  have hkA : k ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hki⟩
  have hbeta1 : 1 ≤ beta F m i := by
    rw [← hAcard]
    exact Finset.card_pos.mpr ⟨k, hkA⟩
  -- `j` must have first learned `k` at exact round `m`
  obtain ⟨s₀, hs₀m, hkj_new⟩ := exists_vecNewAgents_of_mem_vecKnown F hkj
  have hs₀_eq : s₀ = m := by
    by_contra hne
    have hlt : s₀ < m := by omega
    have hdead := crashed_next_of_vecNewAgents_not_known F hlt hki hkj_new
    have halive : F.isAlive (s₀ + 1) j = true :=
      (F.mem_nonfailed (s₀ + 1) j).mp (F.nonfailed_anti hlt hj)
    rw [hdead] at halive
    cases halive
  rw [hs₀_eq] at hkj_new
  -- Trace `m - 1` distinct relays `relay r` (`r : Fin (m - 1)`) at rounds `r + 1`
  have hchain : ∀ r : Fin (m - 1),
      ∃ y : Fin n, y ∈ F.nonfailed (r.val + 1) ∧ F.isAlive (r.val + 2) y = false := by
    intro r
    obtain ⟨y, hy_nf, hky⟩ := vec_exists_sender_chain F m j hkj_new (r.val + 1) (by omega)
    exact ⟨y, hy_nf (by omega), crashed_next_of_vecNewAgents_not_known F (by omega) hki hky⟩
  choose relay hrelay_nf hrelay_dead using hchain
  have hrelay_inj : Function.Injective relay := by
    intro r₁ r₂ heq
    by_contra hne
    have hlt_or : r₁.val < r₂.val ∨ r₂.val < r₁.val := by omega
    rcases hlt_or with hlt | hlt
    · have hal : F.isAlive (r₁.val + 2) (relay r₁) = true := by
        rw [heq]
        exact (F.mem_nonfailed (r₁.val + 2) (relay r₂)).mp
          (F.nonfailed_anti (by omega : r₁.val + 2 ≤ r₂.val + 1) (hrelay_nf r₂))
      rw [hrelay_dead r₁] at hal; cases hal
    · have hal : F.isAlive (r₂.val + 2) (relay r₂) = true := by
        rw [← heq]
        exact (F.mem_nonfailed (r₂.val + 2) (relay r₁)).mp
          (F.nonfailed_anti (by omega : r₂.val + 2 ≤ r₁.val + 1) (hrelay_nf r₁))
      rw [hrelay_dead r₂] at hal; cases hal
  let R : Finset (Fin n) := Finset.univ.image relay
  have hRcard : R.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hrelay_inj, Finset.card_univ, Fintype.card_fin]
  have hA_cr1 : A ⊆ F.crashedBy 1 := fun a ha ↦
    mem_crashedBy_one_of_not_mem_vecKnown F hm (Finset.mem_sdiff.mp ha).2
  have hdisj_AR : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro a haA haR
    rw [Finset.mem_image] at haR
    obtain ⟨r, _, rfl⟩ := haR
    have hdead1 : F.isAlive 1 (relay r) = false := (F.mem_crashedBy 1 _).mp (hA_cr1 haA)
    have hal1 : F.isAlive 1 (relay r) = true :=
      (F.mem_nonfailed 1 _).mp (F.nonfailed_anti (by omega : 1 ≤ r.val + 1) (hrelay_nf r))
    rw [hdead1] at hal1; cases hal1
  have hAR_sub : A ∪ R ⊆ F.crashedBy m := by
    intro a ha
    rw [Finset.mem_union] at ha
    rcases ha with haA | haR
    · exact F.crashedBy_mono hm (hA_cr1 haA)
    · rw [Finset.mem_image] at haR
      obtain ⟨r, _, rfl⟩ := haR
      exact F.crashedBy_mono (by omega : r.val + 2 ≤ m)
        ((F.mem_crashedBy (r.val + 2) _).mpr (hrelay_dead r))
  have hcard_t : beta F m i + (m - 1) ≤ t := by
    have h1 := Finset.card_le_card hAR_sub
    rw [Finset.card_union_of_disjoint hdisj_AR, hAcard, hRcard] at h1
    exact le_trans h1 (F.card_crashedBy_le m)
  have hcard_n : beta F m i + (m - 1) + 2 ≤ n := by
    have h1 := Finset.card_le_card hAR_sub
    rw [Finset.card_union_of_disjoint hdisj_AR, hAcard, hRcard] at h1
    have hnf2 : 2 ≤ (F.nonfailed m).card := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ F.nonfailed m := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hij] at hc
    have hsum := F.card_nonfailed_add_card_crashedBy m
    omega
  exact ⟨hbeta1, by omega⟩

/-- Whenever `m ≥ 1` and `m + max 1 (beta F m i) > min (t + 1) (n - 1)`, all nonfailed agents at
time `m` have identical `vecKnown` sets (hence identical `V` arrays and identical `beta`). -/
theorem vecKnown_eq_of_cond {n t : ℕ} (F : Adversary n t) {m : ℕ} (hm : 1 ≤ m) {i : Fin n}
    (hi : i ∈ F.nonfailed m) (hcond : min (t + 1) (n - 1) < m + max 1 (beta F m i)) :
    ∀ j ∈ F.nonfailed m, vecKnown F m j = vecKnown F m i := by
  intro j hj
  have hsub_ji : vecKnown F m j ⊆ vecKnown F m i := by
    intro k hkj
    by_contra hki
    have ⟨hb1, hle⟩ := chain_bound_of_known_not_known F hm hi hj hkj hki
    omega
  have hbeta_le : beta F m i ≤ beta F m j := by
    unfold beta
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub_ji)
  have hsub_ij : vecKnown F m i ⊆ vecKnown F m j := by
    intro k hki
    by_contra hkj
    have ⟨hb1, hle⟩ := chain_bound_of_known_not_known F hm hj hi hki hkj
    omega
  exact Finset.Subset.antisymm hsub_ji hsub_ij

/-- Once all nonfailed agents at time `m₁` have equal `vecKnown` sets, `vecKnown` never changes at
any later time `m₂ ≥ m₁`. -/
theorem vecKnown_stable {n t : ℕ} (F : Adversary n t) (m₁ : ℕ)
    (heq : ∀ a ∈ F.nonfailed m₁, ∀ b ∈ F.nonfailed m₁, vecKnown F m₁ a = vecKnown F m₁ b) :
    ∀ m₂, m₁ ≤ m₂ → ∀ i ∈ F.nonfailed m₂, vecKnown F m₂ i = vecKnown F m₁ i := by
  intro m₂ hle
  induction hle with
  | refl => intro _ _; rfl
  | @step k hk ih =>
    intro i hi
    have hi_k : i ∈ F.nonfailed k := F.nonfailed_anti (Nat.le_succ k) hi
    have hi_m₁ : i ∈ F.nonfailed m₁ := F.nonfailed_anti hk hi_k
    rw [vecKnown_succ]
    have hsub : vecRecvAgents F k i ⊆ vecKnown F k i := by
      intro x hx
      rw [vecRecvAgents, Finset.mem_biUnion] at hx
      obtain ⟨j, hjf, hxj⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjf
      have hj_k : j ∈ F.nonfailed k := vec_mem_nonfailed_of_deliver_true hjf.2
      have hj_m₁ : j ∈ F.nonfailed m₁ := F.nonfailed_anti hk hj_k
      have hxk : x ∈ vecKnown F k j := vecNewAgents_subset_vecKnown F k j hxj
      rw [ih j hj_k, heq j hj_m₁ i hi_m₁, ← ih i hi_k] at hxk
      exact hxk
    rw [Finset.union_eq_left.mpr hsub, ih i hi_k]

/-- Per-value common-knowledge characterization for `vecExchange` whenever the early-stopping
condition holds (`n = 1` or `1 ≤ m ∧ min (t + 1) (n - 1) < m + max 1 (beta r.adv m i)`). -/
theorem vec_ck_val_iff_of_cond {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m)
    (hcond : n = 1 ∨ (1 ≤ m ∧ min (t + 1) (n - 1) < m + max 1 (beta r.adv m i))) (v : Fin 2) :
    CommonKnowledge (vecExchange n) DecisionProtocol.noop (existsInitVal v) r m ↔
      ∃ k : Fin n, vecVals r m i k = some v := by
  constructor
  · intro hck
    by_contra hnot
    push Not at hnot
    let w : Fin 2 := flipVal v
    let r' : RunId n t := ⟨fun _ ↦ w, r.adv⟩
    have hvals_eq : vecVals r' m i = vecVals r m i := by
      funext k
      unfold vecVals
      by_cases hk : k ∈ vecKnown r.adv m i
      · simp only [r', hk, ↓reduceIte, Option.some.injEq]
        have hne : r.initVal k ≠ v := fun heq ↦ by
          have := hnot k
          simp [vecVals, hk, heq] at this
        exact (eq_flipVal_of_ne hne).symm
      · simp [r', hk]
    have hnew_eq : (vecNewAgents r'.adv m i).image (fun k ↦ (r'.initVal k, k)) =
        (vecNewAgents r.adv m i).image (fun k ↦ (r.initVal k, k)) := by
      ext ⟨x, k⟩
      simp only [Finset.mem_image, Prod.mk.injEq]
      constructor <;> rintro ⟨a, ha, hxa, rfl⟩
      · have hmem := vecNewAgents_subset_vecKnown r.adv m i ha
        have hne : r.initVal a ≠ v := fun heq ↦ by
          have := hnot a
          simp [vecVals, hmem, heq] at this
        exact ⟨a, ha, by rw [← hxa, eq_flipVal_of_ne hne], rfl⟩
      · have hmem := vecNewAgents_subset_vecKnown r.adv m i ha
        have hne : r.initVal a ≠ v := fun heq ↦ by
          have := hnot a
          simp [vecVals, hmem, heq] at this
        exact ⟨a, ha, by rw [← hxa, eq_flipVal_of_ne hne], rfl⟩
    have hind : Indist (vecExchange n) DecisionProtocol.noop i r m r' m := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          vecExchange_state_eq r m i hi, vecExchange_state_eq r' m i hi, hvals_eq, hnew_eq]
    have hex := (commonKnowledge_iff_nConnected (vecExchange n) DecisionProtocol.noop ht
      (existsInitVal v) r m).mp hck r' m (NConnected.of_step (NStep.mk i hi hind))
    obtain ⟨j, hj⟩ := (existsInitVal_iff v r' m).mp hex
    exact flipVal_ne v hj
  · rintro ⟨k₀, hk₀⟩
    rw [commonKnowledge_iff_nConnected (vecExchange n) DecisionProtocol.noop ht]
    let V₀ : Fin n → Option (Fin 2) := vecVals r m i
    have hunif_of : ∀ (r₁ : RunId n t) (a : Fin n), a ∈ r₁.adv.nonfailed m →
        vecVals r₁ m a = V₀ → ∀ j ∈ r₁.adv.nonfailed m, vecVals r₁ m j = V₀ := by
      intro r₁ a ha hVa j hj
      have hKeq : vecKnown r₁.adv m j = vecKnown r₁.adv m a := by
        rcases hcond with hn1 | ⟨hm1, hlt⟩
        · have hja : j = a := by omega
          rw [hja]
        · have hbeta_eq : beta r₁.adv m a = beta r.adv m i := by
            rw [beta_eq_vecMissing, hVa, ← beta_eq_vecMissing]
          exact vecKnown_eq_of_cond r₁.adv hm1 ha (hbeta_eq ▸ hlt) j hj
      rw [← hVa]
      funext k
      simp [vecVals, hKeq]
    have hprop : ∀ (steps : ℕ) (r₁ r₂ : RunId n t) (m₁ m₂ : ℕ),
        m₁ = m →
        (∀ j ∈ r₁.adv.nonfailed m₁, vecVals r₁ m₁ j = V₀) →
        NReach (vecExchange n) DecisionProtocol.noop steps r₁ m₁ r₂ m₂ →
        m₂ = m ∧ ∀ j ∈ r₂.adv.nonfailed m₂, vecVals r₂ m₂ j = V₀ := by
      intro steps
      induction steps with
      | zero =>
        intro r₁ r₂ m₁ m₂ hm1 hunif hr
        cases hr
        exact ⟨hm1, hunif⟩
      | succ steps ih =>
        intro r₁ r₂ m₁ m₂ hm1 hunif hr
        cases hr with
        | succ hstep hrest =>
          rename_i rMid mMid
          obtain ⟨a, ha, hind⟩ :=
            (nStep_iff (vecExchange n) DecisionProtocol.noop _ _ _ _).mp hstep
          have hmMid : m₁ = mMid := hind.time_eq ha
          rw [← hmMid] at hind hrest
          rw [hm1] at hind ha hrest hunif
          have haMid : a ∈ rMid.adv.nonfailed m := hind.mem_nonfailed ha
          have hst_eq := (indist_iff (vecExchange n) DecisionProtocol.noop a _ _ _ _).mp hind
          rw [← exchangeState_eq_runState, ← exchangeState_eq_runState,
              vecExchange_state_eq r₁ m a ha, vecExchange_state_eq rMid m a haMid,
              Option.some.injEq] at hst_eq
          have hVaMid : vecVals rMid m a = V₀ :=
            (congrArg VecState.vals hst_eq).symm.trans (hunif a ha)
          exact ih rMid r₂ m m₂ rfl (hunif_of rMid a haMid hVaMid) hrest
    intro r' m' hconn
    obtain ⟨steps, hreach⟩ := (nConnected_iff _ _ _ _ _ _).mp hconn
    obtain ⟨hmEq, hunif'⟩ := hprop steps r r' m m' rfl (hunif_of r i hi rfl) hreach
    rw [hmEq] at hunif' ⊢
    obtain ⟨j, hj⟩ := r'.adv.nonfailed_nonempty ht m'
    rw [hmEq] at hj
    have hVj := hunif' j hj
    have hk₀' : vecVals r' m j k₀ = some v := by rw [hVj]; exact hk₀
    unfold vecVals at hk₀'
    by_cases hkmem : k₀ ∈ vecKnown r'.adv m j
    · simp only [hkmem, ↓reduceIte, Option.some.injEq] at hk₀'
      exact (existsInitVal_iff v r' m).mpr ⟨k₀, hk₀'⟩
    · simp [hkmem] at hk₀'

/-! ### Forward Direction: Canonical Relay Adversary and `N`-Connection to Failure-Free -/

/-- Canonical relay adversary `relayAdv`:
- `silent` agents crash silently in round 1;
- `delayed` agents crash in round 1 delivering only to `chain 0`;
- for each `r : Fin L`, `chain r` stays alive through round `r + 1` and crashes in round `r + 2`
  delivering only to `chain (r + 1)`;
- all other agents (including `chain L`) never crash. -/
noncomputable def relayAdv {n t : ℕ} (silent delayed : Finset (Fin n))
    (hdisj : Disjoint silent delayed) (L : ℕ) (chain : Fin (L + 1) → Fin n)
    (hinj : Function.Injective chain) (hchain_s : ∀ r, chain r ∉ silent)
    (hchain_d : ∀ r, chain r ∉ delayed) (hcard : silent.card + delayed.card + L ≤ t) :
    Adversary n t where
  deliver k a b :=
    if a ∈ silent then false
    else if a ∈ delayed then if k = 0 then decide (b = chain 0) else false
    else if h : ∃ r : Fin L, a = chain ⟨r.val, by omega⟩ then
      let r := Classical.choose h
      if k ≤ r.val then true
      else if k = r.val + 1 then decide (b = chain ⟨r.val + 1, by omega⟩)
      else false
    else true
  crash_of_drop k a b h := by
    by_cases hs : a ∈ silent
    · simp [hs]
    · by_cases hd : a ∈ delayed
      · simp only [hs, hd, ↓reduceIte] at h ⊢
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte, decide_eq_false_iff_not]
          intro heq
          exact hchain_d 0 (heq ▸ hd)
        · simp [hk0]
      · by_cases hex : ∃ r : Fin L, a = chain ⟨r.val, by omega⟩
        · simp only [hs, hd, hex, ↓reduceIte, ↓reduceDIte] at h ⊢
          have hr_eq : a = chain ⟨(Classical.choose hex).val, by omega⟩ := Classical.choose_spec hex
          by_cases hkr : k ≤ (Classical.choose hex).val
          · simp only [hkr, ↓reduceIte, Bool.true_eq_false] at h
          · by_cases hkr1 : k = (Classical.choose hex).val + 1
            · have hnot : ¬ (Classical.choose hex).val + 1 ≤ (Classical.choose hex).val := by omega
              simp only [hkr1, hnot, ↓reduceIte, decide_eq_false_iff_not]
              intro heq
              have hfin : (⟨(Classical.choose hex).val, by omega⟩ : Fin (L + 1)) =
                  ⟨(Classical.choose hex).val + 1, by omega⟩ :=
                hinj (hr_eq.symm.trans heq)
              have hval := congrArg Fin.val hfin
              dsimp only at hval
              omega
            · simp only [hkr, hkr1, ↓reduceIte]
        · simp [hs, hd, hex] at h
  stay_crashed k k' a b hlt h := by
    by_cases hs : a ∈ silent
    · simp [hs]
    · by_cases hd : a ∈ delayed
      · have hk'0 : k' ≠ 0 := by omega
        simp [hs, hd, hk'0]
      · by_cases hex : ∃ r : Fin L, a = chain ⟨r.val, by omega⟩
        · simp only [hs, hd, hex, ↓reduceIte, ↓reduceDIte] at h ⊢
          by_cases hkr : k ≤ (Classical.choose hex).val
          · simp only [hkr, ↓reduceIte, Bool.true_eq_false] at h
          · have hk'r : ¬ k' ≤ (Classical.choose hex).val := by omega
            have hk'r1 : k' ≠ (Classical.choose hex).val + 1 := by omega
            simp only [hk'r, hk'r1, ↓reduceIte]
        · simp [hs, hd, hex] at h
  card_faulty_le S hS := by
    let R : Finset (Fin n) := Finset.univ.image fun r : Fin L ↦ chain ⟨r.val, by omega⟩
    have hsub : S ⊆ silent ∪ delayed ∪ R := by
      intro a ha
      obtain ⟨k, hk⟩ := hS a ha
      rw [Finset.mem_union, Finset.mem_union]
      by_cases hs : a ∈ silent
      · exact Or.inl (Or.inl hs)
      · by_cases hd : a ∈ delayed
        · exact Or.inl (Or.inr hd)
        · by_cases hex : ∃ r : Fin L, a = chain ⟨r.val, by omega⟩
          · obtain ⟨r, rfl⟩ := hex
            exact Or.inr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
          · simp [hs, hd, hex] at hk
    have hRcard : R.card = L := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ heq
        have hval : (⟨r₁.val, by omega⟩ : Fin (L + 1)).val =
            (⟨r₂.val, by omega⟩ : Fin (L + 1)).val := congrArg Fin.val (hinj heq)
        exact Fin.ext hval
    have hdisj_sdR : Disjoint (silent ∪ delayed) R := by
      rw [Finset.disjoint_left]
      intro a ha haR
      rw [Finset.mem_image] at haR
      obtain ⟨r, _, rfl⟩ := haR
      rw [Finset.mem_union] at ha
      rcases ha with hs | hd
      · exact hchain_s _ hs
      · exact hchain_d _ hd
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_sdR, Finset.card_union_of_disjoint hdisj, hRcard] at h1
    exact le_trans h1 hcard

/-- Characterization of nonfailed agents at time `s ≥ 1` in `relayAdv`. -/
theorem relayAdv_mem_nonfailed {n t : ℕ} (silent delayed : Finset (Fin n))
    (hdisj : Disjoint silent delayed) (L : ℕ) (chain : Fin (L + 1) → Fin n)
    (hinj : Function.Injective chain) (hchain_s : ∀ r, chain r ∉ silent)
    (hchain_d : ∀ r, chain r ∉ delayed) (hcard : silent.card + delayed.card + L ≤ t)
    {s : ℕ} (hs1 : 1 ≤ s) (a : Fin n) :
    a ∈ (relayAdv silent delayed hdisj L chain hinj hchain_s hchain_d hcard).nonfailed s ↔
      a ∉ silent ∧ a ∉ delayed ∧
        ∀ r : Fin L, a = chain ⟨r.val, by omega⟩ → s ≤ r.val + 1 := by
  let F := relayAdv silent delayed hdisj L chain hinj hchain_s hchain_d hcard
  rw [F.mem_nonfailed, F.isAlive_iff_forall_lt]
  constructor
  · intro hal
    have hnot_s : a ∉ silent := fun hs ↦ by
      have h0 := hal 0 (by omega)
      simp [F, relayAdv, hs] at h0
    have hnot_d : a ∉ delayed := fun hd ↦ by
      have h0 := hal 0 (by omega)
      simp only [F, relayAdv, hnot_s, hd, ↓reduceIte, decide_eq_true_eq] at h0
      exact hchain_d 0 (h0 ▸ hd)
    refine ⟨hnot_s, hnot_d, fun r har ↦ ?_⟩
    by_contra hgt
    have hlt : r.val + 1 < s := by omega
    have hstep := hal (r.val + 1) hlt
    have hex : ∃ r' : Fin L, a = chain ⟨r'.val, by omega⟩ := ⟨r, har⟩
    have hchoose : Classical.choose hex = r := by
      have hc := Classical.choose_spec hex
      have hval : (⟨(Classical.choose hex).val, by omega⟩ : Fin (L + 1)).val =
          (⟨r.val, by omega⟩ : Fin (L + 1)).val := congrArg Fin.val (hinj (hc.symm.trans har))
      exact Fin.ext hval
    simp only [F, relayAdv, hnot_s, hnot_d, hex, ↓reduceIte, ↓reduceDIte, hchoose] at hstep
    have hnotle : ¬ r.val + 1 ≤ r.val := by omega
    simp only [hnotle, ↓reduceIte, decide_eq_true_eq] at hstep
    have hfin : (⟨r.val, by omega⟩ : Fin (L + 1)).val =
        (⟨r.val + 1, by omega⟩ : Fin (L + 1)).val := congrArg Fin.val (hinj (har.symm.trans hstep))
    dsimp only at hfin
    omega
  · rintro ⟨hnot_s, hnot_d, hrel⟩ k hk
    by_cases hex : ∃ r : Fin L, a = chain ⟨r.val, by omega⟩
    · simp only [F, relayAdv, hnot_s, hnot_d, hex, ↓reduceIte, ↓reduceDIte]
      have hle := hrel (Classical.choose hex) (Classical.choose_spec hex)
      have hkr : k ≤ (Classical.choose hex).val := by omega
      simp [hkr]
    · simp [F, relayAdv, hnot_s, hnot_d, hex]

/-- Helper: delivery predicate in `relayAdv` at step `k`. -/
private theorem relayAdv_deliver_eq {n t : ℕ} (silent delayed : Finset (Fin n))
    (hdisj : Disjoint silent delayed) (L : ℕ) (chain : Fin (L + 1) → Fin n)
    (hinj : Function.Injective chain) (hchain_s : ∀ r, chain r ∉ silent)
    (hchain_d : ∀ r, chain r ∉ delayed) (hcard : silent.card + delayed.card + L ≤ t) :
    let F := relayAdv silent delayed hdisj L chain hinj hchain_s hchain_d hcard
    (∀ a ∈ silent, ∀ k b, F.deliver k a b = false) ∧
    (∀ a ∈ delayed, ∀ b, F.deliver 0 a b = decide (b = chain 0)) ∧
    (∀ a ∈ delayed, ∀ k, 1 ≤ k → ∀ b, F.deliver k a b = false) ∧
    (∀ (r : Fin L) (k : ℕ) (b : Fin n),
      F.deliver k (chain ⟨r.val, by omega⟩) b =
        if k ≤ r.val then true
        else if k = r.val + 1 then decide (b = chain ⟨r.val + 1, by omega⟩)
        else false) ∧
    (∀ a, a ∉ silent → a ∉ delayed → (∀ r : Fin L, a ≠ chain ⟨r.val, by omega⟩) →
      ∀ k b, F.deliver k a b = true) := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha k b; simp [F, relayAdv, ha]
  · intro a ha b
    have hns : a ∉ silent := Finset.disjoint_right.mp hdisj ha
    simp [F, relayAdv, hns, ha]
  · intro a ha k hk b
    have hns : a ∉ silent := Finset.disjoint_right.mp hdisj ha
    have hk0 : k ≠ 0 := by omega
    simp [F, relayAdv, hns, ha, hk0]
  · intro r k b
    have hns : chain ⟨r.val, by omega⟩ ∉ silent := hchain_s _
    have hnd : chain ⟨r.val, by omega⟩ ∉ delayed := hchain_d _
    have hex : ∃ r' : Fin L, chain ⟨r.val, by omega⟩ = chain ⟨r'.val, by omega⟩ := ⟨r, rfl⟩
    have hch : Classical.choose hex = r := by
      have hc := Classical.choose_spec hex
      have hval : (⟨(Classical.choose hex).val, by omega⟩ : Fin (L + 1)).val =
          (⟨r.val, by omega⟩ : Fin (L + 1)).val := congrArg Fin.val (hinj hc.symm)
      exact Fin.ext hval
    simp [F, relayAdv, hns, hnd, hex, hch]
  · intro a hns hnd hnc k b
    have hnex : ¬ ∃ r : Fin L, a = chain ⟨r.val, by omega⟩ := fun ⟨r, hr⟩ ↦ hnc r hr
    simp [F, relayAdv, hns, hnd, hnex]

/-- Exact evolution of `(vecKnown, vecNewAgents)` in `relayAdv` at times `1`, `2 ≤ s ≤ L + 1`,
and `L + 2`. -/
theorem relayAdv_state {n t : ℕ} (silent delayed : Finset (Fin n))
    (hdisj : Disjoint silent delayed) (L : ℕ) (chain : Fin (L + 1) → Fin n)
    (hinj : Function.Injective chain) (hchain_s : ∀ r, chain r ∉ silent)
    (hchain_d : ∀ r, chain r ∉ delayed) (hcard : silent.card + delayed.card + L ≤ t) :
    let F := relayAdv silent delayed hdisj L chain hinj hchain_s hchain_d hcard
    let U := Finset.univ \ (silent ∪ delayed)
    (∀ x ∈ U, vecKnown F 1 x = (if x = chain 0 then U ∪ delayed else U) ∧
              vecNewAgents F 1 x = (if x = chain 0 then U ∪ delayed else U) \ {x}) ∧
    (∀ (s : ℕ) (_hs2 : 2 ≤ s) (_hsL : s ≤ L + 1), ∀ x ∈ F.nonfailed s,
      vecKnown F s x = (if x = chain ⟨s - 1, by omega⟩ then U ∪ delayed else U) ∧
      vecNewAgents F s x = (if x = chain ⟨s - 1, by omega⟩ then delayed else ∅)) ∧
    (∀ x ∈ F.nonfailed (L + 2),
      vecKnown F (L + 2) x = U ∪ delayed ∧
      vecNewAgents F (L + 2) x = if x = chain ⟨L, Nat.lt_succ_self L⟩ then ∅ else delayed) := by
  intro F U
  obtain ⟨hdel_s, hdel_d0, hdel_d1, hdel_c, hdel_o⟩ :=
    relayAdv_deliver_eq silent delayed hdisj L chain hinj hchain_s hchain_d hcard
  have hU_del0 : ∀ a ∈ U, ∀ b, F.deliver 0 a b = true := by
    intro a ha b
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at ha
    by_cases hex : ∃ r : Fin L, a = chain ⟨r.val, by omega⟩
    · obtain ⟨r, rfl⟩ := hex
      rw [hdel_c r 0 b]; simp
    · exact hdel_o a ha.1 ha.2 (fun r hr ↦ hex ⟨r, hr⟩) 0 b
  -- Step 1: Time `s = 1`
  have htime1 : ∀ x ∈ U,
      vecKnown F 1 x = (if x = chain 0 then U ∪ delayed else U) ∧
      vecNewAgents F 1 x = (if x = chain 0 then U ∪ delayed else U) \ {x} := by
    intro x hx
    have hrecv : vecRecvAgents F 0 x = (if x = chain 0 then U ∪ delayed else U) \ {x} := by
      ext a
      rw [vecRecvAgents, Finset.mem_biUnion]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecNewAgents_zero,
        Finset.mem_singleton, Finset.mem_sdiff]
      constructor
      · rintro ⟨j, ⟨hjx, hdel⟩, rfl⟩
        refine ⟨?_, hjx⟩
        by_cases hs : a ∈ silent
        · rw [hdel_s a hs] at hdel; cases hdel
        · by_cases hd : a ∈ delayed
          · rw [hdel_d0 a hd x] at hdel
            have hx0 : x = chain 0 := of_decide_eq_true hdel
            simp [hx0, hd]
          · have haU : a ∈ U := by simp [U, hs, hd]
            split_ifs <;> simp [haU]
      · rintro ⟨ha, hax⟩
        refine ⟨a, ⟨hax, ?_⟩, rfl⟩
        by_cases hx0 : x = chain 0
        · simp only [hx0, ↓reduceIte, Finset.mem_union] at ha
          rcases ha with haU | had
          · exact hU_del0 a haU x
          · rw [hdel_d0 a had x, hx0]; simp
        · simp only [hx0, ↓reduceIte] at ha
          exact hU_del0 a ha x
    rw [vecKnown_succ, vecNewAgents_succ, vecKnown_zero, hrecv]
    have hx_in : x ∈ if x = chain 0 then U ∪ delayed else U := by
      split_ifs <;> simp [hx]
    refine ⟨?_, Finset.sdiff_idem _ _⟩
    ext a
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨ha, _⟩)
      · exact hx_in
      · exact ha
    · intro ha
      by_cases hax : a = x
      · exact Or.inl hax
      · exact Or.inr ⟨ha, hax⟩
  -- Step 2: Time `2 ≤ s ≤ L + 1` by induction on `s`
  have htimeMid : ∀ (s : ℕ) (_hs2 : 2 ≤ s) (_hsL : s ≤ L + 1), ∀ x ∈ F.nonfailed s,
      vecKnown F s x = (if x = chain ⟨s - 1, by omega⟩ then U ∪ delayed else U) ∧
      vecNewAgents F s x = (if x = chain ⟨s - 1, by omega⟩ then delayed else ∅) := by
    intro s hs2 hsL
    induction s with
    | zero => omega
    | succ s' ih =>
      intro x hx
      have hxU : x ∈ U := by
        have hm := (relayAdv_mem_nonfailed silent delayed hdisj L chain hinj hchain_s hchain_d
          hcard (by omega) x).mp hx
        simp [U, hm.1, hm.2.1]
      have hx_nf_s' : x ∈ F.nonfailed s' := F.nonfailed_anti (Nat.le_succ s') hx
      have hdel_le : ∀ (a : Fin n), F.deliver s' a x = true → a ∈ F.nonfailed s' :=
        fun a h ↦ vec_mem_nonfailed_of_deliver_true h
      have hprev_r : ∀ a ∈ F.nonfailed s', a ≠ x → F.deliver s' a x = true →
          (a = chain ⟨s' - 1, by omega⟩ → x = chain ⟨s', by omega⟩) := by
        intro a _ _ hdel ha_eq
        rw [ha_eq, hdel_c ⟨s' - 1, by omega⟩ s' x] at hdel
        have hnotle : ¬ s' ≤ s' - 1 := by omega
        have heq1 : (s' = (s' - 1) + 1) = True := propext ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩
        simp only [hnotle, heq1, ↓reduceIte, decide_eq_true_eq] at hdel
        have hfin : (⟨(s' - 1) + 1, by omega⟩ : Fin (L + 1)) = ⟨s', by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [hfin] at hdel
      have hdisj_Ud : Disjoint U delayed := by
        rw [Finset.disjoint_left]
        intro a haU had
        simp [U, had] at haU
      cases s' with
      | zero => omega
      | succ k =>
        -- Here `s = k + 2`, so `s' = k + 1`
        by_cases hk0 : k = 0
        · -- `s = 2`, `s' = 1`, `L ≥ 1`
          subst hk0
          have hx_ne0 : x ≠ chain 0 := by
            intro heq
            have hm := (relayAdv_mem_nonfailed silent delayed hdisj L chain hinj hchain_s hchain_d
              hcard (by omega) x).mp hx
            have hle1 := hm.2.2 ⟨0, by omega⟩ heq
            dsimp only at hle1
            omega
          have hKx1 : vecKnown F 1 x = U := by
            have := (htime1 x hxU).1
            simpa [hx_ne0] using this
          have hrecv : vecRecvAgents F 1 x ⊆ (if x = chain ⟨1, by omega⟩ then U ∪ delayed else U) ∧
              (x = chain ⟨1, by omega⟩ → delayed ⊆ vecRecvAgents F 1 x) := by
            constructor
            · intro v hv
              rw [vecRecvAgents, Finset.mem_biUnion] at hv
              obtain ⟨a, haf, hva⟩ := hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haf
              have ha_nf := hdel_le a haf.2
              have haU : a ∈ U := by
                have hm := (relayAdv_mem_nonfailed silent delayed hdisj L chain hinj hchain_s
                  hchain_d hcard (by omega) a).mp ha_nf
                simp [U, hm.1, hm.2.1]
              have ha1 := (htime1 a haU).2
              rw [ha1] at hva
              have hva' := Finset.sdiff_subset hva
              by_cases ha0 : a = chain 0
              · have hx1 : x = chain ⟨1, by omega⟩ := hprev_r a ha_nf haf.1 haf.2 ha0
                simp only [ha0, ↓reduceIte] at hva'
                simpa [hx1] using hva'
              · simp only [ha0, ↓reduceIte] at hva'
                split_ifs <;> simp [hva']
            · intro hx1 d hd
              rw [vecRecvAgents, Finset.mem_biUnion]
              have hc0_U : chain 0 ∈ U := by simp [U, hchain_s 0, hchain_d 0]
              have hc0_ne : chain 0 ≠ x := fun heq ↦ hx_ne0 heq.symm
              have hdel01 : F.deliver 1 (chain 0) x = true := by
                have hc0_eq : (chain 0 : Fin n) = chain ⟨0, by omega⟩ := rfl
                rw [hc0_eq, hdel_c ⟨0, by omega⟩ 1 x, hx1]
                simp
              refine ⟨chain 0, by simp [hc0_ne, hdel01], ?_⟩
              rw [(htime1 (chain 0) hc0_U).2]
              simp only [↓reduceIte, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
              exact ⟨Or.inr hd, fun heq ↦ hchain_d 0 (heq ▸ hd)⟩
          rw [vecKnown_succ, vecNewAgents_succ, hKx1]
          by_cases hx1 : x = chain ⟨1, by omega⟩
          · have hr1 : vecRecvAgents F 1 x ⊆ U ∪ delayed := by
              have h1 := hrecv.1; rw [hx1] at h1 ⊢; simp only [↓reduceIte] at h1; exact h1
            have hr2 : delayed ⊆ vecRecvAgents F 1 x := hrecv.2 hx1
            simp only [hx1, ↓reduceIte]
            rw [← hx1]
            have hK : U ∪ vecRecvAgents F 1 x = U ∪ delayed := by
              apply Finset.Subset.antisymm
              · exact Finset.union_subset Finset.subset_union_left hr1
              · exact Finset.union_subset Finset.subset_union_left
                  (Finset.Subset.trans hr2 Finset.subset_union_right)
            have hN : vecRecvAgents F 1 x \ U = delayed := by
              apply Finset.Subset.antisymm
              · intro d hd
                rw [Finset.mem_sdiff] at hd
                have hmem := hr1 hd.1
                rw [Finset.mem_union] at hmem
                exact hmem.resolve_left hd.2
              · intro d hd
                exact Finset.mem_sdiff.mpr ⟨hr2 hd, Finset.disjoint_right.mp hdisj_Ud hd⟩
            exact ⟨hK, hN⟩
          · have hr1 : vecRecvAgents F 1 x ⊆ U := by
              have h1 := hrecv.1; simp only [hx1, ↓reduceIte] at h1; exact h1
            simp only [hx1, ↓reduceIte]
            exact ⟨Finset.union_eq_left.mpr hr1, Finset.sdiff_eq_empty_iff_subset.mpr hr1⟩
        · -- `k ≥ 1`, so `2 ≤ k + 1 ≤ L`
          have ihk := ih (by omega) (by omega)
          have hx_ne_prev : x ≠ chain ⟨k, by omega⟩ := by
            intro heq
            have hm := (relayAdv_mem_nonfailed silent delayed hdisj L chain hinj hchain_s hchain_d
              hcard (by omega) x).mp hx
            have hlek := hm.2.2 ⟨k, by omega⟩ heq
            dsimp only at hlek
            omega
          have hKx : vecKnown F (k + 1) x = U := by
            have := (ihk x hx_nf_s').1
            simpa [hx_ne_prev] using this
          have hrecv : vecRecvAgents F (k + 1) x =
              if x = chain ⟨k + 1, by omega⟩ then delayed else ∅ := by
            ext d
            rw [vecRecvAgents, Finset.mem_biUnion]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, ⟨hax, hdel⟩, hda⟩
              have ha_nf := hdel_le a hdel
              rw [(ihk a ha_nf).2] at hda
              simp only [Nat.add_sub_cancel] at hda
              by_cases ha_eq : a = chain ⟨k, by omega⟩
              · simp only [ha_eq, ↓reduceIte] at hda
                have hx_eq : x = chain ⟨k + 1, by omega⟩ := hprev_r a ha_nf hax hdel ha_eq
                simpa [hx_eq] using hda
              · simp [ha_eq] at hda
            · intro hd
              by_cases hx_eq : x = chain ⟨k + 1, by omega⟩
              · simp only [hx_eq, ↓reduceIte] at hd
                have hck_nf : chain ⟨k, by omega⟩ ∈ F.nonfailed (k + 1) :=
                  (relayAdv_mem_nonfailed silent delayed hdisj L chain hinj hchain_s hchain_d
                    hcard (by omega) _).mpr ⟨hchain_s _, hchain_d _, fun r hr ↦ by
                      have hval : (⟨k, by omega⟩ : Fin (L + 1)).val =
                          (⟨r.val, by omega⟩ : Fin (L + 1)).val := congrArg Fin.val (hinj hr)
                      dsimp only at hval; omega⟩
                have hdel_ck : F.deliver (k + 1) (chain ⟨k, by omega⟩) x = true := by
                  rw [hdel_c ⟨k, by omega⟩ (k + 1) x, hx_eq]; simp
                refine ⟨chain ⟨k, by omega⟩, ⟨fun h ↦ hx_ne_prev h.symm, hdel_ck⟩, ?_⟩
                rw [(ihk _ hck_nf).2]
                simpa using hd
              · simp [hx_eq] at hd
          rw [vecKnown_succ, vecNewAgents_succ, hKx, hrecv]
          simp only [Nat.add_sub_cancel]
          by_cases hx_eq : x = chain ⟨k + 1, by omega⟩
          · simp only [hx_eq, ↓reduceIte]
            exact ⟨trivial, Finset.sdiff_eq_self_of_disjoint hdisj_Ud.symm⟩
          · simp [hx_eq]
  -- Step 3: Time `s = L + 2`
  have htimeLast : ∀ x ∈ F.nonfailed (L + 2),
      vecKnown F (L + 2) x = U ∪ delayed ∧
      vecNewAgents F (L + 2) x = if x = chain ⟨L, Nat.lt_succ_self L⟩ then ∅ else delayed := by
    intro x hx
    have hxU : x ∈ U := by
      have hm := (relayAdv_mem_nonfailed silent delayed hdisj L chain hinj hchain_s hchain_d
        hcard (by omega) x).mp hx
      simp [U, hm.1, hm.2.1]
    have hx_prev : x ∈ F.nonfailed (L + 1) := F.nonfailed_anti (Nat.le_succ _) hx
    have hdisj_Ud : Disjoint U delayed := by
      rw [Finset.disjoint_left]
      intro a haU had; simp [U, had] at haU
    have hcL_nf : chain ⟨L, Nat.lt_succ_self L⟩ ∈ F.nonfailed (L + 1) :=
      (relayAdv_mem_nonfailed silent delayed hdisj L chain hinj hchain_s hchain_d
        hcard (by omega) _).mpr ⟨hchain_s _, hchain_d _, fun r hr ↦ by
          have hval : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)).val =
              (⟨r.val, by omega⟩ : Fin (L + 1)).val := congrArg Fin.val (hinj hr)
          dsimp only at hval; omega⟩
    have hcL_del : ∀ b, F.deliver (L + 1) (chain ⟨L, Nat.lt_succ_self L⟩) b = true :=
      hdel_o _ (hchain_s _) (hchain_d _) (fun r hr ↦ by
        have hval : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)).val =
            (⟨r.val, by omega⟩ : Fin (L + 1)).val := congrArg Fin.val (hinj hr)
        dsimp only at hval; omega) (L + 1)
    cases L with
    | zero =>
      -- `L = 0`, `L + 2 = 2`, `L + 1 = 1`
      have hK1 := (htime1 x hxU).1
      rw [vecKnown_succ, vecNewAgents_succ, hK1]
      have hsub_all : vecRecvAgents F 1 x ⊆ U ∪ delayed := by
        intro v hv
        rw [vecRecvAgents, Finset.mem_biUnion] at hv
        obtain ⟨a, haf, hva⟩ := hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haf
        have ha_nf := vec_mem_nonfailed_of_deliver_true haf.2
        have haU : a ∈ U := by
          have hm := (relayAdv_mem_nonfailed silent delayed hdisj 0 chain hinj hchain_s hchain_d
            hcard (by omega) a).mp ha_nf
          simp [U, hm.1, hm.2.1]
        rw [(htime1 a haU).2] at hva
        have hva' := Finset.sdiff_subset hva
        split_ifs at hva'
        · exact hva'
        · exact Finset.subset_union_left hva'
      by_cases hx0 : x = chain 0
      · subst hx0
        have h00 : chain 0 = chain ⟨0, Nat.lt_succ_self 0⟩ := rfl
        simp only [h00, ↓reduceIte]
        exact ⟨Finset.union_eq_left.mpr hsub_all, Finset.sdiff_eq_empty_iff_subset.mpr hsub_all⟩
      · have hd_sub : delayed ⊆ vecRecvAgents F 1 x := by
          intro d hd
          rw [vecRecvAgents, Finset.mem_biUnion]
          have hc0U : chain 0 ∈ U := by simp [U, hchain_s 0, hchain_d 0]
          have hne0 : chain 0 ≠ x := fun h ↦ hx0 h.symm
          have hdel0 : F.deliver 1 (chain 0) x = true := hcL_del x
          refine ⟨chain 0, by simp [hne0, hdel0], ?_⟩
          rw [(htime1 (chain 0) hc0U).2]
          simp only [↓reduceIte, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          exact ⟨Or.inr hd, fun h ↦ hchain_d 0 (h ▸ hd)⟩
        have hx0' : x ≠ chain ⟨0, Nat.lt_succ_self 0⟩ := hx0
        simp only [hx0, hx0', ↓reduceIte]
        constructor
        · apply Finset.Subset.antisymm
          · exact Finset.union_subset Finset.subset_union_left hsub_all
          · exact Finset.union_subset Finset.subset_union_left
              (Finset.Subset.trans hd_sub Finset.subset_union_right)
        · apply Finset.Subset.antisymm
          · intro d hd
            rw [Finset.mem_sdiff] at hd
            exact (Finset.mem_union.mp (hsub_all hd.1)).resolve_left hd.2
          · intro d hd
            exact Finset.mem_sdiff.mpr ⟨hd_sub hd, Finset.disjoint_right.mp hdisj_Ud hd⟩
    | succ L' =>
      -- `L = L' + 1 ≥ 1`, so `L + 1 ≥ 2` and `htimeMid (L + 1)` applies
      have hMid := htimeMid (L' + 2) (by omega) (le_refl _)
      have hfinL : (⟨L' + 2 - 1, by omega⟩ : Fin (L' + 2)) = ⟨L' + 1, Nat.lt_succ_self _⟩ :=
        Fin.ext (by dsimp only; omega)
      have hrecv : vecRecvAgents F (L' + 2) x =
          if x = chain ⟨L' + 1, Nat.lt_succ_self _⟩ then ∅ else delayed := by
        ext d
        rw [vecRecvAgents, Finset.mem_biUnion]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ⟨hax, hdel⟩, hda⟩
          have ha_nf := vec_mem_nonfailed_of_deliver_true hdel
          rw [(hMid a ha_nf).2, hfinL] at hda
          by_cases ha_eq : a = chain ⟨L' + 1, Nat.lt_succ_self _⟩
          · simp only [ha_eq, ↓reduceIte] at hda
            have hx_ne : x ≠ chain ⟨L' + 1, Nat.lt_succ_self _⟩ := fun h ↦ hax (ha_eq.trans h.symm)
            simpa [hx_ne] using hda
          · simp [ha_eq] at hda
        · intro hd
          by_cases hx_eq : x = chain ⟨L' + 1, Nat.lt_succ_self _⟩
          · simp [hx_eq] at hd
          · simp only [hx_eq, ↓reduceIte] at hd
            refine ⟨chain ⟨L' + 1, Nat.lt_succ_self _⟩,
              ⟨fun h ↦ hx_eq h.symm, hcL_del x⟩, ?_⟩
            rw [(hMid _ hcL_nf).2, hfinL]
            simpa using hd
      rw [vecKnown_succ, vecNewAgents_succ, (hMid x hx_prev).1, hfinL, hrecv]
      by_cases hx_eq : x = chain ⟨L' + 1, Nat.lt_succ_self _⟩
      · simp [hx_eq]
      · simp only [hx_eq, ↓reduceIte]
        exact ⟨trivial, Finset.sdiff_eq_self_of_disjoint hdisj_Ud.symm⟩
  exact ⟨htime1, htimeMid, htimeLast⟩

/-- Auxiliary helper: pick an injective map `Fin k → Fin n` whose range lies in a finset `S` of
cardinality `≥ k`. -/
theorem exists_inj_into_finset {n : ℕ} (S : Finset (Fin n)) {k : ℕ} (hk : k ≤ S.card) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ r, f r ∈ S := by
  let L := S.toList
  have hnd : L.Nodup := Finset.nodup_toList S
  have hlen : k ≤ L.length := by rwa [Finset.length_toList]
  refine ⟨fun r ↦ L[r.val]'(lt_of_lt_of_le r.isLt hlen), ?_, ?_⟩
  · intro r₁ r₂ heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
    exact Fin.ext hidx
  · intro r
    exact Finset.mem_toList.mp (List.getElem_mem _)


end

end Papers.arxiv_2511_22380
