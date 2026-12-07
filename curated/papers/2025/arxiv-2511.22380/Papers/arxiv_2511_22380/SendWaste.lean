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
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2511_22380.Framework
public import Papers.arxiv_2511_22380.Optimality
public import Papers.arxiv_2511_22380.FloodSet
public import Papers.arxiv_2511_22380.Counting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# SendWaste Information Exchange and Optimality

This module formalizes the SendWaste protocol and its common-knowledge and optimality theorems
from Section 7 (`sec:send`, lines 1223–1303) of Alpturer, van der Meyden, Ruj, and Wong,
*Optimality of Simultaneous Consensus with Limited Information Exchange (Extended Abstract)*
(`arXiv:2511.22380`), proved unconditionally under standard Lean axioms.

## Main definitions

- `SendWasteState`, `sendWasteExchange` (`\exchange^\send`), and `sendWasteDecision` (`P^\send`,
  Program 7).
- `sendWasteEst` (`d_i(r, m)`): local waste estimate of agent `i` at time `m`.
- `maxWasteEst` (`d_\N(r, m)`): maximum waste estimate among nonfailed agents at time `m`.

## Main results

- `sendWasteExchange_state_eq`: exact local state characterization of `\exchange^\send`.
- `sendWaste_ck_iff`: Section 7 Theorem 1 (lines 1297–1302), characterizing common knowledge in
  SendWaste by `m ≥ min (t + 1) (n - 1) - d_\N(r, m)`.
- `sendWaste_implementsKbpOpt`, `sendWaste_selfAgreement`, `sendWaste_termination`, and
  `sendWaste_isOptimumSBA`: optimality of `P^\send` with respect to `\exchange^\send`.
-/

namespace Papers.arxiv_2511_22380

public section

/-! ### SendWaste Information Exchange (`\exchange^\send`) -/

/-- Nonfailed local state `⟨W_i, h_i, d_i, m, v_i⟩` in SendWaste (`sec:send`, L1245–1259). -/
@[ext]
structure SendWasteState : Type where
  /-- Set `W_i` of distinct initial values seen so far. -/
  vals : Finset (Fin 2)
  /-- Number `h_i` of messages missing from the last round (`0` initially). -/
  missing : ℕ
  /-- Local waste estimate `d_i` (`0` initially). -/
  wasteEst : ℕ
  /-- Current round number `m`. -/
  time : ℕ
  /-- Initial value `v_i` of the owning agent. -/
  initVal : Fin 2
  deriving DecidableEq

/-- The SendWaste information-exchange protocol `\exchange^\send`
(`sec:send`, lines 1245–1274). -/
def sendWasteExchange (n : ℕ) :
    Exchange n (fun _ ↦ SendWasteState) (fun _ ↦ Finset (Fin 2) × ℕ) :=
  fun _ ↦
    { init := fun v ↦ ⟨{v}, 0, 0, 0, v⟩
      init_injective := fun _ _ h ↦ by injection h
      time := SendWasteState.time
      time_init := fun _ ↦ rfl
      send := fun s _ _ ↦ some (s.vals, s.wasteEst)
      update := fun s _ recv ↦
        let vals' := s.vals ∪ Finset.univ.biUnion fun j : Fin n ↦ ((recv j).map Prod.fst).getD ∅
        let h' := (Finset.univ.filter fun j : Fin n ↦ (recv j).isNone).card
        let maxRecv := Finset.univ.sup fun j : Fin n ↦ ((recv j).map Prod.snd).getD 0
        let d' := max (max s.wasteEst maxRecv) (h' - (s.time + 1))
        ⟨vals', h', d', s.time + 1, s.initVal⟩
      time_update := fun _ _ _ ↦ rfl }

/-- Initial state in `sendWasteExchange`. -/
@[simp]
theorem sendWasteExchange_init (n : ℕ) (i : Fin n) (v : Fin 2) :
    (sendWasteExchange n i).init v = ⟨{v}, 0, 0, 0, v⟩ := by rfl

/-- Sent message in `sendWasteExchange`. -/
@[simp]
theorem sendWasteExchange_send (n : ℕ) (i : Fin n) (s : SendWasteState) (a : Action) (j : Fin n) :
    (sendWasteExchange n i).send s a j = some (s.vals, s.wasteEst) := by rfl

/-- State update in `sendWasteExchange`. -/
@[simp]
theorem sendWasteExchange_update (n : ℕ) (i : Fin n) (s : SendWasteState) (a : Action)
    (recv : Fin n → Option (Finset (Fin 2) × ℕ)) :
    (sendWasteExchange n i).update s a recv =
      ⟨s.vals ∪ Finset.univ.biUnion fun j : Fin n ↦ ((recv j).map Prod.fst).getD ∅,
       (Finset.univ.filter fun j : Fin n ↦ (recv j).isNone).card,
       max (max s.wasteEst (Finset.univ.sup fun j : Fin n ↦ ((recv j).map Prod.snd).getD 0))
         ((Finset.univ.filter fun j : Fin n ↦ (recv j).isNone).card - (s.time + 1)),
       s.time + 1, s.initVal⟩ := by rfl

/-- `sendWasteExchange` does not transmit information about actions. -/
theorem sendWasteExchange_actionIndependent (n : ℕ) : (sendWasteExchange n).ActionIndependent := by
  rw [Exchange.actionIndependent_iff]
  intro _ _ _ _
  exact ⟨rfl, fun _ ↦ rfl⟩

/-! ### Adversary-Only Waste Estimate `sendWasteEst` and `maxWasteEst` -/

/-- Local waste estimate `d_i(r, m)` computed purely from the adversary `F`:
`0` at `m = 0`, and at round `m + 1` the maximum of the previous estimate `d_i(r, m)`, all
delivered estimates `d_j(r, m)`, and `h_i(r, m + 1) - (m + 1)`. -/
def sendWasteEst {n t : ℕ} (F : Adversary n t) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | m + 1, i =>
    max (max (sendWasteEst F m i)
      ((Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).sup fun j ↦ sendWasteEst F m j))
      (missingCount F (m + 1) i - (m + 1))

/-- At time `0`, `sendWasteEst F 0 i = 0`. -/
@[simp]
theorem sendWasteEst_zero {n t : ℕ} (F : Adversary n t) (i : Fin n) :
    sendWasteEst F 0 i = 0 := by rfl

/-- Step recurrence for `sendWasteEst`. -/
theorem sendWasteEst_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    sendWasteEst F (m + 1) i =
      max (max (sendWasteEst F m i)
        ((Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).sup
          fun j ↦ sendWasteEst F m j))
        (missingCount F (m + 1) i - (m + 1)) := by rfl

/-- `sendWasteEst` is monotonically non-decreasing in `m`. -/
theorem sendWasteEst_mono {n t : ℕ} (F : Adversary n t) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : Fin n) :
    sendWasteEst F m₁ i ≤ sendWasteEst F m₂ i := by
  induction hle with
  | refl => exact le_refl _
  | @step k _ ih =>
    rw [sendWasteEst_succ F]
    exact le_trans ih (le_trans (le_max_left _ _) (le_max_left _ _))

/-- If `F.deliver m j i = true`, then `sendWasteEst F m j ≤ sendWasteEst F (m + 1) i`. -/
theorem sendWasteEst_le_of_deliver {n t : ℕ} (F : Adversary n t) {m : ℕ} {j i : Fin n}
    (hdel : F.deliver m j i = true) :
    sendWasteEst F m j ≤ sendWasteEst F (m + 1) i := by
  rw [sendWasteEst_succ]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  exact Finset.le_sup (f := fun x ↦ sendWasteEst F m x) (by simp [hdel])

/-- `missingCount F (m + 1) i - (m + 1) ≤ sendWasteEst F (m + 1) i`. -/
theorem missingCount_sub_le_sendWasteEst {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    missingCount F (m + 1) i - (m + 1) ≤ sendWasteEst F (m + 1) i := by
  rw [sendWasteEst_succ F]
  exact le_max_right _ _

/-- In a failure-free run, `sendWasteEst` is always `0`. -/
@[simp]
theorem sendWasteEst_failureFree (n t m : ℕ) (i : Fin n) :
    sendWasteEst (Adversary.failureFree n t) m i = 0 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have hsup : ((Finset.univ.filter fun j : Fin n ↦
        (Adversary.failureFree n t).deliver m j i = true).sup
        fun j ↦ sendWasteEst (Adversary.failureFree n t) m j) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro j _
      simp [ih j]
    rw [sendWasteEst_succ, ih i, hsup, missingCount_failureFree]
    simp

/-- Maximum waste estimate `d_\N(r, m) = max_{i ∈ \N(r, m)} d_i(r, m)` (`sec:send`, L1292–1294). -/
def maxWasteEst {n t : ℕ} (F : Adversary n t) (m : ℕ) : ℕ :=
  (F.nonfailed m).sup fun i ↦ sendWasteEst F m i

/-- For any `i ∈ F.nonfailed m`, `sendWasteEst F m i ≤ maxWasteEst F m`. -/
theorem sendWasteEst_le_maxWasteEst {n t : ℕ} (F : Adversary n t) {m : ℕ} {i : Fin n}
    (hi : i ∈ F.nonfailed m) : sendWasteEst F m i ≤ maxWasteEst F m :=
  Finset.le_sup (f := fun x ↦ sendWasteEst F m x) hi

/-- When `t < n`, `maxWasteEst F m` is attained by some `i ∈ F.nonfailed m`. -/
theorem exists_sendWasteEst_eq_maxWasteEst {n t : ℕ} (ht : t < n) (F : Adversary n t) (m : ℕ) :
    ∃ i ∈ F.nonfailed m, sendWasteEst F m i = maxWasteEst F m := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image (F.nonfailed m) (fun x ↦ sendWasteEst F m x) (F.nonfailed_nonempty ht m)
  refine ⟨i, hi, le_antisymm (sendWasteEst_le_maxWasteEst F hi) ?_⟩
  exact Finset.sup_le fun j hj ↦ hmax j hj

private theorem sw_mem_nonfailed_of_deliver_true {n t : ℕ} {F : Adversary n t} {m : ℕ}
    {k i : Fin n} (hki : F.deliver m k i = true) : k ∈ F.nonfailed m := by
  rw [F.mem_nonfailed]
  by_contra hne
  have hdrop := F.deliver_eq_false_of_isAlive_false (j := i) (Bool.eq_false_iff.mpr hne)
  simp [hdrop] at hki

/-- Exact state characterization of `sendWasteExchange` at every nonfailed point `(r, m)`:
`r_i(m) = ⟨W_i(r, m), h_i(r, m), d_i(r, m), m, r.initVal i⟩`. -/
theorem sendWasteExchange_state_eq {n t : ℕ} (r : RunId n t) (m : ℕ) (i : Fin n)
    (hi : i ∈ r.adv.nonfailed m) :
    exchangeState (sendWasteExchange n) r m i =
      some ⟨floodVals r m i, missingCount r.adv m i, sendWasteEst r.adv m i, m, r.initVal i⟩ := by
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
    simp only [hdel_ii, Bool.true_eq_false, ↓reduceIte, sendWasteExchange_send,
      sendWasteExchange_update]
    have hrecv_eq : ∀ (f : Fin n → Option (Finset (Fin 2) × ℕ)),
        (∀ j, f j = if r.adv.deliver m j i = true then
          match runState (sendWasteExchange n) DecisionProtocol.noop r m j with
          | none => none
          | some sj => some (sj.vals, sj.wasteEst)
        else none) →
        (Finset.univ.filter fun j : Fin n ↦ (f j).isNone = true).card =
          missingCount r.adv (m + 1) i ∧
        (Finset.univ.sup fun j : Fin n ↦ ((f j).map Prod.snd).getD 0) =
          (Finset.univ.filter fun j : Fin n ↦ r.adv.deliver m j i = true).sup
            fun j ↦ sendWasteEst r.adv m j := by
      intro f hf
      constructor
      · rw [missingCount_succ]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf k]
        by_cases hki : r.adv.deliver m k i = true
        · have hst_k := ih k (sw_mem_nonfailed_of_deliver_true hki)
          rw [exchangeState_eq_runState] at hst_k
          simp [hki, hst_k]
        · have hkf : r.adv.deliver m k i = false := Bool.eq_false_iff.mpr hki
          simp [hkf]
      · apply le_antisymm
        · apply Finset.sup_le
          intro j _
          rw [hf j]
          by_cases hji : r.adv.deliver m j i = true
          · have hst_j := ih j (sw_mem_nonfailed_of_deliver_true hji)
            rw [exchangeState_eq_runState] at hst_j
            simp only [hji, ↓reduceIte, hst_j, Option.map_some, Option.getD_some]
            exact Finset.le_sup (f := fun x ↦ sendWasteEst r.adv m x) (by simp [hji])
          · simp [hji]
        · apply Finset.sup_le
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hst_j := ih j (sw_mem_nonfailed_of_deliver_true hj)
          rw [exchangeState_eq_runState] at hst_j
          refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
          simp [hf j, hj, hst_j]
    congr 1; congr 1
    · rw [floodVals_succ r m i hi]
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro (hv | ⟨k, hk⟩)
        · exact ⟨i, hdel_ii, hv⟩
        · by_cases hki : r.adv.deliver m k i = true
          · simp only [hki, ↓reduceIte] at hk
            have hst_k := ih k (sw_mem_nonfailed_of_deliver_true hki)
            rw [exchangeState_eq_runState] at hst_k
            simp only [hst_k, Option.map_some, Option.getD_some] at hk
            exact ⟨k, hki, hk⟩
          · simp [hki] at hk
      · rintro ⟨k, hki, hvk⟩
        right; refine ⟨k, ?_⟩
        simp only [hki, ↓reduceIte]
        have hst_k := ih k (sw_mem_nonfailed_of_deliver_true hki)
        rw [exchangeState_eq_runState] at hst_k
        simpa [hst_k] using hvk
    · exact (hrecv_eq _ (fun j ↦ by
        split_ifs
        · cases runState (sendWasteExchange n) DecisionProtocol.noop r m j <;> rfl
        · rfl)).1
    · rw [(hrecv_eq _ (fun j ↦ by
        split_ifs
        · cases runState (sendWasteExchange n) DecisionProtocol.noop r m j <;> rfl
        · rfl)).1, (hrecv_eq _ (fun j ↦ by
        split_ifs
        · cases runState (sendWasteExchange n) DecisionProtocol.noop r m j <;> rfl
        · rfl)).2, sendWasteEst_succ]

/-! ### Backward Direction: Origin Lemma and Common-Knowledge Uniformity -/

/-- Any positive local waste estimate `d = sendWasteEst F m i > 0` (`i ∈ F.nonfailed m`) originates
at some round `1 ≤ k ≤ m` with `d ≤ (F.crashedBy k).card - k` and persists along a causal chain
of nonfailed agents at every intermediate round `k ≤ s ≤ m`. -/
theorem sendWasteEst_origin {n t : ℕ} (F : Adversary n t) :
    ∀ (m : ℕ) (i : Fin n), i ∈ F.nonfailed m → 0 < sendWasteEst F m i →
      ∃ k, 1 ≤ k ∧ k ≤ m ∧ sendWasteEst F m i ≤ (F.crashedBy k).card - k ∧
        ∀ s, k ≤ s → s ≤ m → ∃ y ∈ F.nonfailed s, sendWasteEst F m i ≤ sendWasteEst F s y := by
  intro m
  induction m with
  | zero => intro i _ hpos; simp at hpos
  | succ m ih =>
    intro i hi hpos
    have hi_m : i ∈ F.nonfailed m := F.nonfailed_anti (Nat.le_succ m) hi
    set d := sendWasteEst F (m + 1) i
    have hd_eq : d = max (max (sendWasteEst F m i)
        ((Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).sup
          fun j ↦ sendWasteEst F m j))
        (missingCount F (m + 1) i - (m + 1)) := sendWasteEst_succ F m i
    rcases max_choice (max (sendWasteEst F m i)
        ((Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).sup
          fun j ↦ sendWasteEst F m j))
        (missingCount F (m + 1) i - (m + 1)) with hL | hR
    · have hdL : d = max (sendWasteEst F m i)
          ((Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).sup
            fun j ↦ sendWasteEst F m j) := hd_eq.trans hL
      rcases max_choice (sendWasteEst F m i)
          ((Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).sup
            fun j ↦ sendWasteEst F m j) with hLL | hLR
      · have hdeq : d = sendWasteEst F m i := hdL.trans hLL
        obtain ⟨k, hk1, hkm, hcr, hch⟩ := ih i hi_m (hdeq ▸ hpos)
        refine ⟨k, hk1, Nat.le_succ_of_le hkm, hdeq ▸ hcr, fun s hks hsm ↦ ?_⟩
        by_cases hsm' : s ≤ m
        · obtain ⟨y, hy, hle⟩ := hch s hks hsm'
          exact ⟨y, hy, hdeq ▸ hle⟩
        · have hs_eq : s = m + 1 := by omega
          subst hs_eq
          exact ⟨i, hi, le_refl _⟩
      · have hdsup : d = (Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).sup
            fun j ↦ sendWasteEst F m j := hdL.trans hLR
        have hne : (Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).Nonempty := by
          refine ⟨i, ?_⟩
          have hdel_ii : F.deliver m i i = true := by
            have := (F.mem_nonfailed (m + 1) i).mp hi
            rwa [F.isAlive_succ] at this
          simp [hdel_ii]
        obtain ⟨j, hjf, hjmax⟩ :=
          Finset.exists_max_image _ (fun x ↦ sendWasteEst F m x) hne
        have hdj : d = sendWasteEst F m j := by
          rw [hdsup]
          exact le_antisymm (Finset.sup_le fun x hx ↦ hjmax x hx)
            (Finset.le_sup (f := fun x ↦ sendWasteEst F m x) hjf)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjf
        have hj_nf : j ∈ F.nonfailed m := sw_mem_nonfailed_of_deliver_true hjf
        obtain ⟨k, hk1, hkm, hcr, hch⟩ := ih j hj_nf (hdj ▸ hpos)
        refine ⟨k, hk1, Nat.le_succ_of_le hkm, hdj ▸ hcr, fun s hks hsm ↦ ?_⟩
        by_cases hsm' : s ≤ m
        · obtain ⟨y, hy, hle⟩ := hch s hks hsm'
          exact ⟨y, hy, hdj ▸ hle⟩
        · have hs_eq : s = m + 1 := by omega
          subst hs_eq
          exact ⟨i, hi, le_refl _⟩
    · have hdR : d = missingCount F (m + 1) i - (m + 1) := hd_eq.trans hR
      refine ⟨m + 1, Nat.succ_pos m, le_refl _, ?_, fun s hks hsm ↦ ?_⟩
      · rw [hdR]
        exact Nat.sub_le_sub_right (missingCount_le_card_crashedBy F (m + 1) i) (m + 1)
      · have hs_eq : s = m + 1 := by omega
        subst hs_eq
        exact ⟨i, hi, le_refl _⟩

/-- **SendWaste uniformity theorem**: if some `i ∈ r.adv.nonfailed m` satisfies
`min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i`, then ALL nonfailed agents at time `m` have
identical `floodVals` AND satisfy `sendWasteEst r.adv m i ≤ sendWasteEst r.adv m j` (hence also
satisfy the stopping condition). -/
theorem sendWaste_uniform_of_cond {n t : ℕ} (r : RunId n t) {m : ℕ} {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m)
    (hcond : min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i) :
    (∀ a ∈ r.adv.nonfailed m, ∀ b ∈ r.adv.nonfailed m, floodVals r m a = floodVals r m b) ∧
    (∀ j ∈ r.adv.nonfailed m, sendWasteEst r.adv m i ≤ sendWasteEst r.adv m j) := by
  by_cases hd0 : sendWasteEst r.adv m i = 0
  · rw [hd0, add_zero] at hcond
    exact ⟨fun a ha b hb ↦ floodVals_eq_of_ge_min r hcond ha hb, fun _ _ ↦ by omega⟩
  · have hdpos : 0 < sendWasteEst r.adv m i := Nat.pos_of_ne_zero hd0
    obtain ⟨k, hk1, hkm, hcr_sub, hchain⟩ := sendWasteEst_origin r.adv m i hi hdpos
    have hcr_k : k + sendWasteEst r.adv m i ≤ (r.adv.crashedBy k).card := by omega
    rcases r.adv.exists_noNewCrash_or_card_crashedBy_ge k (m - k) with
        ⟨s, hks, hsm, hno⟩ | hcr_m
    · have hsm' : s ≤ m := by omega
      have hclean : r.adv.CleanRound s := r.adv.cleanRound_of_noNewCrash hno
      have hvals_s : ∀ a ∈ r.adv.nonfailed s, ∀ b ∈ r.adv.nonfailed s,
          floodVals r s a = floodVals r s b :=
        fun a ha b hb ↦ lynch_lem1 r s hclean ha hb
      have hvals_m : ∀ a ∈ r.adv.nonfailed m, ∀ b ∈ r.adv.nonfailed m,
          floodVals r m a = floodVals r m b := fun a ha b hb ↦ by
        rw [lynch_lem2_stable r s hvals_s m hsm' a ha, lynch_lem2_stable r s hvals_s m hsm' b hb]
        exact hvals_s a (r.adv.nonfailed_anti hsm' ha) b (r.adv.nonfailed_anti hsm' hb)
      refine ⟨hvals_m, fun j hj ↦ ?_⟩
      obtain ⟨y, hy_s1, hdy⟩ := hchain (s - 1) (by omega) (by omega)
      have hs_eq : s = (s - 1) + 1 := by omega
      have hy_s : y ∈ r.adv.nonfailed s := by
        by_contra hnot
        have hcr_s : y ∈ r.adv.crashedBy s := by
          rw [r.adv.mem_crashedBy]
          exact Bool.eq_false_iff.mpr (fun hal ↦ hnot ((r.adv.mem_nonfailed s y).mpr hal))
        have hcr_prev : y ∈ r.adv.crashedBy (s - 1) := by
          have := ((r.adv.noNewCrash_iff s).mp hno).2
          rwa [← this]
        have hal_prev : r.adv.isAlive (s - 1) y = true := (r.adv.mem_nonfailed (s - 1) y).mp hy_s1
        have hdead_prev : r.adv.isAlive (s - 1) y = false :=
          (r.adv.mem_crashedBy (s - 1) y).mp hcr_prev
        rw [hdead_prev] at hal_prev; cases hal_prev
      have hdel_yj : r.adv.deliver (s - 1) y j = true := by
        have hal_s : r.adv.isAlive ((s - 1) + 1) y = true := by
          rw [← hs_eq]; exact (r.adv.mem_nonfailed s y).mp hy_s
        exact r.adv.deliver_eq_true_of_isAlive_succ hal_s
      have hle_s : sendWasteEst r.adv m i ≤ sendWasteEst r.adv s j := by
        rw [hs_eq]
        exact le_trans hdy (sendWasteEst_le_of_deliver r.adv hdel_yj)
      exact le_trans hle_s (sendWasteEst_mono r.adv hsm' j)
    · have hkm_eq : k + (m - k) = m := by omega
      rw [hkm_eq] at hcr_m
      have hle_t := r.adv.card_crashedBy_le m
      have hcr_ge : n - 1 ≤ (r.adv.crashedBy m).card := by omega
      have hsum := r.adv.card_nonfailed_add_card_crashedBy m
      have hnf_le1 : (r.adv.nonfailed m).card ≤ 1 := by omega
      have heq_i : ∀ x ∈ r.adv.nonfailed m, x = i :=
        fun x hx ↦ Finset.card_le_one.mp hnf_le1 x hx i hi
      exact ⟨fun a ha b hb ↦ by rw [heq_i a ha, heq_i b hb],
             fun j hj ↦ by rw [heq_i j hj]⟩

/-- Equivalence of local and group stopping conditions in SendWaste: under `t < n`, for any
`i ∈ r.adv.nonfailed m`, `min (t + 1) (n - 1) ≤ m + maxWasteEst r.adv m` iff
`min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i`. -/
theorem maxWasteEst_cond_iff_local {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) :
    min (t + 1) (n - 1) ≤ m + maxWasteEst r.adv m ↔
      min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i := by
  constructor
  · intro hge
    obtain ⟨j, hj, hjeq⟩ := exists_sendWasteEst_eq_maxWasteEst ht r.adv m
    have hcond_j : min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m j := hjeq.symm ▸ hge
    have hle := (sendWaste_uniform_of_cond r hj hcond_j).2 i hi
    omega
  · intro hge
    have hle := sendWasteEst_le_maxWasteEst r.adv hi
    omega

/-- Per-value common-knowledge characterization for `sendWasteExchange` when the stopping
condition holds (`min (t + 1) (n - 1) ≤ m + maxWasteEst r.adv m`). -/
theorem sendWaste_ck_val_iff_of_cond {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) (hcond : min (t + 1) (n - 1) ≤ m + maxWasteEst r.adv m)
    (v : Fin 2) :
    CommonKnowledge (sendWasteExchange n) DecisionProtocol.noop (existsInitVal v) r m ↔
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
        obtain ⟨a, ha⟩ :=
          (existsInitVal_iff x r' m).mp (mem_floodVals_imp_existsInitVal r' m i hx)
        exact ha.symm
      · intro hx
        exact hx ▸ initVal_mem_floodVals r' m i hi
    have hind : Indist (sendWasteExchange n) DecisionProtocol.noop i r m r' m := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          sendWasteExchange_state_eq r m i hi, sendWasteExchange_state_eq r' m i hi]
      simp [r', hW, hW', hvi]
    have hex := (commonKnowledge_iff_nConnected (sendWasteExchange n) DecisionProtocol.noop ht
      (existsInitVal v) r m).mp hck r' m (NConnected.of_step (NStep.mk i hi hind))
    obtain ⟨j, hj⟩ := (existsInitVal_iff v r' m).mp hex
    exact flipVal_ne v hj
  · intro hv
    rw [commonKnowledge_iff_nConnected (sendWasteExchange n) DecisionProtocol.noop ht]
    let W₀ : Finset (Fin 2) := floodVals r m i
    have hcond_i : min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i :=
      (maxWasteEst_cond_iff_local ht r m hi).mp hcond
    have hunif0 : ∀ j ∈ r.adv.nonfailed m,
        floodVals r m j = W₀ ∧ min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m j := fun j hj ↦
      ⟨(sendWaste_uniform_of_cond r hi hcond_i).1 j hj i hi,
       by have := (sendWaste_uniform_of_cond r hi hcond_i).2 j hj; omega⟩
    have hprop : ∀ (steps : ℕ) (r₁ r₂ : RunId n t) (m₁ m₂ : ℕ),
        m₁ = m →
        (∀ j ∈ r₁.adv.nonfailed m₁,
          floodVals r₁ m₁ j = W₀ ∧ min (t + 1) (n - 1) ≤ m₁ + sendWasteEst r₁.adv m₁ j) →
        NReach (sendWasteExchange n) DecisionProtocol.noop steps r₁ m₁ r₂ m₂ →
        m₂ = m ∧ ∀ j ∈ r₂.adv.nonfailed m₂,
          floodVals r₂ m₂ j = W₀ ∧ min (t + 1) (n - 1) ≤ m₂ + sendWasteEst r₂.adv m₂ j := by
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
            (nStep_iff (sendWasteExchange n) DecisionProtocol.noop _ _ _ _).mp hstep
          have hmMid : m₁ = mMid := hind.time_eq ha
          rw [← hmMid] at hind hrest
          rw [hm1] at hind ha hrest hunif
          have haMid : a ∈ rMid.adv.nonfailed m := hind.mem_nonfailed ha
          have hst_eq :=
            (indist_iff (sendWasteExchange n) DecisionProtocol.noop a _ _ _ _).mp hind
          rw [← exchangeState_eq_runState, ← exchangeState_eq_runState,
              sendWasteExchange_state_eq r₁ m a ha, sendWasteExchange_state_eq rMid m a haMid,
              Option.some.injEq] at hst_eq
          have hWa : floodVals rMid m a = W₀ :=
            (congrArg SendWasteState.vals hst_eq).symm.trans (hunif a ha).1
          have hda : sendWasteEst rMid.adv m a = sendWasteEst r₁.adv m a :=
            (congrArg SendWasteState.wasteEst hst_eq).symm
          have hcond_a : min (t + 1) (n - 1) ≤ m + sendWasteEst rMid.adv m a :=
            hda.symm ▸ (hunif a ha).2
          have hunifMid : ∀ j ∈ rMid.adv.nonfailed m,
              floodVals rMid m j = W₀ ∧ min (t + 1) (n - 1) ≤ m + sendWasteEst rMid.adv m j :=
            fun j hj ↦
              ⟨((sendWaste_uniform_of_cond rMid haMid hcond_a).1 j hj a haMid).trans hWa,
               by have := (sendWaste_uniform_of_cond rMid haMid hcond_a).2 j hj; omega⟩
          exact ih rMid r₂ m m₂ rfl hunifMid hrest
    intro r' m' hconn
    obtain ⟨steps, hreach⟩ := (nConnected_iff _ _ _ _ _ _).mp hconn
    obtain ⟨hmEq, hunif'⟩ := hprop steps r r' m m' rfl hunif0 hreach
    rw [hmEq] at hunif' ⊢
    obtain ⟨j, hj⟩ := r'.adv.nonfailed_nonempty ht m'
    rw [hmEq] at hj
    exact mem_floodVals_imp_existsInitVal r' m j ((hunif' j hj).1.symm ▸ hv)

/-! ### Forward Direction: 3-Step Jump to a Failure-Free Run -/

/-- Auxiliary helper: pick a subset `S' ⊆ S` of exact cardinality `k ≤ S.card`. -/
private theorem exists_subset_card_eq {α : Type*} (S : Finset α) {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k :=
  Finset.exists_subset_card_eq hk

/-- **Forward 3-step jump** in SendWaste: if `i ∈ r.adv.nonfailed m` and
`m + maxWasteEst r.adv m < min (t + 1) (n - 1)`, then `(r, m)` is `N`-connected (in at most 3
steps) to a failure-free run at time `m`. -/
private theorem sendWaste_nConnected_failureFree {n t : ℕ} (r : RunId n t) (m : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) (hlt : m + maxWasteEst r.adv m < min (t + 1) (n - 1)) :
    ∃ r_ff : RunId n t, r_ff.adv.IsFailureFree ∧
      NConnected (sendWasteExchange n) DecisionProtocol.noop r m r_ff m := by
  cases m with
  | zero =>
    let r_ff : RunId n t := ⟨r.initVal, Adversary.failureFree n t⟩
    have hi_ff : i ∈ r_ff.adv.nonfailed 0 :=
      (r_ff.adv.mem_nonfailed 0 i).mpr (r_ff.adv.isAlive_zero i)
    have hind : Indist (sendWasteExchange n) DecisionProtocol.noop i r 0 r_ff 0 := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          sendWasteExchange_state_eq r 0 i hi, sendWasteExchange_state_eq r_ff 0 i hi_ff]
      simp [r_ff]
    exact ⟨r_ff, Adversary.failureFree_isFailureFree n t, NConnected.of_step (NStep.mk i hi hind)⟩
  | succ m₀ =>
    set d := sendWasteEst r.adv (m₀ + 1) i
    set h := missingCount r.adv (m₀ + 1) i
    have hd_le_max : d ≤ maxWasteEst r.adv (m₀ + 1) := sendWasteEst_le_maxWasteEst r.adv hi
    have hmd_t : (m₀ + 1) + d ≤ t := by omega
    have hmd_n : (m₀ + 1) + d + 2 ≤ n := by omega
    have hh_le_md : h ≤ (m₀ + 1) + d := by
      have := missingCount_sub_le_sendWasteEst r.adv m₀ i
      omega
    let M_i : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ r.adv.deliver m₀ a i = false
    have hM_card : M_i.card = h := by dsimp only [h]; rw [missingCount_succ]
    have hi_not_M : i ∉ M_i := by
      have hdel_ii : r.adv.deliver m₀ i i = true := by
        have := (r.adv.mem_nonfailed (m₀ + 1) i).mp hi
        rwa [r.adv.isAlive_succ] at this
      simp [M_i, hdel_ii]
    have hcr_sub_M : r.adv.crashedBy m₀ ⊆ M_i := by
      intro a ha
      rw [r.adv.mem_crashedBy] at ha
      simp only [M_i, Finset.mem_filter, Finset.mem_univ, true_and]
      exact r.adv.deliver_eq_false_of_isAlive_false ha
    -- Pick `E ⊆ univ \ (M_i ∪ {i})` of size `(m₀ + 1) + d - h` and `j ∈ univ \ (M_i ∪ E ∪ {i})`
    let rest₁ : Finset (Fin n) := Finset.univ \ (M_i ∪ {i})
    have hrest₁_card : (m₀ + 1) + d - h + 1 ≤ rest₁.card := by
      have hdisj : Disjoint M_i {i} := by simp [hi_not_M]
      have hc : (M_i ∪ {i}).card = h + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hM_card, Finset.card_singleton]
      have hdiff : rest₁.card = (Finset.univ : Finset (Fin n)).card - (M_i ∪ {i}).card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hdiff
      omega
    obtain ⟨E, hE_sub, hE_card⟩ :=
      exists_subset_card_eq rest₁ (by omega : (m₀ + 1) + d - h ≤ rest₁.card)
    have hdisj_ME : Disjoint M_i E := by
      rw [Finset.disjoint_left]
      intro a haM haE
      exact (Finset.mem_sdiff.mp (hE_sub haE)).2 (Finset.mem_union_left _ haM)
    have hi_not_E : i ∉ E := fun h ↦
      (Finset.mem_sdiff.mp (hE_sub h)).2 (Finset.mem_union_right _ (Finset.mem_singleton_self i))
    have hME_card : (M_i ∪ E).card = (m₀ + 1) + d := by
      rw [Finset.card_union_of_disjoint hdisj_ME, hM_card, hE_card]; omega
    let rest₂ : Finset (Fin n) := Finset.univ \ (M_i ∪ E ∪ {i})
    have hrest₂_ne : rest₂.Nonempty := by
      rw [← Finset.card_pos]
      have hdisj_i : Disjoint (M_i ∪ E) {i} := by simp [hi_not_M, hi_not_E]
      have hc : (M_i ∪ E ∪ {i}).card = (m₀ + 1) + d + 1 := by
        rw [Finset.card_union_of_disjoint hdisj_i, hME_card, Finset.card_singleton]
      have hdiff : rest₂.card = (Finset.univ : Finset (Fin n)).card - (M_i ∪ E ∪ {i}).card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hdiff
      omega
    obtain ⟨j, hj_rest₂⟩ := hrest₂_ne
    have hj_not_M : j ∉ M_i := fun h ↦
      (Finset.mem_sdiff.mp hj_rest₂).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hj_not_E : j ∉ E := fun h ↦
      (Finset.mem_sdiff.mp hj_rest₂).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hji : j ≠ i := fun h ↦
      (Finset.mem_sdiff.mp hj_rest₂).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
    -- **Step 1**: `F₁` agrees with `r.adv` for `< m₀`, drops `M_i` silently and `E` to `j` at `m₀`
    let F₁ : Adversary n t :=
      { deliver := fun k a b ↦
          if k < m₀ then r.adv.deliver k a b
          else if k = m₀ then
            if a ∈ M_i then false
            else if a ∈ E then decide (b ≠ j ∧ b ≠ a)
            else true
          else if a ∈ M_i ∪ E then false else true
        crash_of_drop := fun k a b hdrop ↦ by
          by_cases hlt : k < m₀
          · simp only [hlt, ↓reduceIte] at hdrop ⊢
            exact r.adv.crash_of_drop k a b hdrop
          · by_cases heq : k = m₀
            · simp only [heq, ↓reduceIte] at hdrop ⊢
              by_cases haM : a ∈ M_i
              · simp [haM]
              · by_cases haE : a ∈ E
                · simp [haM, haE]
                · simp [haM, haE] at hdrop
            · simp only [hlt, heq, ↓reduceIte] at hdrop ⊢
              by_cases haME : a ∈ M_i ∪ E
              · simp [haME]
              · simp [haME] at hdrop
        stay_crashed := fun k k' a b hkk' hdrop ↦ by
          by_cases hk'_lt : k' < m₀
          · have hk_lt : k < m₀ := lt_trans hkk' hk'_lt
            simp only [hk_lt, hk'_lt, ↓reduceIte] at hdrop ⊢
            exact r.adv.stay_crashed k k' a b hkk' hdrop
          · have ha_in : a ∈ M_i ∪ E := by
              by_cases hk_lt : k < m₀
              · simp only [hk_lt, ↓reduceIte] at hdrop
                have hcr : a ∈ r.adv.crashedBy m₀ := by
                  apply r.adv.crashedBy_mono (by omega : k + 1 ≤ m₀)
                  rw [r.adv.mem_crashedBy, r.adv.isAlive_succ]
                  exact hdrop
                exact Finset.mem_union_left _ (hcr_sub_M hcr)
              · by_cases hk_eq : k = m₀
                · simp only [hk_eq, ↓reduceIte] at hdrop
                  by_cases haM : a ∈ M_i
                  · exact Finset.mem_union_left _ haM
                  · by_cases haE : a ∈ E
                    · exact Finset.mem_union_right _ haE
                    · simp [haM, haE] at hdrop
                · simp only [hk_lt, hk_eq, ↓reduceIte] at hdrop
                  by_cases haME : a ∈ M_i ∪ E
                  · exact haME
                  · simp [haME] at hdrop
            by_cases hk'_eq : k' = m₀
            · have hk_lt : k < m₀ := by omega
              simp only [hk_lt, ↓reduceIte] at hdrop
              have hcr : a ∈ r.adv.crashedBy m₀ := by
                apply r.adv.crashedBy_mono (by omega : k + 1 ≤ m₀)
                rw [r.adv.mem_crashedBy, r.adv.isAlive_succ]
                exact hdrop
              have haM : a ∈ M_i := hcr_sub_M hcr
              simp [hk'_eq, haM]
            · simp [hk'_lt, hk'_eq, ha_in]
        card_faulty_le := fun S hS ↦ by
          have hsub : S ⊆ M_i ∪ E := by
            intro a ha
            obtain ⟨k, hk⟩ := hS a ha
            by_cases hlt : k < m₀
            · simp only [hlt, ↓reduceIte] at hk
              have hcr : a ∈ r.adv.crashedBy m₀ := by
                apply r.adv.crashedBy_mono (by omega : k + 1 ≤ m₀)
                rw [r.adv.mem_crashedBy, r.adv.isAlive_succ]
                exact hk
              exact Finset.mem_union_left _ (hcr_sub_M hcr)
            · by_cases heq : k = m₀
              · simp only [heq, ↓reduceIte] at hk
                by_cases haM : a ∈ M_i
                · exact Finset.mem_union_left _ haM
                · by_cases haE : a ∈ E
                  · exact Finset.mem_union_right _ haE
                  · simp [haM, haE] at hk
              · simp only [hlt, heq, ↓reduceIte] at hk
                by_cases haME : a ∈ M_i ∪ E
                · exact haME
                · simp [haME] at hk
          have hcard := Finset.card_le_card hsub
          rw [hME_card] at hcard
          exact le_trans hcard hmd_t }
    let r₁ : RunId n t := ⟨r.initVal, F₁⟩
    -- Through time `m₀`, `F₁` and `r.adv` are completely identical
    have hF1_lt : ∀ k < m₀, ∀ a b, F₁.deliver k a b = r.adv.deliver k a b := fun k hk a b ↦ by
      simp [F₁, hk]
    have hF1_alive_le : ∀ k ≤ m₀, ∀ a, F₁.isAlive k a = r.adv.isAlive k a := by
      intro k hk a
      cases k with
      | zero => simp
      | succ k' => simp [Adversary.isAlive_succ, hF1_lt k' (by omega)]
    have hF1_W_le : ∀ k ≤ m₀, ∀ a ∈ r.adv.nonfailed k, floodVals r₁ k a = floodVals r k a := by
      intro k
      induction k with
      | zero => intro _ a _; simp [r₁]
      | succ k' ih =>
        intro hk a ha
        have ha1 : a ∈ F₁.nonfailed (k' + 1) := by
          rw [F₁.mem_nonfailed, hF1_alive_le (k' + 1) hk]
          exact (r.adv.mem_nonfailed (k' + 1) a).mp ha
        rw [floodVals_succ r₁ k' a ha1, floodVals_succ r k' a ha]
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hxdel, hxv⟩
          have hxdel' : r.adv.deliver k' x a = true := by
            rwa [← hF1_lt k' (by omega)]
          have hx_nf : x ∈ r.adv.nonfailed k' := sw_mem_nonfailed_of_deliver_true hxdel'
          exact ⟨x, hxdel', ih (by omega) x hx_nf ▸ hxv⟩
        · rintro ⟨x, hxdel, hxv⟩
          have hx_nf : x ∈ r.adv.nonfailed k' := sw_mem_nonfailed_of_deliver_true hxdel
          exact ⟨x, by simpa [r₁, hF1_lt k' (by omega)] using hxdel,
            (ih (by omega) x hx_nf).symm ▸ hxv⟩
    have hF1_miss_le : ∀ k ≤ m₀, ∀ a, missingCount F₁ k a = missingCount r.adv k a := by
      intro k hk a
      cases k with
      | zero => simp
      | succ k' =>
        rw [missingCount_succ, missingCount_succ]
        congr 1; ext x; simp [hF1_lt k' (by omega)]
    have hF1_d_le : ∀ k ≤ m₀, ∀ a, sendWasteEst F₁ k a = sendWasteEst r.adv k a := by
      intro k
      induction k with
      | zero => intro _ a; rfl
      | succ k' ih =>
        intro hk a
        rw [sendWasteEst_succ, sendWasteEst_succ, ih (by omega) a, hF1_miss_le (k' + 1) hk a]
        congr 1; congr 1
        apply le_antisymm
        · apply Finset.sup_le
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [ih (by omega) x]
          exact Finset.le_sup (f := fun y ↦ sendWasteEst r.adv k' y)
            (by simp [← hF1_lt k' (by omega), hx])
        · apply Finset.sup_le
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [← ih (by omega) x]
          exact Finset.le_sup (f := fun y ↦ sendWasteEst F₁ k' y)
            (by simp [hF1_lt k' (by omega), hx])
    have hi₁ : i ∈ F₁.nonfailed (m₀ + 1) := by
      rw [F₁.mem_nonfailed, F₁.isAlive_succ]
      simp [F₁, hi_not_M, hi_not_E]
    have hj₁ : j ∈ F₁.nonfailed (m₀ + 1) := by
      rw [F₁.mem_nonfailed, F₁.isAlive_succ]
      simp [F₁, hj_not_M, hj_not_E]
    have hF1_del_i : ∀ a, F₁.deliver m₀ a i = r.adv.deliver m₀ a i := by
      intro a
      simp only [F₁, lt_irrefl, ↓reduceIte]
      by_cases haM : a ∈ M_i
      · simp only [haM, ↓reduceIte]
        exact (Finset.mem_filter.mp haM).2.symm
      · have htrue : r.adv.deliver m₀ a i = true := by
          by_contra hne
          exact haM (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Bool.eq_false_iff.mpr hne⟩)
        by_cases haE : a ∈ E
        · have hia : i ≠ a := fun h ↦ hi_not_E (h ▸ haE)
          simp [haM, haE, hji.symm, hia, htrue]
        · simp [haM, haE, htrue]
    have hF1_del_j : ∀ a, F₁.deliver m₀ a j = decide (a ∉ M_i ∪ E) := by
      intro a
      simp only [F₁, lt_irrefl, ↓reduceIte]
      by_cases haM : a ∈ M_i
      · simp [haM]
      · by_cases haE : a ∈ E
        · simp [haM, haE]
        · simp [haM, haE]
    have hW1_i : floodVals r₁ (m₀ + 1) i = floodVals r (m₀ + 1) i := by
      rw [floodVals_succ r₁ m₀ i hi₁, floodVals_succ r m₀ i hi]
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, hadel, hav⟩
        have hadel' : r.adv.deliver m₀ a i = true := by rwa [← hF1_del_i a]
        have ha_nf : a ∈ r.adv.nonfailed m₀ := sw_mem_nonfailed_of_deliver_true hadel'
        exact ⟨a, hadel', hF1_W_le m₀ (le_refl m₀) a ha_nf ▸ hav⟩
      · rintro ⟨a, hadel, hav⟩
        have ha_nf : a ∈ r.adv.nonfailed m₀ := sw_mem_nonfailed_of_deliver_true hadel
        exact ⟨a, by simpa [r₁, hF1_del_i a] using hadel,
          (hF1_W_le m₀ (le_refl m₀) a ha_nf).symm ▸ hav⟩
    have hmiss1_i : missingCount F₁ (m₀ + 1) i = h := by
      rw [missingCount_succ, ← hM_card]
      congr 1; ext a; simp [M_i, hF1_del_i]
    have hd1_i : sendWasteEst F₁ (m₀ + 1) i = d := by
      dsimp only [d]
      rw [sendWasteEst_succ, sendWasteEst_succ, hF1_d_le m₀ (le_refl m₀) i, hmiss1_i]
      congr 1; congr 1
      apply le_antisymm
      · apply Finset.sup_le
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [hF1_d_le m₀ (le_refl m₀) a]
        exact Finset.le_sup (f := fun x ↦ sendWasteEst r.adv m₀ x) (by simp [← hF1_del_i, ha])
      · apply Finset.sup_le
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [← hF1_d_le m₀ (le_refl m₀) a]
        exact Finset.le_sup (f := fun x ↦ sendWasteEst F₁ m₀ x) (by simp [hF1_del_i, ha])
    have hind1 : Indist (sendWasteExchange n) DecisionProtocol.noop i r (m₀ + 1) r₁ (m₀ + 1) := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          sendWasteExchange_state_eq r (m₀ + 1) i hi,
          sendWasteExchange_state_eq r₁ (m₀ + 1) i hi₁]
      simp [r₁, hW1_i, hmiss1_i, hd1_i, h, d]
    -- Compute `missingCount F₁ (m₀ + 1) j = (m₀ + 1) + d` and `sendWasteEst F₁ (m₀ + 1) j = d`
    have hmiss1_j : missingCount F₁ (m₀ + 1) j = (m₀ + 1) + d := by
      rw [missingCount_succ, ← hME_card]
      congr 1; ext a
      simp [hF1_del_j]
      tauto
    have hd1_j : sendWasteEst F₁ (m₀ + 1) j = d := by
      apply le_antisymm
      · rw [sendWasteEst_succ, hmiss1_j]
        refine max_le (max_le ?_ ?_) (by omega)
        · rw [hF1_d_le m₀ (le_refl m₀) j]
          have hjdel : r.adv.deliver m₀ j i = true := by
            by_contra hne
            exact hj_not_M (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Bool.eq_false_iff.mpr hne⟩)
          exact sendWasteEst_le_of_deliver r.adv hjdel
        · apply Finset.sup_le
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF1_del_j,
            decide_eq_true_eq, Finset.mem_union, not_or] at ha
          rw [hF1_d_le m₀ (le_refl m₀) a]
          have hadel : r.adv.deliver m₀ a i = true := by
            by_contra hne
            exact ha.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Bool.eq_false_iff.mpr hne⟩)
          exact sendWasteEst_le_of_deliver r.adv hadel
      · have hge := missingCount_sub_le_sendWasteEst F₁ m₀ j
        rw [hmiss1_j] at hge
        omega
    -- **Step 2**: Pick `k ≠ j` and `C ⊆ univ \ {j, k}` of size `(m₀ + 1) + d`
    let rest₃ : Finset (Fin n) := Finset.univ.erase j
    have hrest₃_ne : rest₃.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]
      omega
    obtain ⟨k, hk_rest₃⟩ := hrest₃_ne
    have hkj : k ≠ j := (Finset.mem_erase.mp hk_rest₃).1
    let availC : Finset (Fin n) := (Finset.univ.erase j).erase k
    have havailC_card : (m₀ + 1) + d ≤ availC.card := by
      rw [Finset.card_erase_of_mem (by simp [hkj]), Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨C, hC_sub, hC_card⟩ := exists_subset_card_eq availC havailC_card
    have hj_not_C : j ∉ C := fun h ↦ by
      have := hC_sub h; simp [availC] at this
    have hk_not_C : k ∉ C := fun h ↦ by
      have := hC_sub h; simp [availC] at this
    let F₂ : Adversary n t :=
      { deliver := fun s a b ↦
          if s < m₀ then true
          else if s = m₀ then if a ∈ C then decide (b ≠ j ∧ b ≠ a) else true
          else if a ∈ C then false else true
        crash_of_drop := fun s a b hdrop ↦ by
          by_cases hlt : s < m₀
          · simp [hlt] at hdrop
          · by_cases heq : s = m₀
            · simp only [heq, ↓reduceIte] at hdrop ⊢
              by_cases haC : a ∈ C
              · simp [haC]
              · simp [haC] at hdrop
            · simp only [hlt, heq, ↓reduceIte] at hdrop ⊢
              by_cases haC : a ∈ C
              · simp [haC]
              · simp [haC] at hdrop
        stay_crashed := fun s s' a b hss' hdrop ↦ by
          have haC : a ∈ C := by
            by_cases hlt : s < m₀
            · simp [hlt] at hdrop
            · by_cases heq : s = m₀
              · simp only [heq, ↓reduceIte] at hdrop
                by_contra hnot; simp [hnot] at hdrop
              · simp only [hlt, heq, ↓reduceIte] at hdrop
                by_contra hnot; simp [hnot] at hdrop
          have hs'_not_lt : ¬ s' < m₀ := by
            by_cases hlt : s < m₀
            · simp [hlt] at hdrop
            · omega
          have hs'_ne : s' ≠ m₀ := by
            by_cases hlt : s < m₀
            · simp [hlt] at hdrop
            · omega
          simp [hs'_not_lt, hs'_ne, haC]
        card_faulty_le := fun S hS ↦ by
          have hsub : S ⊆ C := by
            intro a ha
            obtain ⟨s, hs⟩ := hS a ha
            by_cases hlt : s < m₀
            · simp [hlt] at hs
            · by_cases heq : s = m₀
              · simp only [heq, ↓reduceIte] at hs
                by_contra hnot; simp [hnot] at hs
              · simp only [hlt, heq, ↓reduceIte] at hs
                by_contra hnot; simp [hnot] at hs
          have hcard := Finset.card_le_card hsub
          rw [hC_card] at hcard
          exact le_trans hcard hmd_t }
    let v_j : Fin 2 := r₁.initVal j
    let w_j : Fin 2 := flipVal v_j
    let init₂ : Fin n → Fin 2 :=
      if w_j ∈ floodVals r₁ (m₀ + 1) j then Function.update (fun _ ↦ v_j) k w_j else fun _ ↦ v_j
    let r₂ : RunId n t := ⟨init₂, F₂⟩
    have hj₂ : j ∈ F₂.nonfailed (m₀ + 1) := by
      rw [F₂.mem_nonfailed, F₂.isAlive_succ]; simp [F₂, hj_not_C]
    have hk₂ : k ∈ F₂.nonfailed (m₀ + 1) := by
      rw [F₂.mem_nonfailed, F₂.isAlive_succ]; simp [F₂, hk_not_C]
    have hF2_miss_le : ∀ s ≤ m₀, ∀ a, missingCount F₂ s a = 0 := by
      intro s hs a
      cases s with
      | zero => simp
      | succ s' =>
        rw [missingCount_succ]
        have hlt : s' < m₀ := by omega
        simp [F₂, hlt]
    have hF2_d_le : ∀ s ≤ m₀, ∀ a, sendWasteEst F₂ s a = 0 := by
      intro s
      induction s with
      | zero => intro _ a; rfl
      | succ s' ih =>
        intro hs a
        have hsup : ((Finset.univ.filter fun x : Fin n ↦ F₂.deliver s' x a = true).sup
            fun x ↦ sendWasteEst F₂ s' x) = 0 := by
          apply Nat.eq_zero_of_le_zero
          apply Finset.sup_le
          intro x _; simp [ih (by omega) x]
        rw [sendWasteEst_succ, ih (by omega) a, hsup, hF2_miss_le (s' + 1) hs a]
        simp
    have hF2_del_j : ∀ a, F₂.deliver m₀ a j = decide (a ∉ C) := by
      intro a
      simp only [F₂, lt_irrefl, ↓reduceIte]
      by_cases haC : a ∈ C <;> simp [haC]
    have hF2_del_k : ∀ a, F₂.deliver m₀ a k = true := by
      intro a
      simp only [F₂, lt_irrefl, ↓reduceIte]
      by_cases haC : a ∈ C
      · have hka : k ≠ a := fun h ↦ hk_not_C (h ▸ haC)
        simp [haC, hkj, hka]
      · simp [haC]
    have hmiss2_j : missingCount F₂ (m₀ + 1) j = (m₀ + 1) + d := by
      rw [missingCount_succ, ← hC_card]
      congr 1; ext a; simp [hF2_del_j]
    have hd2_j : sendWasteEst F₂ (m₀ + 1) j = d := by
      have hsup : ((Finset.univ.filter fun x : Fin n ↦ F₂.deliver m₀ x j = true).sup
          fun x ↦ sendWasteEst F₂ m₀ x) = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro x _; simp [hF2_d_le m₀ (le_refl m₀) x]
      rw [sendWasteEst_succ, hF2_d_le m₀ (le_refl m₀) j, hsup, hmiss2_j]
      simp
    have hmiss2_k : missingCount F₂ (m₀ + 1) k = 0 := by
      rw [missingCount_succ]; simp [hF2_del_k]
    have hd2_k : sendWasteEst F₂ (m₀ + 1) k = 0 := by
      have hsup : ((Finset.univ.filter fun x : Fin n ↦ F₂.deliver m₀ x k = true).sup
          fun x ↦ sendWasteEst F₂ m₀ x) = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro x _; simp [hF2_d_le m₀ (le_refl m₀) x]
      rw [sendWasteEst_succ, hF2_d_le m₀ (le_refl m₀) k, hsup, hmiss2_k]
      simp
    have hinit2_j : r₂.initVal j = v_j := by
      simp only [r₂, init₂]
      split_ifs
      · exact Function.update_of_ne hkj.symm w_j (fun _ ↦ v_j)
      · rfl
    have hW2_j : floodVals r₂ (m₀ + 1) j = floodVals r₁ (m₀ + 1) j := by
      by_cases hw : w_j ∈ floodVals r₁ (m₀ + 1) j
      · have hk_m0 : k ∈ F₂.nonfailed m₀ := F₂.nonfailed_anti (Nat.le_succ m₀) hk₂
        have hwk_in : w_j ∈ floodVals r₂ (m₀ + 1) j := by
          rw [floodVals_succ r₂ m₀ j hj₂, Finset.mem_biUnion]
          refine ⟨k, by simp [r₂, hF2_del_j, hk_not_C], ?_⟩
          have hinit_k : r₂.initVal k = w_j := by simp [r₂, init₂, hw]
          rw [← hinit_k]
          exact initVal_mem_floodVals r₂ m₀ k hk_m0
        have hvj_in : v_j ∈ floodVals r₂ (m₀ + 1) j := by
          rw [← hinit2_j]
          exact initVal_mem_floodVals r₂ (m₀ + 1) j hj₂
        ext x
        constructor
        · intro _
          by_cases hxv : x = v_j
          · exact hxv ▸ initVal_mem_floodVals r₁ (m₀ + 1) j hj₁
          · have hxw : x = w_j := eq_flipVal_of_ne hxv
            exact hxw ▸ hw
        · intro _
          by_cases hxv : x = v_j
          · exact hxv ▸ hvj_in
          · have hxw : x = w_j := eq_flipVal_of_ne hxv
            exact hxw ▸ hwk_in
      · have hW1_eq : floodVals r₁ (m₀ + 1) j = {v_j} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by
              by_contra hne
              have hxw : x = w_j := eq_flipVal_of_ne hne
              exact hw (hxw ▸ hx),
            fun hx ↦ hx ▸ initVal_mem_floodVals r₁ (m₀ + 1) j hj₁⟩
        have hW2_eq : floodVals r₂ (m₀ + 1) j = {v_j} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            obtain ⟨a, ha⟩ :=
              (existsInitVal_iff x r₂ (m₀ + 1)).mp
                (mem_floodVals_imp_existsInitVal r₂ (m₀ + 1) j hx)
            simp only [r₂, init₂, hw, ↓reduceIte] at ha
            exact ha.symm
          · intro hx
            rw [hx, ← hinit2_j]
            exact initVal_mem_floodVals r₂ (m₀ + 1) j hj₂
        rw [hW1_eq, hW2_eq]
    have hind2 : Indist (sendWasteExchange n) DecisionProtocol.noop j r₁ (m₀ + 1) r₂ (m₀ + 1) := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          sendWasteExchange_state_eq r₁ (m₀ + 1) j hj₁,
          sendWasteExchange_state_eq r₂ (m₀ + 1) j hj₂, hW2_j, hinit2_j]
      simp [r₁, r₂, hmiss1_j, hmiss2_j, hd1_j, hd2_j, v_j]
    -- **Step 3**: `~_k` from `r₂` to a failure-free run `r_ff`
    let v_k : Fin 2 := r₂.initVal k
    let w_k : Fin 2 := flipVal v_k
    let init_ff : Fin n → Fin 2 :=
      if w_k ∈ floodVals r₂ (m₀ + 1) k then Function.update (fun _ ↦ v_k) j w_k else fun _ ↦ v_k
    let r_ff : RunId n t := ⟨init_ff, Adversary.failureFree n t⟩
    have hk_ff : k ∈ r_ff.adv.nonfailed (m₀ + 1) := by
      rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
      intro s _; exact Adversary.failureFree_deliver n t s k k
    have hinit_ff_k : r_ff.initVal k = v_k := by
      simp only [r_ff, init_ff]
      split_ifs
      · exact Function.update_of_ne hkj w_k (fun _ ↦ v_k)
      · rfl
    have hW_ff : floodVals r_ff (m₀ + 1) k = floodVals r₂ (m₀ + 1) k := by
      by_cases hw : w_k ∈ floodVals r₂ (m₀ + 1) k
      · rw [floodVals_failureFree_of_pos init_ff (Nat.succ_pos m₀) k]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha⟩
          rw [← ha]
          simp only [init_ff, hw, ↓reduceIte]
          by_cases haj : a = j
          · subst haj; simp [hw]
          · simp [Function.update_of_ne haj, v_k, initVal_mem_floodVals r₂ (m₀ + 1) k hk₂]
        · intro _
          by_cases hxv : x = v_k
          · exact ⟨k, by rw [hxv]; simp only [init_ff, hw, ↓reduceIte, Function.update_of_ne hkj]⟩
          · have hxw : x = w_k := eq_flipVal_of_ne hxv
            exact ⟨j, by rw [hxw]; simp only [init_ff, hw, ↓reduceIte, Function.update_self]⟩
      · have hW2_eq : floodVals r₂ (m₀ + 1) k = {v_k} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by
              by_contra hne
              have hxw : x = w_k := eq_flipVal_of_ne hne
              exact hw (hxw ▸ hx),
            fun hx ↦ hx ▸ initVal_mem_floodVals r₂ (m₀ + 1) k hk₂⟩
        rw [hW2_eq, floodVals_failureFree_of_pos init_ff (Nat.succ_pos m₀) k]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, init_ff, hw,
          ↓reduceIte]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨k, h.symm⟩⟩
    have hind3 :
        Indist (sendWasteExchange n) DecisionProtocol.noop k r₂ (m₀ + 1) r_ff (m₀ + 1) := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          sendWasteExchange_state_eq r₂ (m₀ + 1) k hk₂,
          sendWasteExchange_state_eq r_ff (m₀ + 1) k hk_ff, hW_ff, hinit_ff_k]
      simp [r₂, r_ff, hmiss2_k, hd2_k, v_k]
    exact ⟨r_ff, Adversary.failureFree_isFailureFree n t,
      ((NConnected.of_step (NStep.mk i hi hind1)).trans
        (NConnected.of_step (NStep.mk j hj₁ hind2))).trans
        (NConnected.of_step (NStep.mk k hk₂ hind3))⟩

/-! ### Main Common-Knowledge Theorem and Optimality of SendWaste -/

/-- Section 7 Theorem 1 (`sec:send`, lines 1297–1302): under `t < n`, for any run `r` of SendWaste
and any time `m`, `(I, r, m) ⊨ ⋁_{v ∈ Values} C_N (∃ v)` if and only if
`m ≥ min (t + 1) (n - 1) - d_\N(r, m)` (equivalently `min (t + 1) (n - 1) ≤ m + d_\N(r, m)`). -/
theorem sendWaste_ck_iff {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) :
    ((Formula.commonKnowledge (Formula.existsVal 0)).or
      (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
        (sendWasteExchange n) DecisionProtocol.noop r m ↔
      min (t + 1) (n - 1) ≤ m + maxWasteEst r.adv m := by
  obtain ⟨i, hi⟩ := r.adv.nonfailed_nonempty ht m
  simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
  constructor
  · intro hck
    by_contra hlt
    push Not at hlt
    obtain ⟨r_ff, hff, hconn⟩ := sendWaste_nConnected_failureFree r m hi hlt
    have hm_lt : m < min (t + 1) (n - 1) := by omega
    have hno := fip_decision_time (sendWasteExchange n) DecisionProtocol.noop r_ff hff hm_lt
    simp only [Formula.satisfies_and, Formula.satisfies_not,
      Formula.satisfies_commonKnowledge_existsVal] at hno
    rcases hck with h0 | h1
    · exact hno.1 ((commonKnowledge_invariant_nConnected ht hconn).mp h0)
    · exact hno.2 ((commonKnowledge_invariant_nConnected ht hconn).mp h1)
  · intro hge
    have hmem := minVal_mem (floodVals_nonempty r m i hi)
    rcases fin2_eq_zero_or_one (minVal (floodVals r m i)) with h0 | h1
    · exact Or.inl ((sendWaste_ck_val_iff_of_cond ht r m hi hge 0).mpr (h0 ▸ hmem))
    · exact Or.inr ((sendWaste_ck_val_iff_of_cond ht r m hi hge 1).mpr (h1 ▸ hmem))

/-- The SendWaste standard decision protocol `P^\send` (Program 7, `alg:send`, lines 1277–1286):
if `m ≥ min (t + 1) (n - 1) - d_i` (equivalently `min (t + 1) (n - 1) ≤ m + d_i`), decide
`min W_i`; otherwise `noop`. -/
def sendWasteDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ SendWasteState) :=
  fun _ s ↦
    if min (t + 1) (n - 1) ≤ s.time + s.wasteEst then Action.decide (minVal s.vals)
    else Action.noop

/-- `sendWasteDecision` implements `\kbp^\opt` with respect to `\exchange^\send`. -/
theorem sendWaste_implementsKbpOpt {n t : ℕ} (ht : t < n) :
    ImplementsKbpOpt t (sendWasteExchange n) (sendWasteDecision n t) := by
  rw [implementsKbpOpt_iff]
  intro r m i s hs
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed (sendWasteExchange n) (sendWasteDecision n t) r m i).mp
      (by simp [hs])
  have hst : s = ⟨floodVals r m i, missingCount r.adv m i, sendWasteEst r.adv m i, m,
      r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (sendWasteExchange n)
      (sendWasteExchange_actionIndependent n) (sendWasteDecision n t) r m i
    rw [hs, sendWasteExchange_state_eq r m i hi] at heq
    exact Option.some.inj heq
  have hck_iff : ∀ v : Fin 2,
      (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies
        (sendWasteExchange n) (sendWasteDecision n t) r m ↔
      CommonKnowledge (sendWasteExchange n) DecisionProtocol.noop (existsInitVal v) r m := by
    intro v
    rw [Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hi]
    exact commonKnowledge_eq_of_actionIndependent (sendWasteExchange n)
      (sendWasteExchange_actionIndependent n) (sendWasteDecision n t) DecisionProtocol.noop
      (existsInitVal v) r m
  subst hst
  simp only [sendWasteDecision]
  by_cases hcond : min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i
  · simp only [hcond, ↓reduceIte]
    have hcond_max : min (t + 1) (n - 1) ≤ m + maxWasteEst r.adv m :=
      (maxWasteEst_cond_iff_local ht r m hi).mpr hcond
    by_cases h0 : (0 : Fin 2) ∈ floodVals r m i
    · rw [minVal_of_zero_mem h0]
      symm
      apply kbpOptAction_eq_decide_zero
      rw [hck_iff 0, sendWaste_ck_val_iff_of_cond ht r m hi hcond_max 0]
      exact h0
    · rw [minVal_of_zero_not_mem h0]
      have h1 : (1 : Fin 2) ∈ floodVals r m i := by
        have hmem := minVal_mem (floodVals_nonempty r m i hi)
        rwa [minVal_of_zero_not_mem h0] at hmem
      symm
      apply kbpOptAction_eq_decide_one
      · rw [hck_iff 0, sendWaste_ck_val_iff_of_cond ht r m hi hcond_max 0]; exact h0
      · rw [hck_iff 1, sendWaste_ck_val_iff_of_cond ht r m hi hcond_max 1]; exact h1
  · simp only [hcond, ↓reduceIte]
    have hno :
        ¬ (CommonKnowledge (sendWasteExchange n) DecisionProtocol.noop (existsInitVal 0) r m ∨
           CommonKnowledge (sendWasteExchange n) DecisionProtocol.noop (existsInitVal 1) r m) := by
      intro hor
      have hres := (sendWaste_ck_iff ht r m).mp (by
        simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
        exact hor)
      exact hcond ((maxWasteEst_cond_iff_local ht r m hi).mp hres)
    symm
    apply kbpOptAction_eq_noop
    · rw [hck_iff 0]; exact fun h ↦ hno (Or.inl h)
    · rw [hck_iff 1]; exact fun h ↦ hno (Or.inr h)

/-- `sendWasteDecision` satisfies Self-Agreement. -/
theorem sendWaste_selfAgreement {n t : ℕ} :
    SelfAgreement t (sendWasteExchange n) (sendWasteDecision n t) := by
  rw [selfAgreement_iff]
  intro r m₁ m₂ i v v' hle hdec₁ hdec₂
  obtain ⟨s₁, hs₁, hP₁⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₁
  obtain ⟨s₂, hs₂, hP₂⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₂
  have hi₁ : i ∈ r.adv.nonfailed m₁ :=
    (runState_ne_none_iff_mem_nonfailed (sendWasteExchange n) (sendWasteDecision n t) r m₁ i).mp
      (by simp [hs₁])
  have hi₂ : i ∈ r.adv.nonfailed m₂ :=
    (runState_ne_none_iff_mem_nonfailed (sendWasteExchange n) (sendWasteDecision n t) r m₂ i).mp
      (by simp [hs₂])
  have hst₁ : s₁ = ⟨floodVals r m₁ i, missingCount r.adv m₁ i, sendWasteEst r.adv m₁ i, m₁,
      r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (sendWasteExchange n)
      (sendWasteExchange_actionIndependent n) (sendWasteDecision n t) r m₁ i
    rw [hs₁, sendWasteExchange_state_eq r m₁ i hi₁] at heq
    exact Option.some.inj heq
  have hst₂ : s₂ = ⟨floodVals r m₂ i, missingCount r.adv m₂ i, sendWasteEst r.adv m₂ i, m₂,
      r.initVal i⟩ := by
    have heq := runState_eq_exchangeState (sendWasteExchange n)
      (sendWasteExchange_actionIndependent n) (sendWasteDecision n t) r m₂ i
    rw [hs₂, sendWasteExchange_state_eq r m₂ i hi₂] at heq
    exact Option.some.inj heq
  subst hst₁; subst hst₂
  simp only [sendWasteDecision] at hP₁ hP₂
  have hcond₁ : min (t + 1) (n - 1) ≤ m₁ + sendWasteEst r.adv m₁ i := by
    by_contra hno
    simp only [hno, ↓reduceIte] at hP₁
    cases hP₁
  have hv₁ : v = minVal (floodVals r m₁ i) := by
    simp only [hcond₁, ↓reduceIte] at hP₁
    exact (Action.decide.inj hP₁).symm
  have hv₂ : v' = minVal (floodVals r m₂ i) := by
    split_ifs at hP₂
    exact (Action.decide.inj hP₂).symm
  have hunif := (sendWaste_uniform_of_cond r hi₁ hcond₁).1
  rw [hv₁, hv₂, lynch_lem2_stable r m₁ hunif m₂ hle i hi₂]

/-- `sendWasteDecision` satisfies Termination (deciding by round `min (t + 1) (n - 1)` at latest).
-/
theorem sendWaste_termination {n t : ℕ} :
    Termination t (sendWasteExchange n) (sendWasteDecision n t) := by
  rw [termination_iff]
  intro r i
  refine ⟨min (t + 1) (n - 1), ?_⟩
  by_cases hi : i ∈ r.adv.nonfailed (min (t + 1) (n - 1))
  · right
    have hs := sendWasteExchange_state_eq r (min (t + 1) (n - 1)) i hi
    rw [← runState_eq_exchangeState (sendWasteExchange n) (sendWasteExchange_actionIndependent n)
      (sendWasteDecision n t)] at hs
    refine ⟨minVal (floodVals r (min (t + 1) (n - 1)) i),
      (isDeciding_iff _ _ _ _ _ _).mpr ⟨_, hs, ?_⟩⟩
    simp [sendWasteDecision]
  · exact Or.inl hi

/-- Section 7 Optimality Theorem (`sec:send`, lines 1288–1289, 1325–1328): under `t < n`,
SendWaste (`sendWasteDecision`) is an optimum SBA protocol with respect to `\exchange^\send` in
`Crash_t`. -/
theorem sendWaste_isOptimumSBA {n t : ℕ} (ht : t < n) :
    IsOptimumSBA t (sendWasteExchange n) (sendWasteDecision n t) :=
  isOptimumSBA_of_implementsKbpOpt
    (isSBA_of_implementsKbpOpt (sendWaste_implementsKbpOpt ht) sendWaste_selfAgreement)
    (sendWaste_implementsKbpOpt ht)
    (sendWasteExchange_actionIndependent n)

/-- Decision characterization for `sendWasteDecision`: a nonfailed agent `i ∈ r.adv.nonfailed m`
decides at `(r, m)` iff `min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i`. -/
theorem sendWaste_decides_iff {n t : ℕ} (r : RunId n t) (m : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) :
    (∃ v, isDeciding (sendWasteExchange n) (sendWasteDecision n t) i v r m) ↔
      min (t + 1) (n - 1) ≤ m + sendWasteEst r.adv m i := by
  have hs := sendWasteExchange_state_eq r m i hi
  rw [← runState_eq_exchangeState (sendWasteExchange n) (sendWasteExchange_actionIndependent n)
    (sendWasteDecision n t)] at hs
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨s, hs', hP⟩ := (isDeciding_iff _ _ _ _ _ _).mp hv
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    simp only [sendWasteDecision] at hP
    by_contra hno
    simp only [hno, ↓reduceIte] at hP
    cases hP
  · intro hge
    refine ⟨minVal (floodVals r m i), (isDeciding_iff _ _ _ _ _ _).mpr ⟨_, hs, ?_⟩⟩
    simp [sendWasteDecision, hge]

end

end Papers.arxiv_2511_22380
