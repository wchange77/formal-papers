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
public import Papers.arxiv_2511_22380.Optimality
public import Papers.arxiv_2511_22380.FloodSet
public import Papers.arxiv_2511_22380.VectorizedBase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Vectorized FloodSet: Common Knowledge and Early-Stopping Optimality

This module completes Section 6 (`sec:raynal`, lines 1093–1197) of Alpturer, van der Meyden,
Ruj, and Wong, *Optimality of Simultaneous Consensus with Limited Information Exchange (Extended
Abstract)* (`arXiv:2511.22380`), proved unconditionally under standard Lean axioms.

## Main definitions

- `vecDecision`: Raynal's `(t + 1)`-round Vectorized FloodSet protocol (Program 6).
- `vecOptDecision`: the optimal early-stopping protocol implementing `\kbp^\opt` on `\exchange^R`.

## Main results

- `vec_ck_literal_int_counterexample` and `vec_ck_literal_nat_counterexample`: witnesses showing
  that the literal Section 6 inequality requires `m ≥ 1`.
- `vec_ck_iff_of_pos` and `vec_ck_iff`: exact characterization of common knowledge in
  Vectorized FloodSet for all `m ≥ 1` and for all `m ≥ 0`.
- `vecOpt_isOptimumSBA`: optimality of `vecOptDecision` with respect to `\exchange^R`.
- `vecDecision_not_isOptimalSBA`: Raynal's `(t + 1)`-round protocol is not optimal (L1191–1192).
-/

namespace Papers.arxiv_2511_22380

public section

/-- **Step A (`m ≥ 2`, `B ≠ ∅ → B = ∅`)**: if `i ∈ r.adv.nonfailed m` (`m ≥ 2`) has nonempty
`vecNewAgents r.adv m i`, then `(r, m)` is `NStep`-connected to a run `(r', m)` with an agent
`j ∈ r'.adv.nonfailed m` having the exact same `vecKnown` set and `vecNewAgents r'.adv m j = ∅`. -/
private theorem vec_stepA_clear_new {n t : ℕ} (r : RunId n t) {m : ℕ} (hm : 2 ≤ m) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) (hBne : (vecNewAgents r.adv m i).Nonempty) :
    ∃ (r' : RunId n t) (j : Fin n),
      NStep (vecExchange n) DecisionProtocol.noop r m r' m ∧
      j ∈ r'.adv.nonfailed m ∧
      vecKnown r'.adv m j = vecKnown r.adv m i ∧
      vecNewAgents r'.adv m j = ∅ := by
  let A : Finset (Fin n) := Finset.univ \ vecKnown r.adv m i
  let B : Finset (Fin n) := vecNewAgents r.adv m i
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (vecNewAgents_subset_vecKnown r.adv m i hb)
  have hi_not_A : i ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 (self_mem_vecKnown r.adv m i)
  have hi_not_B : i ∉ B := by
    have : m = (m - 1) + 1 := by omega
    intro hiB
    change i ∈ vecNewAgents r.adv m i at hiB
    rw [this, vecNewAgents_succ, Finset.mem_sdiff] at hiB
    exact hiB.2 (self_mem_vecKnown r.adv (m - 1) i)
  -- Bound `A.card + B.card + (m - 2) ≤ t` and `A.card + B.card + (m - 2) + 2 ≤ n`
  obtain ⟨b₀, hb₀⟩ := hBne
  have hm_eq : m = (m - 1) + 1 := by omega
  have hb₀_not_prev : b₀ ∉ vecKnown r.adv (m - 1) i := by
    have hb₀' : b₀ ∈ vecNewAgents r.adv ((m - 1) + 1) i := by rwa [← hm_eq]
    rw [vecNewAgents_succ, Finset.mem_sdiff] at hb₀'
    exact hb₀'.2
  have hb₀_sender : ∃ y_last : Fin n, y_last ≠ i ∧ y_last ∈ r.adv.nonfailed (m - 1) ∧
      b₀ ∈ vecNewAgents r.adv (m - 1) y_last := by
    have hb₀' : b₀ ∈ vecNewAgents r.adv ((m - 1) + 1) i := by rwa [← hm_eq]
    rw [vecNewAgents_succ, Finset.mem_sdiff, mem_vecRecvAgents] at hb₀'
    obtain ⟨⟨y, hyne, hdel, hby⟩, _⟩ := hb₀'
    exact ⟨y, hyne, vec_mem_nonfailed_of_deliver_true hdel, hby⟩
  obtain ⟨y_last, hyl_ne, hyl_nf, hyl_new⟩ := hb₀_sender
  have hrelays : ∀ q : Fin (m - 2),
      ∃ y : Fin n, y ∈ r.adv.nonfailed (q.val + 1) ∧ r.adv.isAlive (q.val + 2) y = false := by
    intro q
    obtain ⟨y, hy_nf, hby⟩ :=
      vec_exists_sender_chain r.adv (m - 1) y_last hyl_new (q.val + 1) (by omega)
    exact ⟨y, hy_nf (by omega),
      crashed_next_of_vecNewAgents_not_known r.adv (by omega : q.val + 1 < m - 1) hb₀_not_prev hby⟩
  choose relay hrel_nf hrel_dead using hrelays
  have hrel_inj : Function.Injective relay := by
    intro q₁ q₂ heq
    by_contra hne
    have hlt_or : q₁.val < q₂.val ∨ q₂.val < q₁.val := by omega
    rcases hlt_or with hlt | hlt
    · have hal : r.adv.isAlive (q₁.val + 2) (relay q₁) = true := by
        rw [heq]
        exact (r.adv.mem_nonfailed _ _).mp
          (r.adv.nonfailed_anti (by omega : q₁.val + 2 ≤ q₂.val + 1) (hrel_nf q₂))
      rw [hrel_dead q₁] at hal; cases hal
    · have hal : r.adv.isAlive (q₂.val + 2) (relay q₂) = true := by
        rw [← heq]
        exact (r.adv.mem_nonfailed _ _).mp
          (r.adv.nonfailed_anti (by omega : q₂.val + 2 ≤ q₁.val + 1) (hrel_nf q₁))
      rw [hrel_dead q₂] at hal; cases hal
  let R : Finset (Fin n) := Finset.univ.image relay
  have hRcard : R.card = m - 2 := by
    rw [Finset.card_image_of_injective _ hrel_inj, Finset.card_univ, Fintype.card_fin]
  have hAB_cr1 : A ∪ B ⊆ r.adv.crashedBy 1 := by
    intro a ha
    rw [Finset.mem_union] at ha
    rcases ha with haA | haB
    · exact mem_crashedBy_one_of_not_mem_vecKnown r.adv (by omega) (Finset.mem_sdiff.mp haA).2
    · have haB' : a ∈ vecNewAgents r.adv ((m - 1) + 1) i := by rwa [← hm_eq]
      rw [vecNewAgents_succ, Finset.mem_sdiff] at haB'
      exact mem_crashedBy_one_of_not_mem_vecKnown r.adv (by omega : 1 ≤ m - 1) haB'.2
  have hdisj_ABR : Disjoint (A ∪ B) R := by
    rw [Finset.disjoint_left]
    intro a haAB haR
    rw [Finset.mem_image] at haR
    obtain ⟨q, _, rfl⟩ := haR
    have hd1 : r.adv.isAlive 1 (relay q) = false := (r.adv.mem_crashedBy 1 _).mp (hAB_cr1 haAB)
    have ha1 : r.adv.isAlive 1 (relay q) = true :=
      (r.adv.mem_nonfailed 1 _).mp (r.adv.nonfailed_anti (by omega : 1 ≤ q.val + 1) (hrel_nf q))
    rw [hd1] at ha1; cases ha1
  have hABR_sub : A ∪ B ∪ R ⊆ r.adv.crashedBy (m - 1) := by
    intro a ha
    rw [Finset.mem_union] at ha
    rcases ha with haAB | haR
    · exact r.adv.crashedBy_mono (by omega : 1 ≤ m - 1) (hAB_cr1 haAB)
    · rw [Finset.mem_image] at haR
      obtain ⟨q, _, rfl⟩ := haR
      exact r.adv.crashedBy_mono (by omega : q.val + 2 ≤ m - 1)
        ((r.adv.mem_crashedBy _ _).mpr (hrel_dead q))
  have hcard_t : A.card + B.card + (m - 2) ≤ t := by
    have h1 := Finset.card_le_card hABR_sub
    rw [Finset.card_union_of_disjoint hdisj_ABR, Finset.card_union_of_disjoint hdisj_AB, hRcard]
      at h1
    exact le_trans h1 (r.adv.card_crashedBy_le (m - 1))
  have hcard_n : A.card + B.card + (m - 2) + 2 ≤ n := by
    have h1 := Finset.card_le_card hABR_sub
    rw [Finset.card_union_of_disjoint hdisj_ABR, Finset.card_union_of_disjoint hdisj_AB, hRcard]
      at h1
    have hnf2 : 2 ≤ (r.adv.nonfailed (m - 1)).card := by
      have hsub : ({i, y_last} : Finset (Fin n)) ⊆ r.adv.nonfailed (m - 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact r.adv.nonfailed_anti (by omega) hi
        · exact hyl_nf
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hyl_ne.symm] at hc
    have hsum := r.adv.card_nonfailed_add_card_crashedBy (m - 1)
    omega
  -- Pick `m - 1` distinct agents outside `A ∪ B ∪ {i}`
  let avail : Finset (Fin n) := Finset.univ \ (A ∪ B ∪ {i})
  have havail_card : m - 1 ≤ avail.card := by
    have hsub : A ∪ B ∪ {i} ⊆ Finset.univ := Finset.subset_univ _
    have hdisj_i : Disjoint (A ∪ B) {i} := by simp [hi_not_A, hi_not_B]
    have hc : (A ∪ B ∪ {i}).card = A.card + B.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_i, Finset.card_union_of_disjoint hdisj_AB,
          Finset.card_singleton]
    have hdiff : avail.card = (Finset.univ : Finset (Fin n)).card - (A ∪ B ∪ {i}).card :=
      Finset.card_sdiff_of_subset hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hdiff
    omega
  obtain ⟨chain, hchain_inj, hchain_avail⟩ :=
    exists_inj_into_finset avail (by omega : (m - 2) + 1 ≤ avail.card)
  have hchain_A : ∀ q, chain q ∉ A := fun q h ↦ by
    have hm := Finset.mem_sdiff.mp (hchain_avail q)
    exact hm.2 (by simp [h])
  have hchain_B : ∀ q, chain q ∉ B := fun q h ↦ by
    have hm := Finset.mem_sdiff.mp (hchain_avail q)
    exact hm.2 (by simp [h])
  have hchain_i : ∀ q, chain q ≠ i := fun q h ↦ by
    have hm := Finset.mem_sdiff.mp (hchain_avail q)
    exact hm.2 (by simp [h])
  let F' := relayAdv A B hdisj_AB (m - 2) chain hchain_inj hchain_A hchain_B hcard_t
  let r' : RunId n t := ⟨r.initVal, F'⟩
  have hm_L2 : (m - 2) + 2 = m := by omega
  have hstate :=
    (relayAdv_state A B hdisj_AB (m - 2) chain hchain_inj hchain_A hchain_B hcard_t).2.2
  have hi' : i ∈ F'.nonfailed ((m - 2) + 2) :=
    (relayAdv_mem_nonfailed A B hdisj_AB (m - 2) chain hchain_inj hchain_A hchain_B hcard_t
      (by omega) i).mpr ⟨hi_not_A, hi_not_B, fun q hq ↦ absurd hq.symm (hchain_i _)⟩
  let j : Fin n := chain ⟨m - 2, Nat.lt_succ_self (m - 2)⟩
  have hj' : j ∈ F'.nonfailed ((m - 2) + 2) :=
    (relayAdv_mem_nonfailed A B hdisj_AB (m - 2) chain hchain_inj hchain_A hchain_B hcard_t
      (by omega) j).mpr ⟨hchain_A _, hchain_B _, fun q hq ↦ by
        have hval : (⟨m - 2, Nat.lt_succ_self (m - 2)⟩ : Fin ((m - 2) + 1)).val =
            (⟨q.val, by omega⟩ : Fin ((m - 2) + 1)).val := congrArg Fin.val (hchain_inj hq)
        dsimp only at hval; omega⟩
  have hU_union : Finset.univ \ (A ∪ B) ∪ B = vecKnown r.adv m i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro (⟨hxA, _⟩ | hxB)
      · by_contra hnot; exact hxA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
      · exact vecNewAgents_subset_vecKnown r.adv m i hxB
    · intro hxk
      by_cases hxB : x ∈ B
      · exact Or.inr hxB
      · exact Or.inl ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hxk, hxB⟩
  have hi_st := hstate i hi'
  have hj_st := hstate j hj'
  rw [hm_L2] at hi' hj' hi_st hj_st
  have hi_K : vecKnown F' m i = vecKnown r.adv m i := hi_st.1.trans hU_union
  have hi_N : vecNewAgents F' m i = vecNewAgents r.adv m i := by
    rw [hi_st.2]
    simp [Ne.symm (hchain_i ⟨m - 2, Nat.lt_succ_self (m - 2)⟩), B]
  have hj_K : vecKnown F' m j = vecKnown r.adv m i := hj_st.1.trans hU_union
  have hj_N : vecNewAgents F' m j = ∅ := by rw [hj_st.2]; simp [j]
  have hind : Indist (vecExchange n) DecisionProtocol.noop i r m r' m := by
    rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
        vecExchange_state_eq r m i hi, vecExchange_state_eq r' m i hi']
    congr 1; congr 1
    · funext k; simp [r', vecVals_apply, hi_K]
    · simp [r', hi_N]
  exact ⟨r', j, NStep.mk i hi hind, hj', hj_K, hj_N⟩

/-- **Step B (`m ≥ 2`, `B = ∅`, `A ≠ ∅ → A = ∅`)**: if `i ∈ r.adv.nonfailed m` (`m ≥ 2`),
`vecNewAgents r.adv m i = ∅`, and `m + beta r.adv m i ≤ min (t + 1) (n - 1)`, then `(r, m)` is
`NStep`-connected to `(r', m)` where some `j ∈ r'.adv.nonfailed m` has `vecKnown r'.adv m j = univ`.
-/
private theorem vec_stepB_fill_known {n t : ℕ} (r : RunId n t) {m : ℕ} (hm : 2 ≤ m) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) (hBempty : vecNewAgents r.adv m i = ∅)
    (hle : m + beta r.adv m i ≤ min (t + 1) (n - 1)) :
    ∃ (r' : RunId n t) (j : Fin n),
      NStep (vecExchange n) DecisionProtocol.noop r m r' m ∧
      j ∈ r'.adv.nonfailed m ∧
      vecKnown r'.adv m j = Finset.univ := by
  let A : Finset (Fin n) := Finset.univ \ vecKnown r.adv m i
  have hAcard : A.card = beta r.adv m i := (beta_eq_card_sdiff r.adv m i).symm
  have hi_not_A : i ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 (self_mem_vecKnown r.adv m i)
  have hcard_t : (∅ : Finset (Fin n)).card + A.card + (m - 1) ≤ t := by
    simp only [Finset.card_empty, zero_add, hAcard]; omega
  let avail : Finset (Fin n) := Finset.univ \ (A ∪ {i})
  have havail_card : m ≤ avail.card := by
    have hsub : A ∪ {i} ⊆ Finset.univ := Finset.subset_univ _
    have hdisj_i : Disjoint A {i} := by simp [hi_not_A]
    have hc : (A ∪ {i}).card = A.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_i, Finset.card_singleton]
    have hdiff : avail.card = (Finset.univ : Finset (Fin n)).card - (A ∪ {i}).card :=
      Finset.card_sdiff_of_subset hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hdiff
    omega
  obtain ⟨chain, hchain_inj, hchain_avail⟩ :=
    exists_inj_into_finset avail (by omega : (m - 1) + 1 ≤ avail.card)
  have hchain_A : ∀ q, chain q ∉ A := fun q h ↦ by
    have hm := Finset.mem_sdiff.mp (hchain_avail q)
    exact hm.2 (by simp [h])
  have hchain_i : ∀ q, chain q ≠ i := fun q h ↦ by
    have hm := Finset.mem_sdiff.mp (hchain_avail q)
    exact hm.2 (by simp [h])
  let F' := relayAdv ∅ A (Finset.disjoint_empty_left A) (m - 1) chain hchain_inj
    (fun _ h ↦ by simp at h) hchain_A hcard_t
  let r' : RunId n t := ⟨r.initVal, F'⟩
  have hMid := (relayAdv_state ∅ A (Finset.disjoint_empty_left A) (m - 1) chain hchain_inj
    (fun _ h ↦ by simp at h) hchain_A hcard_t).2.1 m hm (by omega : m ≤ (m - 1) + 1)
  have hi' : i ∈ F'.nonfailed m :=
    (relayAdv_mem_nonfailed ∅ A (Finset.disjoint_empty_left A) (m - 1) chain hchain_inj
      (fun _ h ↦ by simp at h) hchain_A hcard_t (by omega) i).mpr
      ⟨by simp, hi_not_A, fun q hq ↦ absurd hq.symm (hchain_i _)⟩
  let j : Fin n := chain ⟨m - 1, Nat.lt_succ_self (m - 1)⟩
  have hj' : j ∈ F'.nonfailed m :=
    (relayAdv_mem_nonfailed ∅ A (Finset.disjoint_empty_left A) (m - 1) chain hchain_inj
      (fun _ h ↦ by simp at h) hchain_A hcard_t (by omega) j).mpr
      ⟨by simp, hchain_A _, fun q hq ↦ by
        have hval : (⟨m - 1, Nat.lt_succ_self (m - 1)⟩ : Fin ((m - 1) + 1)).val =
            (⟨q.val, by omega⟩ : Fin ((m - 1) + 1)).val := congrArg Fin.val (hchain_inj hq)
        dsimp only at hval; omega⟩
  have hU_eq : Finset.univ \ (∅ ∪ A) = vecKnown r.adv m i := by
    ext x
    simp only [Finset.empty_union, Finset.mem_sdiff, Finset.mem_univ, true_and, A]
    tauto
  have hi_st := hMid i hi'
  have hj_st := hMid j hj'
  have hi_ne : i ≠ chain ⟨m - 1, by omega⟩ := (hchain_i _).symm
  have hi_K : vecKnown F' m i = vecKnown r.adv m i := by
    rw [hi_st.1, hU_eq]; simp [hi_ne]
  have hi_N : vecNewAgents F' m i = vecNewAgents r.adv m i := by
    rw [hi_st.2, hBempty]; simp [hi_ne]
  have hj_K : vecKnown F' m j = Finset.univ := by
    rw [hj_st.1, hU_eq]
    have hjeq : j = chain ⟨m - 1, by omega⟩ := rfl
    simp only [hjeq, ↓reduceIte]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, A]
    tauto
  have hind : Indist (vecExchange n) DecisionProtocol.noop i r m r' m := by
    rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
        vecExchange_state_eq r m i hi, vecExchange_state_eq r' m i hi']
    congr 1; congr 1
    · funext k; simp [r', vecVals_apply, hi_K]
    · simp [r', hi_N]
  exact ⟨r', j, NStep.mk i hi hind, hj', hj_K⟩

/-- In a failure-free run, at time `m ≥ 1` every agent knows `Finset.univ`, and at `m ≥ 2`
`vecNewAgents = ∅`. -/
private theorem vecKnown_failureFree {n t : ℕ} {m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    vecKnown (Adversary.failureFree n t) m i = Finset.univ := by
  have h1 : vecKnown (Adversary.failureFree n t) 1 i = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true]
    by_cases hki : k = i
    · rw [hki]; exact self_mem_vecKnown _ 1 i
    · rw [vecKnown_succ, Finset.mem_union]
      right
      rw [mem_vecRecvAgents]
      exact ⟨k, hki, Adversary.failureFree_deliver n t 0 k i, by simp⟩
  exact Finset.Subset.antisymm (Finset.subset_univ _)
    (h1 ▸ vecKnown_mono (Adversary.failureFree n t) hm i)

private theorem vecNewAgents_failureFree_of_ge_two {n t : ℕ} {m : ℕ} (hm : 2 ≤ m) (i : Fin n) :
    vecNewAgents (Adversary.failureFree n t) m i = ∅ := by
  have hm_eq : m = (m - 1) + 1 := by omega
  rw [hm_eq, vecNewAgents_succ, vecKnown_failureFree (by omega : 1 ≤ m - 1) i]
  exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)

/-- In Vectorized FloodSet, if `1 ≤ m`, `i ∈ r.adv.nonfailed m`, and
`m + max 1 (beta r.adv m i) ≤ min (t + 1) (n - 1)`, then `(r, m)` is `N`-connected to a
failure-free run at time `m`. -/
private theorem vec_nConnected_failureFree {n t : ℕ} (r : RunId n t) {m : ℕ} (hm : 1 ≤ m)
    {i : Fin n} (hi : i ∈ r.adv.nonfailed m)
    (hle : m + max 1 (beta r.adv m i) ≤ min (t + 1) (n - 1)) :
    ∃ r_ff : RunId n t, r_ff.adv.IsFailureFree ∧
      NConnected (vecExchange n) DecisionProtocol.noop r m r_ff m := by
  -- Helper: from `vecKnown = univ ∧ vecNewAgents = ∅` (for `m ≥ 2`), 1 step to failure-free
  have hstepC : ∀ (r₀ : RunId n t) (a : Fin n), 2 ≤ m → a ∈ r₀.adv.nonfailed m →
      vecKnown r₀.adv m a = Finset.univ → vecNewAgents r₀.adv m a = ∅ →
      ∃ r_ff : RunId n t, r_ff.adv.IsFailureFree ∧
        NConnected (vecExchange n) DecisionProtocol.noop r₀ m r_ff m := by
    intro r₀ a hm2 ha hK hN
    let r_ff : RunId n t := ⟨r₀.initVal, Adversary.failureFree n t⟩
    have ha_ff : a ∈ r_ff.adv.nonfailed m := by
      rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
      intro k _; exact Adversary.failureFree_deliver n t k a a
    have hind : Indist (vecExchange n) DecisionProtocol.noop a r₀ m r_ff m := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          vecExchange_state_eq r₀ m a ha, vecExchange_state_eq r_ff m a ha_ff]
      congr 1; congr 1
      · funext k; simp [r_ff, vecVals_apply, hK, vecKnown_failureFree (by omega : 1 ≤ m) a]
      · simp [r_ff, hN, vecNewAgents_failureFree_of_ge_two hm2 a]
    exact ⟨r_ff, Adversary.failureFree_isFailureFree n t,
      NConnected.of_step (NStep.mk a ha hind)⟩
  -- Helper: from `vecKnown = univ` (for `m ≥ 2`), reach failure-free via optional Step A + Step C
  have hfrom_univ : ∀ (r₀ : RunId n t) (a : Fin n), 2 ≤ m → a ∈ r₀.adv.nonfailed m →
      vecKnown r₀.adv m a = Finset.univ →
      ∃ r_ff : RunId n t, r_ff.adv.IsFailureFree ∧
        NConnected (vecExchange n) DecisionProtocol.noop r₀ m r_ff m := by
    intro r₀ a hm2 ha hK
    by_cases hB : (vecNewAgents r₀.adv m a).Nonempty
    · obtain ⟨r₁, b, hstep1, hb₁, hK₁, hN₁⟩ := vec_stepA_clear_new r₀ hm2 ha hB
      obtain ⟨r_ff, hff, hconn⟩ := hstepC r₁ b hm2 hb₁ (hK₁.trans hK) hN₁
      exact ⟨r_ff, hff, (NConnected.of_step hstep1).trans hconn⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      exact hstepC r₀ a hm2 ha hK hB
  by_cases hm1 : m = 1
  · -- Case `m = 1`: 2-step direct chain using `relayAdv` with `L = 0`!
    subst hm1
    let A : Finset (Fin n) := Finset.univ \ vecKnown r.adv 1 i
    have hAcard : A.card = beta r.adv 1 i := (beta_eq_card_sdiff r.adv 1 i).symm
    have hi_not_A : i ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 (self_mem_vecKnown r.adv 1 i)
    let avail : Finset (Fin n) := Finset.univ \ (A ∪ {i})
    have havail_card : 1 ≤ avail.card := by
      have hsub : A ∪ {i} ⊆ Finset.univ := Finset.subset_univ _
      have hdisj_i : Disjoint A {i} := by simp [hi_not_A]
      have hc : (A ∪ {i}).card = A.card + 1 := by
        rw [Finset.card_union_of_disjoint hdisj_i, Finset.card_singleton]
      have hdiff : avail.card = (Finset.univ : Finset (Fin n)).card - (A ∪ {i}).card :=
        Finset.card_sdiff_of_subset hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hdiff
      omega
    obtain ⟨chain, hchain_inj, hchain_avail⟩ := exists_inj_into_finset avail havail_card
    have hchain_A : ∀ q, chain q ∉ A := fun q h ↦
      (Finset.mem_sdiff.mp (hchain_avail q)).2 (by simp [h])
    have hchain_i : ∀ q, chain q ≠ i := fun q h ↦
      (Finset.mem_sdiff.mp (hchain_avail q)).2 (by simp [h])
    have hcard_t : (∅ : Finset (Fin n)).card + A.card + 0 ≤ t := by
      simp only [Finset.card_empty, zero_add, add_zero, hAcard]; omega
    let F' := relayAdv ∅ A (Finset.disjoint_empty_left A) 0 chain hchain_inj
      (fun _ h ↦ by simp at h) hchain_A hcard_t
    let r' : RunId n t := ⟨r.initVal, F'⟩
    let j : Fin n := chain 0
    have hT1 := (relayAdv_state ∅ A (Finset.disjoint_empty_left A) 0 chain hchain_inj
      (fun _ h ↦ by simp at h) hchain_A hcard_t).1
    have hU_eq : Finset.univ \ (∅ ∪ A) = vecKnown r.adv 1 i := by
      ext x
      simp only [Finset.empty_union, Finset.mem_sdiff, Finset.mem_univ, true_and, A]
      tauto
    have hiU : i ∈ Finset.univ \ (∅ ∪ A) := by rw [hU_eq]; exact self_mem_vecKnown r.adv 1 i
    have hjU : j ∈ Finset.univ \ (∅ ∪ A) := by
      simp only [Finset.empty_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact hchain_A 0
    have hi' : i ∈ F'.nonfailed 1 :=
      (relayAdv_mem_nonfailed ∅ A (Finset.disjoint_empty_left A) 0 chain hchain_inj
        (fun _ h ↦ by simp at h) hchain_A hcard_t (le_refl 1) i).mpr
        ⟨by simp, hi_not_A, fun r ↦ Fin.elim0 r⟩
    have hj' : j ∈ F'.nonfailed 1 :=
      (relayAdv_mem_nonfailed ∅ A (Finset.disjoint_empty_left A) 0 chain hchain_inj
        (fun _ h ↦ by simp at h) hchain_A hcard_t (le_refl 1) j).mpr
        ⟨by simp, hchain_A 0, fun r ↦ Fin.elim0 r⟩
    have hi_st := hT1 i hiU
    have hj_st := hT1 j hjU
    have hi_K : vecKnown F' 1 i = vecKnown r.adv 1 i := by
      rw [hi_st.1, hU_eq]; simp [(hchain_i 0).symm]
    have hi_N : vecNewAgents F' 1 i = vecNewAgents r.adv 1 i := by
      rw [hi_st.2, hU_eq]; simp only [(hchain_i 0).symm, ↓reduceIte]
      rw [vecNewAgents_succ, vecKnown_succ, vecKnown_zero]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      tauto
    have hj_K : vecKnown F' 1 j = Finset.univ := by
      rw [hj_st.1, hU_eq]; simp only [j, ↓reduceIte]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, A]
      tauto
    have hj_N : vecNewAgents F' 1 j = Finset.univ \ {j} := by
      rw [hj_st.2, hU_eq]; simp only [j, ↓reduceIte]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, A]
      tauto
    have hind1 : Indist (vecExchange n) DecisionProtocol.noop i r 1 r' 1 := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          vecExchange_state_eq r 1 i hi, vecExchange_state_eq r' 1 i hi']
      congr 1; congr 1
      · funext k; simp [r', vecVals_apply, hi_K]
      · simp [r', hi_N]
    let r_ff : RunId n t := ⟨r.initVal, Adversary.failureFree n t⟩
    have hj_ff : j ∈ r_ff.adv.nonfailed 1 := by
      rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
      intro k _; exact Adversary.failureFree_deliver n t k j j
    have hj_ff_N : vecNewAgents r_ff.adv 1 j = Finset.univ \ {j} := by
      rw [vecNewAgents_succ, vecKnown_zero]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · intro hxj
        refine ⟨?_, hxj⟩
        rw [mem_vecRecvAgents]
        exact ⟨x, hxj, Adversary.failureFree_deliver n t 0 x j, by simp⟩
    have hind2 : Indist (vecExchange n) DecisionProtocol.noop j r' 1 r_ff 1 := by
      rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
          vecExchange_state_eq r' 1 j hj', vecExchange_state_eq r_ff 1 j hj_ff]
      congr 1; congr 1
      · funext k; simp [r', r_ff, vecVals_apply, hj_K, vecKnown_failureFree (le_refl 1) j]
      · simp [r', r_ff, hj_N, hj_ff_N]
    exact ⟨r_ff, Adversary.failureFree_isFailureFree n t,
      (NConnected.of_step (NStep.mk i hi hind1)).trans
        (NConnected.of_step (NStep.mk j hj' hind2))⟩
  · -- Case `m ≥ 2`: optional Step A → Step B → `hfrom_univ`
    have hm2 : 2 ≤ m := by omega
    by_cases hB : (vecNewAgents r.adv m i).Nonempty
    · obtain ⟨r₁, b, hstep1, hb₁, hK₁, hN₁⟩ := vec_stepA_clear_new r hm2 hi hB
      have hbeta₁ : beta r₁.adv m b = beta r.adv m i := by
        rw [beta_eq_card_sdiff, beta_eq_card_sdiff, hK₁]
      obtain ⟨r₂, c, hstep2, hc₂, hK₂⟩ := vec_stepB_fill_known r₁ hm2 hb₁ hN₁ (by omega)
      obtain ⟨r_ff, hff, hconn⟩ := hfrom_univ r₂ c hm2 hc₂ hK₂
      exact ⟨r_ff, hff,
        ((NConnected.of_step hstep1).trans (NConnected.of_step hstep2)).trans hconn⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      obtain ⟨r₂, c, hstep2, hc₂, hK₂⟩ := vec_stepB_fill_known r hm2 hi hB (by omega)
      obtain ⟨r_ff, hff, hconn⟩ := hfrom_univ r₂ c hm2 hc₂ hK₂
      exact ⟨r_ff, hff, (NConnected.of_step hstep2).trans hconn⟩

/-! ### Main Theorems of Section 6 and Boundary Witnesses -/

/-- Counterexample showing that the literal Section 6 integer inequality
`(m : ℤ) > (min (t + 1) (n - 1) : ℤ) - (max 1 (beta_i(r, m)) : ℤ)` fails at `m = 0`:
for `n = 3, t = 0, m = 0`, we have `beta_i(r, 0) = 2`, so the right-hand side is
`min 1 2 - max 1 2 = 1 - 2 = -1 < 0 = m`, yet common knowledge of initial values does not hold
at time `0`. -/
theorem vec_ck_literal_int_counterexample (r : RunId 3 0) (i : Fin 3) :
    i ∈ r.adv.nonfailed 0 ∧
    (0 : ℤ) > (min (0 + 1) (3 - 1) : ℤ) - (max 1 (beta r.adv 0 i) : ℤ) ∧
    ¬ ((Formula.commonKnowledge (Formula.existsVal 0)).or
        (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
          (vecExchange 3) DecisionProtocol.noop r 0 := by
  have hi : i ∈ r.adv.nonfailed 0 := (r.adv.mem_nonfailed 0 i).mpr (r.adv.isAlive_zero i)
  have hbeta : beta r.adv 0 i = 2 := by
    rw [beta_eq_card_sdiff, vecKnown_zero, Finset.card_sdiff_of_subset (Finset.subset_univ {i})]
    simp
  have hff : r.adv.IsFailureFree := by
    rw [Adversary.isFailureFree_iff]
    intro k a b
    by_contra hne
    have hdrop : r.adv.deliver k a b = false := Bool.eq_false_iff.mpr hne
    have hcr : a ∈ r.adv.crashedBy (k + 1) := by
      rw [r.adv.mem_crashedBy, r.adv.isAlive_succ]
      exact r.adv.crash_of_drop k a b hdrop
    have hle := r.adv.card_crashedBy_le (k + 1)
    have hpos : 0 < (r.adv.crashedBy (k + 1)).card := Finset.card_pos.mpr ⟨a, hcr⟩
    omega
  have hno := fip_decision_time (vecExchange 3) DecisionProtocol.noop r hff (by omega : 0 < min 1 2)
  simp only [Formula.satisfies_and, Formula.satisfies_not,
    Formula.satisfies_commonKnowledge_existsVal] at hno
  refine ⟨hi, by rw [hbeta]; norm_num, ?_⟩
  simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
  rintro (h0 | h1)
  · exact hno.1 h0
  · exact hno.2 h1

/-- Counterexample showing that interpreting `min (t + 1) (n - 1) - max 1 (beta_i(r, m))` via
truncated `ℕ` subtraction also fails at `m = 0, n = 1, t = 0`: common knowledge holds immediately
for a single agent (`n = 1`), whereas `0 > 0 - 1 = 0` is false. -/
theorem vec_ck_literal_nat_counterexample (r : RunId 1 0) (i : Fin 1) :
    i ∈ r.adv.nonfailed 0 ∧
    ¬ (min (0 + 1) (1 - 1) - max 1 (beta r.adv 0 i) < 0) ∧
    ((Formula.commonKnowledge (Formula.existsVal 0)).or
      (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
        (vecExchange 1) DecisionProtocol.noop r 0 := by
  have hi : i ∈ r.adv.nonfailed 0 := (r.adv.mem_nonfailed 0 i).mpr (r.adv.isAlive_zero i)
  refine ⟨hi, by omega, ?_⟩
  simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
  rcases fin2_eq_zero_or_one (r.initVal i) with hv | hv
  · left
    exact (vec_ck_val_iff_of_cond (by omega : 0 < 1) r 0 hi (Or.inl rfl) 0).mpr
      ⟨i, by simp [vecVals_apply, hv]⟩
  · right
    exact (vec_ck_val_iff_of_cond (by omega : 0 < 1) r 0 hi (Or.inl rfl) 1).mpr
      ⟨i, by simp [vecVals_apply, hv]⟩

/-- Section 6 Theorem (`sec:raynal`, lines 1180–1188) for all positive rounds `m ≥ 1`:
under `t < n`, for any run `r`, time `m ≥ 1`, and `i ∈ N(r, m)`,
`(I, r, m) ⊨ C_N(∃ 0) ∨ C_N(∃ 1)` if and only if
`m > min (t + 1) (n - 1) - max 1 (beta_i(r, m))` (over `ℤ`). -/
theorem vec_ck_iff_of_pos {n t : ℕ} (ht : t < n) (r : RunId n t) {m : ℕ} (hm : 1 ≤ m)
    {i : Fin n} (hi : i ∈ r.adv.nonfailed m) :
    ((Formula.commonKnowledge (Formula.existsVal 0)).or
      (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
        (vecExchange n) DecisionProtocol.noop r m ↔
      (m : ℤ) > (min (t + 1) (n - 1) : ℤ) - (max 1 (beta r.adv m i) : ℤ) := by
  have hineq : ((m : ℤ) > (min (t + 1) (n - 1) : ℤ) - (max 1 (beta r.adv m i) : ℤ)) ↔
      min (t + 1) (n - 1) < m + max 1 (beta r.adv m i) := by
    omega
  rw [hineq]
  simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
  constructor
  · intro hck
    by_contra hneg
    have hle : m + max 1 (beta r.adv m i) ≤ min (t + 1) (n - 1) := by omega
    obtain ⟨r_ff, hff, hconn⟩ := vec_nConnected_failureFree r hm hi hle
    have hlt_m : m < min (t + 1) (n - 1) := by omega
    have hno := fip_decision_time (vecExchange n) DecisionProtocol.noop r_ff hff hlt_m
    simp only [Formula.satisfies_and, Formula.satisfies_not,
      Formula.satisfies_commonKnowledge_existsVal] at hno
    rcases hck with hck0 | hck1
    · exact hno.1 ((commonKnowledge_invariant_nConnected ht hconn).mp hck0)
    · exact hno.2 ((commonKnowledge_invariant_nConnected ht hconn).mp hck1)
  · intro hgt
    rcases fin2_eq_zero_or_one (r.initVal i) with hv | hv
    · left
      exact (vec_ck_val_iff_of_cond ht r m hi (Or.inr ⟨hm, hgt⟩) 0).mpr
        ⟨i, by simp [vecVals_apply, self_mem_vecKnown, hv]⟩
    · right
      exact (vec_ck_val_iff_of_cond ht r m hi (Or.inr ⟨hm, hgt⟩) 1).mpr
        ⟨i, by simp [vecVals_apply, self_mem_vecKnown, hv]⟩

/-- Complete Section 6 characterization for all times `m : ℕ` (including `m = 0`):
under `t < n`, for any `r`, `m`, and `i ∈ N(r, m)`, `(I, r, m) ⊨ C_N(∃ 0) ∨ C_N(∃ 1)` iff
`n = 1` or `1 ≤ m ∧ min (t + 1) (n - 1) < m + max 1 (beta_i(r, m))`. -/
theorem vec_ck_iff {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) :
    ((Formula.commonKnowledge (Formula.existsVal 0)).or
      (Formula.commonKnowledge (Formula.existsVal 1))).Satisfies
        (vecExchange n) DecisionProtocol.noop r m ↔
      n = 1 ∨ (1 ≤ m ∧ min (t + 1) (n - 1) < m + max 1 (beta r.adv m i)) := by
  cases m with
  | zero =>
    have h0 : ¬ 1 ≤ 0 := by omega
    simp only [h0, false_and, or_false]
    constructor
    · intro hck
      by_contra hne1
      have hlt : 0 < min (t + 1) (n - 1) := by omega
      -- At `m = 0`, `(r, 0)` is directly `~_i`-indistinguishable from a failure-free run!
      let r_ff : RunId n t := ⟨r.initVal, Adversary.failureFree n t⟩
      have hi_ff : i ∈ r_ff.adv.nonfailed 0 :=
        (r_ff.adv.mem_nonfailed 0 i).mpr (r_ff.adv.isAlive_zero i)
      have hind : Indist (vecExchange n) DecisionProtocol.noop i r 0 r_ff 0 := by
        rw [indist_iff, ← exchangeState_eq_runState, ← exchangeState_eq_runState,
            vecExchange_state_eq r 0 i hi, vecExchange_state_eq r_ff 0 i hi_ff]
        congr 1; congr 1
        · funext k; simp [r_ff, vecVals_apply]
        · simp [r_ff]
      have hconn := NConnected.of_step (NStep.mk i hi hind)
      have hno := fip_decision_time (vecExchange n) DecisionProtocol.noop r_ff
        (Adversary.failureFree_isFailureFree n t) hlt
      simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal] at hck
      simp only [Formula.satisfies_and, Formula.satisfies_not,
        Formula.satisfies_commonKnowledge_existsVal] at hno
      rcases hck with h0 | h1
      · exact hno.1 ((commonKnowledge_invariant_nConnected ht hconn).mp h0)
      · exact hno.2 ((commonKnowledge_invariant_nConnected ht hconn).mp h1)
    · intro hn1
      simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
      rcases fin2_eq_zero_or_one (r.initVal i) with hv | hv
      · left
        exact (vec_ck_val_iff_of_cond ht r 0 hi (Or.inl hn1) 0).mpr
          ⟨i, by simp [vecVals_apply, hv]⟩
      · right
        exact (vec_ck_val_iff_of_cond ht r 0 hi (Or.inl hn1) 1).mpr
          ⟨i, by simp [vecVals_apply, hv]⟩
  | succ m' =>
    rw [vec_ck_iff_of_pos ht r (Nat.succ_pos m') hi]
    simp only [Nat.succ_eq_add_one]
    constructor
    · intro hgt
      exact Or.inr ⟨Nat.succ_pos m', by omega⟩
    · rintro (hn1 | ⟨_, hgt⟩)
      · omega
      · omega

/-! ### Raynal's Protocol vs. Optimal Early-Stopping Vectorized FloodSet -/

/-- Raynal's original decision protocol (Program 6, `alg:raynal`, lines 1148–1168): wait until
round `t + 1`, then decide `0` if `0` appears in `V_i`, else `1`. -/
def vecDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ VecState n) :=
  fun _ s ↦ if t + 1 ≤ s.time then Action.decide (vecMinVal s.vals) else Action.noop

/-- Optimal early-stopping decision protocol on `\exchange^R` (`sec:raynal`, lines 1174–1196):
decide `vecMinVal s.vals` as soon as `n = 1` or
`1 ≤ s.time ∧ min (t + 1) (n - 1) < s.time + max 1 (vecMissing s.vals)`. -/
def vecOptDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ VecState n) :=
  fun _ s ↦
    if n = 1 ∨ (1 ≤ s.time ∧ min (t + 1) (n - 1) < s.time + max 1 (vecMissing s.vals)) then
      Action.decide (vecMinVal s.vals)
    else Action.noop

/-- `vecOptDecision` implements `\kbp^\opt` with respect to `\exchange^R`. -/
theorem vecOpt_implementsKbpOpt {n t : ℕ} (ht : t < n) :
    ImplementsKbpOpt t (vecExchange n) (vecOptDecision n t) := by
  rw [implementsKbpOpt_iff]
  intro r m i s hs
  have hi : i ∈ r.adv.nonfailed m :=
    (runState_ne_none_iff_mem_nonfailed (vecExchange n) (vecOptDecision n t) r m i).mp
      (by simp [hs])
  have hst : s = ⟨vecVals r m i,
      (vecNewAgents r.adv m i).image (fun k ↦ (r.initVal k, k)), m⟩ := by
    have heq := runState_eq_exchangeState (vecExchange n) (vecExchange_actionIndependent n)
      (vecOptDecision n t) r m i
    rw [hs, vecExchange_state_eq r m i hi] at heq
    exact Option.some.inj heq
  have hck_iff : ∀ v : Fin 2,
      (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies
        (vecExchange n) (vecOptDecision n t) r m ↔
      CommonKnowledge (vecExchange n) DecisionProtocol.noop (existsInitVal v) r m := by
    intro v
    rw [Formula.satisfies_knows_commonKnowledge_existsVal _ _ _ hi]
    exact commonKnowledge_eq_of_actionIndependent (vecExchange n)
      (vecExchange_actionIndependent n) (vecOptDecision n t) DecisionProtocol.noop
      (existsInitVal v) r m
  subst hst
  simp only [vecOptDecision, ← beta_eq_vecMissing r m i]
  by_cases hcond : n = 1 ∨ (1 ≤ m ∧ min (t + 1) (n - 1) < m + max 1 (beta r.adv m i))
  · simp only [hcond, ↓reduceIte]
    by_cases h0 : ∃ k : Fin n, vecVals r m i k = some 0
    · rw [vecMinVal_of_zero_mem h0]
      symm
      apply kbpOptAction_eq_decide_zero
      rw [hck_iff 0, vec_ck_val_iff_of_cond ht r m hi hcond 0]
      exact h0
    · rw [vecMinVal_of_zero_not_mem h0]
      have h1 : ∃ k : Fin n, vecVals r m i k = some 1 := by
        refine ⟨i, ?_⟩
        rcases fin2_eq_zero_or_one (r.initVal i) with hv0 | hv1
        · exact absurd ⟨i, by simp [vecVals_apply, self_mem_vecKnown, hv0]⟩ h0
        · simp [vecVals_apply, self_mem_vecKnown, hv1]
      symm
      apply kbpOptAction_eq_decide_one
      · rw [hck_iff 0, vec_ck_val_iff_of_cond ht r m hi hcond 0]; exact h0
      · rw [hck_iff 1, vec_ck_val_iff_of_cond ht r m hi hcond 1]; exact h1
  · simp only [hcond, ↓reduceIte]
    have hno : ¬ (CommonKnowledge (vecExchange n) DecisionProtocol.noop (existsInitVal 0) r m ∨
        CommonKnowledge (vecExchange n) DecisionProtocol.noop (existsInitVal 1) r m) := by
      intro hor
      have hres := (vec_ck_iff ht r m hi).mp (by
        simp only [Formula.satisfies_or, Formula.satisfies_commonKnowledge_existsVal]
        exact hor)
      exact hcond hres
    symm
    apply kbpOptAction_eq_noop
    · rw [hck_iff 0]; exact fun h ↦ hno (Or.inl h)
    · rw [hck_iff 1]; exact fun h ↦ hno (Or.inr h)

/-- `vecOptDecision` satisfies Self-Agreement. -/
theorem vecOpt_selfAgreement {n t : ℕ} :
    SelfAgreement t (vecExchange n) (vecOptDecision n t) := by
  rw [selfAgreement_iff]
  intro r m₁ m₂ i v v' hle hdec₁ hdec₂
  obtain ⟨s₁, hs₁, hP₁⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₁
  obtain ⟨s₂, hs₂, hP₂⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec₂
  have hi₁ : i ∈ r.adv.nonfailed m₁ :=
    (runState_ne_none_iff_mem_nonfailed (vecExchange n) (vecOptDecision n t) r m₁ i).mp
      (by simp [hs₁])
  have hi₂ : i ∈ r.adv.nonfailed m₂ :=
    (runState_ne_none_iff_mem_nonfailed (vecExchange n) (vecOptDecision n t) r m₂ i).mp
      (by simp [hs₂])
  have hst₁ : s₁ = ⟨vecVals r m₁ i,
      (vecNewAgents r.adv m₁ i).image (fun k ↦ (r.initVal k, k)), m₁⟩ := by
    have heq := runState_eq_exchangeState (vecExchange n) (vecExchange_actionIndependent n)
      (vecOptDecision n t) r m₁ i
    rw [hs₁, vecExchange_state_eq r m₁ i hi₁] at heq
    exact Option.some.inj heq
  have hst₂ : s₂ = ⟨vecVals r m₂ i,
      (vecNewAgents r.adv m₂ i).image (fun k ↦ (r.initVal k, k)), m₂⟩ := by
    have heq := runState_eq_exchangeState (vecExchange n) (vecExchange_actionIndependent n)
      (vecOptDecision n t) r m₂ i
    rw [hs₂, vecExchange_state_eq r m₂ i hi₂] at heq
    exact Option.some.inj heq
  subst hst₁; subst hst₂
  simp only [vecOptDecision, ← beta_eq_vecMissing] at hP₁ hP₂
  have hcond₁ : n = 1 ∨ (1 ≤ m₁ ∧ min (t + 1) (n - 1) < m₁ + max 1 (beta r.adv m₁ i)) := by
    by_contra hno
    simp only [hno, ↓reduceIte] at hP₁
    cases hP₁
  have hv₁ : v = vecMinVal (vecVals r m₁ i) := by
    simp only [hcond₁, ↓reduceIte] at hP₁
    exact (Action.decide.inj hP₁).symm
  have hv₂ : v' = vecMinVal (vecVals r m₂ i) := by
    split_ifs at hP₂
    exact (Action.decide.inj hP₂).symm
  have hunif : ∀ a ∈ r.adv.nonfailed m₁, ∀ b ∈ r.adv.nonfailed m₁,
      vecKnown r.adv m₁ a = vecKnown r.adv m₁ b := by
    intro a ha b hb
    rcases hcond₁ with hn1 | ⟨hm1, hgt⟩
    · have hab : a = b := by omega
      rw [hab]
    · rw [vecKnown_eq_of_cond r.adv hm1 hi₁ hgt a ha, vecKnown_eq_of_cond r.adv hm1 hi₁ hgt b hb]
  have hKeq := vecKnown_stable r.adv m₁ hunif m₂ hle i hi₂
  have hVeq : vecVals r m₂ i = vecVals r m₁ i := by funext k; simp [vecVals_apply, hKeq]
  rw [hv₁, hv₂, hVeq]

/-- `vecOptDecision` satisfies Termination (deciding by round `min (t + 1) (n - 1)` at latest). -/
theorem vecOpt_termination {n t : ℕ} (ht : t < n) :
    Termination t (vecExchange n) (vecOptDecision n t) := by
  rw [termination_iff]
  intro r i
  refine ⟨min (t + 1) (n - 1), ?_⟩
  by_cases hi : i ∈ r.adv.nonfailed (min (t + 1) (n - 1))
  · right
    have hs := vecExchange_state_eq r (min (t + 1) (n - 1)) i hi
    rw [← runState_eq_exchangeState (vecExchange n) (vecExchange_actionIndependent n)
      (vecOptDecision n t)] at hs
    refine ⟨vecMinVal (vecVals r (min (t + 1) (n - 1)) i),
      (isDeciding_iff _ _ _ _ _ _).mpr ⟨_, hs, ?_⟩⟩
    simp only [vecOptDecision, ← beta_eq_vecMissing]
    have hcond : n = 1 ∨ (1 ≤ min (t + 1) (n - 1) ∧
        min (t + 1) (n - 1) <
          min (t + 1) (n - 1) + max 1 (beta r.adv (min (t + 1) (n - 1)) i)) := by
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr ⟨by omega, by omega⟩
    simp only [hcond, ↓reduceIte]
  · exact Or.inl hi

/-- Section 6 Optimality Theorem (`sec:raynal`, lines 1193–1196): under `t < n`, `vecOptDecision`
is an optimum SBA protocol with respect to `\exchange^R` in `Crash_t`. -/
theorem vecOpt_isOptimumSBA {n t : ℕ} (ht : t < n) :
    IsOptimumSBA t (vecExchange n) (vecOptDecision n t) :=
  isOptimumSBA_of_implementsKbpOpt
    (isSBA_of_implementsKbpOpt (vecOpt_implementsKbpOpt ht) vecOpt_selfAgreement)
    (vecOpt_implementsKbpOpt ht)
    (vecExchange_actionIndependent n)

/-- Section 6 Non-Optimality (`sec:raynal`, lines 1191–1192): Raynal's original `(t + 1)`-round
Vectorized FloodSet protocol `vecDecision` is not optimal with respect to `\exchange^R` whenever
`n = 1`, `2 ≤ t`, or `t + 1 > n - 1` (i.e., in every non-trivial regime where `vecOptDecision` can
decide strictly before round `t + 1`). -/
theorem vecDecision_not_isOptimalSBA {n t : ℕ} (ht : t < n)
    (h : n = 1 ∨ 2 ≤ t ∨ t + 1 > n - 1) :
    ¬ IsOptimalSBA t (vecExchange n) (vecDecision n t) := by
  intro hopt
  have hopt_spec := (isOptimalSBA_iff _ _ _).mp hopt
  have hOptSBA := (isOptimumSBA_iff _ _ _).mp (vecOpt_isOptimumSBA ht)
  have hle_dec_opt : ProtLe t (vecExchange n) (vecDecision n t) (vecOptDecision n t) :=
    hOptSBA.2 (vecDecision n t) hopt_spec.1
  have hle_opt_dec : ProtLe t (vecExchange n) (vecOptDecision n t) (vecDecision n t) :=
    hopt_spec.2 (vecOptDecision n t) hOptSBA.1 hle_dec_opt
  have hcontra : ∀ (r : RunId n t) (m : ℕ) (i : Fin n),
      i ∈ r.adv.nonfailed m →
      (n = 1 ∨ (1 ≤ m ∧ min (t + 1) (n - 1) < m + max 1 (beta r.adv m i))) →
      m < t + 1 → False := by
    intro r m i hi hcond hmlt
    let v₀ : Fin 2 := vecMinVal (vecVals r m i)
    have hdec_opt : isDeciding (vecExchange n) (vecOptDecision n t) i v₀ r m := by
      have hs := vecExchange_state_eq r m i hi
      rw [← runState_eq_exchangeState (vecExchange n) (vecExchange_actionIndependent n)
        (vecOptDecision n t)] at hs
      refine (isDeciding_iff _ _ _ _ _ _).mpr ⟨_, hs, ?_⟩
      simp only [vecOptDecision, ← beta_eq_vecMissing, hcond, ↓reduceIte, v₀]
    obtain ⟨v, hv⟩ := (protLe_iff _ _ _ _).mp hle_opt_dec r m i v₀ hdec_opt
    obtain ⟨s, hs, hP⟩ := (isDeciding_iff _ _ _ _ _ _).mp hv
    have hst : s = ⟨vecVals r m i,
        (vecNewAgents r.adv m i).image (fun k ↦ (r.initVal k, k)), m⟩ := by
      have heq := runState_eq_exchangeState (vecExchange n) (vecExchange_actionIndependent n)
        (vecDecision n t) r m i
      rw [hs, vecExchange_state_eq r m i hi] at heq
      exact Option.some.inj heq
    subst hst
    simp only [vecDecision] at hP
    have hnotle : ¬ t + 1 ≤ m := by omega
    simp only [hnotle, ↓reduceIte] at hP
    cases hP
  rcases h with hn1 | ht2 | htn
  · let r : RunId n t := ⟨fun _ ↦ 0, Adversary.failureFree n t⟩
    let i : Fin n := ⟨0, by omega⟩
    have hi : i ∈ r.adv.nonfailed 0 := by
      rw [Adversary.mem_nonfailed]; simp
    exact hcontra r 0 i hi (Or.inl hn1) (Nat.succ_pos t)
  · let a₁ : Fin n := ⟨1, by omega⟩
    let a₂ : Fin n := ⟨2, by omega⟩
    have ha12 : a₁ ≠ a₂ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only [a₁, a₂] at this
      omega
    let F : Adversary n t :=
      { deliver := fun _ a _ ↦ !(a == a₁ || a == a₂)
        crash_of_drop := fun _ _ _ h ↦ h
        stay_crashed := fun _ _ _ _ _ h ↦ h
        card_faulty_le := fun S hS ↦ by
          have hsub : S ⊆ ({a₁, a₂} : Finset (Fin n)) := by
            intro a ha
            obtain ⟨_, hm⟩ := hS a ha
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hnot
            push Not at hnot
            have h1 : (a == a₁) = false := beq_false_of_ne hnot.1
            have h2 : (a == a₂) = false := beq_false_of_ne hnot.2
            simp [h1, h2] at hm
          have hcard : ({a₁, a₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          exact le_trans (Finset.card_le_card hsub) (le_trans hcard ht2) }
    let r : RunId n t := ⟨fun _ ↦ 0, F⟩
    let i : Fin n := ⟨0, by omega⟩
    have hi_ne1 : i ≠ a₁ := by
      intro heq; have := congrArg Fin.val heq; dsimp only [i, a₁] at this; omega
    have hi_ne2 : i ≠ a₂ := by
      intro heq; have := congrArg Fin.val heq; dsimp only [i, a₂] at this; omega
    have hi : i ∈ r.adv.nonfailed t := by
      rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
      intro _ _
      simp [r, F, beq_false_of_ne hi_ne1, beq_false_of_ne hi_ne2]
    have hnot_known : ∀ k (u : Fin n), u ≠ a₁ → u ≠ a₂ →
        a₁ ∉ vecKnown F k u ∧ a₂ ∉ vecKnown F k u := by
      intro k
      induction k with
      | zero =>
        intro u hu1 hu2
        simp [hu1.symm, hu2.symm]
      | succ k ih =>
        intro u hu1 hu2
        have hstep : ∀ x, (x = a₁ ∨ x = a₂) → x ∉ vecKnown F (k + 1) u := by
          intro x hx hmem
          rw [vecKnown_succ, Finset.mem_union] at hmem
          rcases hmem with hprev | hrecv
          · rcases hx with rfl | rfl
            · exact (ih u hu1 hu2).1 hprev
            · exact (ih u hu1 hu2).2 hprev
          · obtain ⟨j, _, hdel, hnew⟩ := (mem_vecRecvAgents F k u x).mp hrecv
            have hjk : x ∈ vecKnown F k j := vecNewAgents_subset_vecKnown F k j hnew
            have hj1 : j ≠ a₁ := by
              intro hjeq; subst hjeq; simp [F] at hdel
            have hj2 : j ≠ a₂ := by
              intro hjeq; subst hjeq; simp [F] at hdel
            rcases hx with rfl | rfl
            · exact (ih j hj1 hj2).1 hjk
            · exact (ih j hj1 hj2).2 hjk
        exact ⟨hstep a₁ (Or.inl rfl), hstep a₂ (Or.inr rfl)⟩
    have hbeta : 2 ≤ beta F t i := by
      rw [beta_eq_card_sdiff]
      have hsub : ({a₁, a₂} : Finset (Fin n)) ⊆ Finset.univ \ vecKnown F t i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact (hnot_known t i hi_ne1 hi_ne2).1
        · exact (hnot_known t i hi_ne1 hi_ne2).2
      have hcard2 : ({a₁, a₂} : Finset (Fin n)).card = 2 := Finset.card_pair ha12
      exact le_trans (by omega) (Finset.card_le_card hsub)
    have hcond : n = 1 ∨ (1 ≤ t ∧ min (t + 1) (n - 1) < t + max 1 (beta r.adv t i)) :=
      Or.inr ⟨by omega, by change min (t + 1) (n - 1) < t + max 1 (beta F t i); omega⟩
    exact hcontra r t i hi hcond (Nat.lt_succ_self t)
  · by_cases hn1 : n = 1
    · let r : RunId n t := ⟨fun _ ↦ 0, Adversary.failureFree n t⟩
      let i : Fin n := ⟨0, by omega⟩
      have hi : i ∈ r.adv.nonfailed 0 := by rw [Adversary.mem_nonfailed]; simp
      exact hcontra r 0 i hi (Or.inl hn1) (Nat.succ_pos t)
    · let r : RunId n t := ⟨fun _ ↦ 0, Adversary.failureFree n t⟩
      let i : Fin n := ⟨0, by omega⟩
      have hi : i ∈ r.adv.nonfailed (n - 1) := by
        rw [Adversary.mem_nonfailed, Adversary.isAlive_iff_forall_lt]
        intro k _; exact Adversary.failureFree_deliver n t k i i
      have hcond : n = 1 ∨ (1 ≤ n - 1 ∧
          min (t + 1) (n - 1) < (n - 1) + max 1 (beta r.adv (n - 1) i)) :=
        Or.inr ⟨by omega, by omega⟩
      exact hcontra r (n - 1) i hi hcond (by omega)

end

end Papers.arxiv_2511_22380
