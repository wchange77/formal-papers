module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández-Pinto, Manuel Bravo,
   Gregory Chockler, Alexey Gotsman, "Fast TetraBFT: Optimizing Latency Where It Matters",
   arXiv:2606.03754, https://arxiv.org/abs/2606.03754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03754.TetraBFTLiveness
public import Papers.arxiv_2606_03754.EquivSteps
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Trace Equivalence, Higher-View Agreement, Full Agreement, and Unlocked Liveness

This module formalizes Appendix A and completes Agreement for Fast TetraBFT
(`arXiv:2606.03754`, §5 and Appendix A, Lemmas 5–7) unconditionally under standard Lean axioms.

## Main results

* `equiv_tetra_async` (Lemma 5, `lem:equiv`, async part): every execution of Fast TetraBFT
  induces an asynchronous execution of original TetraBFT (with valid adjusted inputs) having the
  exact same decisions in all views `> 0`.
* `equiv_tetra_partial_sync` (Lemma 5, `lem:equiv`, partial-synchrony part): when all correct
  processes eventually have `lock = none` from some point onwards, the induced TetraBFT execution
  also satisfies `TetraPartialSync`.
* `agree_higher_views` (Lemma 6, Appendix A): no two correct processes decide different values in
  views `> 0`.
* `fast_agreement` (§2, §5): full Agreement for Fast TetraBFT across view `0` and all views `> 0`.
* `liveness_of_eventually_unlocked` (Lemma 7, `prop:live_tetra`): if all correct processes
  eventually have `lock = none` under partial synchrony, then every correct process decides.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

section EquivMain

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
variable {f : ℕ} {F : Finset P} {initVal : P → V}

private theorem equivBlock_mem_of_not_aux
    (E : FastExecution valid initLeader leader f F initVal)
    {k : ℕ} {ev : TetraEvent P V} (hmem : ev ∈ equivBlock E k)
    (hnot : (∀ env, ev ≠ .deliver env) ∧ (∀ q y, ev ≠ .propose q y) ∧
      (∀ q y, ev ≠ .vote1 q y) ∧ ev ≠ .stutter) :
    E.events k = .tetra ev := by
  cases hek : E.events k with
  | unlock q =>
    rw [equivBlock_of_unlock hek] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hp | hsg) | rfl
    · obtain ⟨_, _, _, h⟩ := mem_syncPropose hp; exact (hnot.1 _ h).elim
    · obtain ⟨_, _, _, h⟩ := mem_syncSuggest hsg; exact (hnot.1 _ h).elim
    · exact (hnot.2.2.2 rfl).elim
  | tetra tev =>
    cases tev with
    | newView q w =>
      rw [equivBlock_of_tetra_newView hek] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem; rfl
    | deliver env =>
      rw [equivBlock_of_tetra_deliver hek] at hmem
      cases hb : env.body <;> simp only [hb] at hmem <;> (try split_ifs at hmem) <;>
        simp only [List.mem_singleton] at hmem
      all_goals (first | exact (hnot.1 _ hmem).elim | exact (hnot.2.2.2 hmem).elim)
    | propose q y =>
      rw [equivBlock_of_tetra_propose hek] at hmem
      split_ifs at hmem
      · simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hsg | rfl
        · obtain ⟨_, _, _, _, h⟩ := mem_syncSuggestView hsg; exact (hnot.1 _ h).elim
        · exact (hnot.2.1 _ _ rfl).elim
      · simp only [List.mem_singleton] at hmem; exact (hnot.2.1 _ _ hmem).elim
    | vote1 q y =>
      rw [equivBlock_of_tetra_vote1 hek] at hmem
      split_ifs at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact (hnot.1 _ rfl).elim
        · exact (hnot.2.2.1 _ _ rfl).elim
      · simp only [List.mem_singleton] at hmem; exact (hnot.2.2.1 _ _ hmem).elim
    | vote2 q y =>
      rw [equivBlock_of_tetra_vote2 hek] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem; rfl
    | vote3 q y =>
      rw [equivBlock_of_tetra_vote3 hek] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem; rfl
    | vote4 q y =>
      rw [equivBlock_of_tetra_vote4 hek] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem; rfl
    | decide q y =>
      rw [equivBlock_of_tetra_decide hek] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem; rfl
    | stutter =>
      rw [equivBlock_of_tetra_stutter hek] at hmem
      simp only [List.mem_singleton] at hmem; exact (hnot.2.2.2 hmem).elim
  | _ =>
    rw [equivBlock_of_non_tetra_ne_unlock (by rw [hek]; trivial)] at hmem
    simp only [List.mem_singleton] at hmem; exact (hnot.2.2.2 hmem).elim

/-- Assembled equivalent `TetraExecution` for any `FastExecution` under `3 * f + 1 ≤ |P|`. -/
private noncomputable def equivTetraExec (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) :
    TetraExecution valid leader f F (equivInitVal E) where
  states := equivStates E
  events := equivEvents E
  times := equivTimes E
  init_eq _ _ := rfl
  times_mono := E.times_mono.comp (blockOf_mono (equivBlock_length_pos E))
  step_valid := equiv_step_valid E
  auth_channel := equiv_auth_channel E
  prompt_propose := equiv_prompt_propose E hres
  prompt_vote1 := equiv_prompt_vote1 E
  prompt_vote2 n p x hp hpre := by
    let hne := equivBlock_length_pos E
    let k := blockOf (equivBlock E) hne n
    have hi : subIdx (equivBlock E) hne n < (equivBlock E k).length := subIdx_lt hne n
    have hst1 : (E.states (k + 1) p).startedTetra = true :=
      equiv_view_pos_implies_started E hp hpre.1
    have hsub := equivStates_substep_core_eq E k hi (p := p)
    have hcore1 := blockInv_core_eq (equiv_blockInv E hp (k + 1)) hst1
    have hn1 : n + 1 = blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n + 1 := by
      have hsum : blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n = n :=
        blockOffset_add_subIdx hne n
      omega
    have hfpre : TetraVote2Pre f (E.states (k + 1) p).tetra x := by
      rw [hn1] at hpre
      rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
      exact ⟨by rw [← hcore1.2.1, ← hsub.1]; exact h1,
        by rw [← hcore1.2.2.2.2.1, ← hsub.2.1]; exact h2,
        Q, hQ, fun s hs ↦ by
          rw [← hcore1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hsub.2.2.2.2.2.2.1,
            ← hcore1.2.1, ← hsub.1]; exact hQv s hs⟩
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote2 k p x hp hst1 hfpre
    rcases hact with hev | hdiff
    · have hn'_gt : n < blockOffset (equivBlock E) k' := by
        have h1 : n < blockOffset (equivBlock E) (k + 1) := lt_blockOffset_succ_blockOf hne n
        have h2 := (blockOffset_strictMono hne).monotone (show k + 1 ≤ k' by omega)
        omega
      refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_,
        Or.inl (equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_vote2 hev))⟩
      have h1 := equivTimes_add E (k := k') (i := 0) (hne k')
      have h2 : equivTimes E n = E.times k := rfl
      simpa [h2, hk'_t] using h1
    · obtain ⟨n', hn', ht', hv'⟩ := equiv_lift_prompt_view_change E hp rfl hk'_gt hk'_t hdiff hst1
      exact ⟨n', hn', ht', Or.inr hv'⟩
  prompt_vote3 n p x hp hpre := by
    let hne := equivBlock_length_pos E
    let k := blockOf (equivBlock E) hne n
    have hi : subIdx (equivBlock E) hne n < (equivBlock E k).length := subIdx_lt hne n
    have hst1 : (E.states (k + 1) p).startedTetra = true :=
      equiv_view_pos_implies_started E hp hpre.1
    have hsub := equivStates_substep_core_eq E k hi (p := p)
    have hcore1 := blockInv_core_eq (equiv_blockInv E hp (k + 1)) hst1
    have hn1 : n + 1 = blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n + 1 := by
      have hsum : blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n = n :=
        blockOffset_add_subIdx hne n
      omega
    have hfpre : TetraVote3Pre f (E.states (k + 1) p).tetra x := by
      rw [hn1] at hpre
      rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
      exact ⟨by rw [← hcore1.2.1, ← hsub.1]; exact h1,
        by rw [← hcore1.2.2.2.2.2.1, ← hsub.2.2.1]; exact h2,
        Q, hQ, fun s hs ↦ by
          rw [← hcore1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hsub.2.2.2.2.2.2.2.1,
            ← hcore1.2.1, ← hsub.1]; exact hQv s hs⟩
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote3 k p x hp hst1 hfpre
    rcases hact with hev | hdiff
    · have hn'_gt : n < blockOffset (equivBlock E) k' := by
        have h1 : n < blockOffset (equivBlock E) (k + 1) := lt_blockOffset_succ_blockOf hne n
        have h2 := (blockOffset_strictMono hne).monotone (show k + 1 ≤ k' by omega)
        omega
      refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_,
        Or.inl (equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_vote3 hev))⟩
      have h1 := equivTimes_add E (k := k') (i := 0) (hne k')
      have h2 : equivTimes E n = E.times k := rfl
      simpa [h2, hk'_t] using h1
    · obtain ⟨n', hn', ht', hv'⟩ := equiv_lift_prompt_view_change E hp rfl hk'_gt hk'_t hdiff hst1
      exact ⟨n', hn', ht', Or.inr hv'⟩
  prompt_vote4 n p x hp hpre := by
    let hne := equivBlock_length_pos E
    let k := blockOf (equivBlock E) hne n
    have hi : subIdx (equivBlock E) hne n < (equivBlock E k).length := subIdx_lt hne n
    have hst1 : (E.states (k + 1) p).startedTetra = true :=
      equiv_view_pos_implies_started E hp hpre.1
    have hsub := equivStates_substep_core_eq E k hi (p := p)
    have hcore1 := blockInv_core_eq (equiv_blockInv E hp (k + 1)) hst1
    have hn1 : n + 1 = blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n + 1 := by
      have hsum : blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n = n :=
        blockOffset_add_subIdx hne n
      omega
    have hfpre : TetraVote4Pre f (E.states (k + 1) p).tetra x := by
      rw [hn1] at hpre
      rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
      exact ⟨by rw [← hcore1.2.1, ← hsub.1]; exact h1,
        by rw [← hcore1.2.2.2.2.2.2.1, ← hsub.2.2.2.1]; exact h2,
        Q, hQ, fun s hs ↦ by
          rw [← hcore1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hsub.2.2.2.2.2.2.2.2.1,
            ← hcore1.2.1, ← hsub.1]; exact hQv s hs⟩
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote4 k p x hp hst1 hfpre
    rcases hact with hev | hdiff
    · have hn'_gt : n < blockOffset (equivBlock E) k' := by
        have h1 : n < blockOffset (equivBlock E) (k + 1) := lt_blockOffset_succ_blockOf hne n
        have h2 := (blockOffset_strictMono hne).monotone (show k + 1 ≤ k' by omega)
        omega
      refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_,
        Or.inl (equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_vote4 hev))⟩
      have h1 := equivTimes_add E (k := k') (i := 0) (hne k')
      have h2 : equivTimes E n = E.times k := rfl
      simpa [h2, hk'_t] using h1
    · obtain ⟨n', hn', ht', hv'⟩ := equiv_lift_prompt_view_change E hp rfl hk'_gt hk'_t hdiff hst1
      exact ⟨n', hn', ht', Or.inr hv'⟩
  prompt_decide n p x hp hpre := by
    let hne := equivBlock_length_pos E
    let k := blockOf (equivBlock E) hne n
    have hi : subIdx (equivBlock E) hne n < (equivBlock E k).length := subIdx_lt hne n
    have hst1 : (E.states (k + 1) p).startedTetra = true :=
      equiv_view_pos_implies_started E hp hpre.1
    have hsub := equivStates_substep_core_eq E k hi (p := p)
    have hcore1 := blockInv_core_eq (equiv_blockInv E hp (k + 1)) hst1
    have hn1 : n + 1 = blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n + 1 := by
      have hsum : blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n = n :=
        blockOffset_add_subIdx hne n
      omega
    have hfpre : TetraDecidePre f (E.states (k + 1) p).tetra x := by
      rw [hn1] at hpre
      rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
      exact ⟨by rw [← hcore1.2.1, ← hsub.1]; exact h1,
        by rw [← hcore1.2.2.2.2.2.2.2.1, ← hsub.2.2.2.2.1]; exact h2,
        Q, hQ, fun s hs ↦ by
          rw [← hcore1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← hsub.2.2.2.2.2.2.2.2.2,
            ← hcore1.2.1, ← hsub.1]; exact hQv s hs⟩
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_decide k p x hp hst1 hfpre
    rcases hact with hev | hdiff
    · have hn'_gt : n < blockOffset (equivBlock E) k' := by
        have h1 : n < blockOffset (equivBlock E) (k + 1) := lt_blockOffset_succ_blockOf hne n
        have h2 := (blockOffset_strictMono hne).monotone (show k + 1 ≤ k' by omega)
        omega
      refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_,
        Or.inl (equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_decide hev))⟩
      have h1 := equivTimes_add E (k := k') (i := 0) (hne k')
      have h2 : equivTimes E n = E.times k := rfl
      simpa [h2, hk'_t] using h1
    · obtain ⟨n', hn', ht', hv'⟩ := equiv_lift_prompt_view_change E hp rfl hk'_gt hk'_t hdiff hst1
      exact ⟨n', hn', ht', Or.inr hv'⟩

/-- Exact correspondence of higher-view decisions between `E` and `equivTetraExec E hres`. -/
private theorem equiv_decided_iff (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (p : P) (v : ℕ) (x : V) :
    E.DecidedHigherView p v x ↔ (equivTetraExec E hres).DecidedInView p v x := by
  constructor
  · rintro ⟨k, hk, hv⟩
    have hs := E.step_valid k; rw [hk] at hs
    have hcore := blockInv_core_eq (equiv_blockInv E hs.1 k) hs.2.1
    refine ⟨blockOffset (equivBlock E) k,
      equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_decide hk), ?_⟩
    simpa [equivTetraExec, hcore.2.1] using hv
  · rintro ⟨n, hn, hv⟩
    let hne := equivBlock_length_pos E
    let k := blockOf (equivBlock E) hne n
    let i := subIdx (equivBlock E) hne n
    have hi : i < (equivBlock E k).length := subIdx_lt hne n
    have hsum : blockOffset (equivBlock E) k + i = n := blockOffset_add_subIdx hne n
    have hmem : TetraEvent.decide p x ∈ equivBlock E k := by
      have : equivEvents E n = .decide p x := hn
      rw [← this, ← hsum, equivEvents_add E hi]; exact List.getElem_mem hi
    have hkn : E.events k = .tetra (.decide p x) :=
      equivBlock_mem_of_not_aux E hmem ⟨by simp, by simp, by simp, by simp⟩
    have hs := E.step_valid k; rw [hkn] at hs
    have hi0 : i = 0 := by rw [equivBlock_of_tetra_decide hkn] at hi; simp at hi; omega
    have hn0 : n = blockOffset (equivBlock E) k := by omega
    have hcore := blockInv_core_eq (equiv_blockInv E hs.1 k) hs.2.1
    refine ⟨k, hkn, ?_⟩
    have hv' : (equivStates E (blockOffset (equivBlock E) k) p).view = v := by
      simpa [equivTetraExec, hn0] using hv
    rw [← hcore.2.1]; exact hv'

/-! ### Advancing `syncView` past an arbitrary real-time threshold `T` -/

/-- Under `FastPartialSync` with `3 * f + 1 ≤ |P|` and `|F| ≤ f`, for any real threshold `T`
there exists a synchronized view `V ≥ ps.syncView` such that for all `v ≥ V`, every correct
process enters `v` strictly after `T`. -/
theorem fast_exists_syncView_after (E : FastExecution valid initLeader leader f F initVal)
    (ps : FastPartialSync E)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f) (T : ℝ) :
    ∃ V ≥ ps.syncView, ∀ v ≥ V, ∃ t₀, T ≤ t₀ ∧ ps.gst ≤ t₀ ∧
      (∀ p ∉ F, ∃ k, E.events k = .tetra (.newView p v) ∧
        T < E.times k ∧ ps.gst ≤ E.times k ∧ E.times k ≤ t₀) ∧
      (∀ p ∉ F, ∀ k v', E.events k = .tetra (.newView p v') → v < v' →
        t₀ + 6 * ps.δ < E.times k) := by
  classical
  have hC_card : quorumSize P f ≤ (Finset.univ \ F).card := correct_card_ge_quorum hF
  have hC_pos : 0 < (Finset.univ \ F).card := by rw [quorumSize_eq] at hC_card; omega
  obtain ⟨p₀, hp₀C⟩ := Finset.card_pos.mp hC_pos
  have hp₀F : p₀ ∉ F := (Finset.mem_sdiff.mp hp₀C).2
  have hδ : 0 < ps.δ := ps.delta_pos
  -- Lower bound the view-sync window time `t₀(ps.syncView + m)` by `ps.gst + m * (6 * ps.δ)`.
  have hgrow : ∀ m : ℕ, ∃ t₀, ps.gst + (m : ℝ) * (6 * ps.δ) ≤ t₀ ∧
      (∀ p ∉ F, ∃ k, E.events k = .tetra (.newView p (ps.syncView + m)) ∧
        ps.gst ≤ E.times k ∧ E.times k ≤ t₀) ∧
      (∀ p ∉ F, ∀ k v', E.events k = .tetra (.newView p v') →
        ps.syncView + m < v' → t₀ + 6 * ps.δ < E.times k) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨t₀, ht₀, hen, hst⟩ := ps.view_sync ps.syncView le_rfl
      exact ⟨t₀, by simpa using ht₀, hen, hst⟩
    | succ m ih =>
      obtain ⟨t_prev, ht_prev, _, hst_prev⟩ := ih
      obtain ⟨t_cur, _, hen_cur, hst_cur⟩ := ps.view_sync (ps.syncView + (m + 1)) (by omega)
      obtain ⟨k₀, hk₀_ev, _, hk₀_le⟩ := hen_cur p₀ hp₀F
      have hgt : t_prev + 6 * ps.δ < E.times k₀ :=
        hst_prev p₀ hp₀F k₀ (ps.syncView + (m + 1)) hk₀_ev (by omega)
      refine ⟨t_cur, ?_, hen_cur, hst_cur⟩
      push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((T - ps.gst) / (6 * ps.δ))
  have hm_bound : T < ps.gst + (m : ℝ) * (6 * ps.δ) := by
    have h6 : 0 < 6 * ps.δ := by linarith
    have := (div_lt_iff₀ h6).mp hm
    linarith
  obtain ⟨t_m, ht_m, _, hst_m⟩ := hgrow m
  refine ⟨ps.syncView + m + 1, by omega, fun v hv ↦ ?_⟩
  obtain ⟨t₀, ht₀_gst, hen, hst⟩ := ps.view_sync v (by omega)
  have hgt_all : ∀ p ∉ F, ∀ k, E.events k = .tetra (.newView p v) → T < E.times k := by
    intro p hp k hk
    have := hst_m p hp k v hk (by omega)
    linarith
  obtain ⟨k₀, hk₀_ev, _, hk₀_le⟩ := hen p₀ hp₀F
  have hT_le_t₀ : T ≤ t₀ := le_of_lt (lt_of_lt_of_le (hgt_all p₀ hp₀F k₀ hk₀_ev) hk₀_le)
  exact ⟨t₀, hT_le_t₀, ht₀_gst, fun p hp ↦ by
    obtain ⟨k, hk_ev, hk_gst, hk_le⟩ := hen p hp
    exact ⟨k, hk_ev, hgt_all p hp k hk_ev, hk_gst, hk_le⟩, hst⟩

/-! ### Public Theorems: Lemmas 5, 6, 7 and Full Agreement (`arXiv:2606.03754`) -/

/-- **Lemma 5 (Asynchronous part)** (`lem:equiv`, `arXiv:2606.03754` Appendix A):
For any execution of Fast TetraBFT (with `3 * f + 1 ≤ |P|`, `|F| ≤ f`, and valid initial inputs),
there exists an asynchronous execution of original TetraBFT (with valid adjusted inputs) having
the exact same set of decisions in all views `> 0`. -/
theorem equiv_tetra_async (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p)) :
    ∃ initVal' : P → V, (∀ p ∉ F, valid (initVal' p)) ∧
      ∃ E' : TetraExecution valid leader f F initVal',
        ∀ p v x, E.DecidedHigherView p v x ↔ E'.DecidedInView p v x :=
  ⟨equivInitVal E, fun _ hp ↦ equivInitVal_valid E hres hF hinitValid hp,
    equivTetraExec E hres, equiv_decided_iff E hres⟩

/-- **Lemma 5 (Partial-synchrony part)** (`lem:equiv`, `arXiv:2606.03754` Appendix A):
If in addition `E` satisfies `FastPartialSync` and all correct processes eventually have
`lock = none` from some point onwards, then the equivalent TetraBFT execution also satisfies
`TetraPartialSync`. -/
theorem equiv_tetra_partial_sync (E : FastExecution valid initLeader leader f F initVal)
    (ps : FastPartialSync E)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    (hunlock : ∀ p ∉ F, ∃ ku, ∀ k ≥ ku, (E.states k p).lock = none) :
    ∃ initVal' : P → V, (∀ p ∉ F, valid (initVal' p)) ∧
      ∃ E' : TetraExecution valid leader f F initVal',
        (∀ p v x, E.DecidedHigherView p v x ↔ E'.DecidedInView p v x) ∧
        Nonempty (TetraPartialSync E') := by
  classical
  let E' := equivTetraExec E hres
  let hne := equivBlock_length_pos E
  let C := Finset.univ \ F
  -- Find a step `k_ready p` for each `p ∈ C` after both `timeout p` and `ku p`.
  have hready_ex : ∀ c ∈ C, ∃ kr,
      (∀ k ≥ kr, (E.states k c).startedTetra = true ∧ (E.states k c).lock = none) := by
    intro c hc
    have hcF := (Finset.mem_sdiff.mp hc).2
    obtain ⟨kto, hkto⟩ := ps.eventually_timeout c hcF
    obtain ⟨ku, hku⟩ := hunlock c hcF
    refine ⟨max (kto + 1) ku, fun k hk ↦ ⟨?_, hku k (le_trans (le_max_right _ _) hk)⟩⟩
    exact fast_startedTetra_after_timeout E hkto (by have := le_max_left (kto + 1) ku; omega)
  choose kready hkready using hready_ex
  let T_ready : ℝ :=
    C.sup' (by
      have hC_card : quorumSize P f ≤ C.card := correct_card_ge_quorum hF
      have hpos : 0 < C.card := by rw [quorumSize_eq] at hC_card; omega
      exact Finset.card_pos.mp hpos)
      (fun c ↦ if h : c ∈ C then E.times (kready c h) else 0)
  let gst' : ℝ := max ps.gst T_ready + 1
  have hgst'_ge : ps.gst ≤ gst' := by
    have : ps.gst ≤ max ps.gst T_ready := le_max_left _ _; linarith
  have hready_after : ∀ k, gst' ≤ E.times k → ∀ p ∉ F,
      (E.states k p).startedTetra = true ∧ (E.states k p).lock = none := by
    intro k hk p hpF
    have hpC : p ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpF⟩
    have hle_T : E.times (kready p hpC) ≤ T_ready := by
      have := Finset.le_sup' (f := fun c ↦ if h : c ∈ C then E.times (kready c h) else 0) hpC
      simpa [hpC] using this
    have hlt_t : E.times (kready p hpC) < E.times k := by
      have : T_ready ≤ max ps.gst T_ready := le_max_right _ _; linarith
    have hk_ge : kready p hpC ≤ k := by
      by_contra hlt; push Not at hlt
      have := E.times_mono (le_of_lt hlt); linarith
    exact hkready p hpC k hk_ge
  obtain ⟨V', hV'_ge, hV'_sync⟩ := fast_exists_syncView_after E ps hres hF gst'
  have hps' : TetraPartialSync E' :=
    { gst := gst'
      δ := ps.δ
      delta_pos := ps.delta_pos
      syncView := V'
      sync_view_pos := le_trans ps.sync_view_pos hV'_ge
      timely_delivery := fun n env htn hsrcF hdestF hsent ↦ by
        let k := blockOf (equivBlock E) hne n
        let i := subIdx (equivBlock E) hne n
        have hi : i < (equivBlock E k).length := subIdx_lt hne n
        have hsum : blockOffset (equivBlock E) k + i = n := blockOffset_add_subIdx hne n
        have hk_t : gst' ≤ E.times k := htn
        have ⟨hsrc_st, hsrc_lk⟩ := hready_after k hk_t env.src hsrcF
        have ⟨hdest_st, hdest_lk⟩ := hready_after k hk_t env.dest hdestF
        -- Because `lock = none` for all correct processes at step `k`, `block k` has length 1
        -- and mirrors `E.events k` verbatim!
        have hfsent : FastSentTetraAt leader (E.states k) (E.events k) env := by
          have hn0 : equivEvents E n = (equivBlock E k)[i]'hi := by
            conv_lhs => rw [← hsum]
            exact equivEvents_add E hi
          have hsent_ev : TetraSentAt leader (equivStates E n) (equivEvents E n) env := hsent
          have hsent' : TetraSentAt leader (equivStates E n) ((equivBlock E k)[i]'hi) env := by
            simpa [hn0] using hsent_ev
          have hmem : equivEvents E n ∈ equivBlock E k := by rw [hn0]; exact List.getElem_mem hi
          have hs := E.step_valid k
          cases hek : E.events k with
          | unlock q =>
            rw [hek] at hs; rcases hs with ⟨hqF, ⟨_, l, hql, _⟩, _⟩
            rw [(hready_after k hk_t q hqF).2] at hql; cases hql
          | tetra tev =>
            rw [hek] at hs
            have hblk_len1 : ∀ (q : P), q ∉ F → (E.states k q).lock = none :=
              fun q hqF ↦ (hready_after k hk_t q hqF).2
            cases tev with
            | newView q v =>
              have hqF := hs.1
              have hblk := equivBlock_of_tetra_newView hek
              have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
              have hcore := blockInv_core_eq (equiv_blockInv E hqF k) hs.2.1
              have hn_eq : n = blockOffset (equivBlock E) k := by omega
              simp only [hblk, hi0, List.getElem_cons_zero] at hsent'
              rw [hn_eq, TetraSentAt_newView] at hsent'
              rw [FastSentTetraAt_tetra, TetraSentAt_newView]
              simpa [hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1,
                hcore.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.2.1,
                hcore.2.2.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hsent'
            | propose q x =>
              have hqF := hs.1
              have hql := hblk_len1 q hqF
              have hblk : equivBlock E k = [.propose q x] := by
                rw [equivBlock_of_tetra_propose hek, hql]; rfl
              have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
              have hcore := blockInv_core_eq (equiv_blockInv E hqF k) hs.2.1.1
              have hn_eq : n = blockOffset (equivBlock E) k := by omega
              simp only [hblk, hi0, List.getElem_cons_zero] at hsent'
              rw [hn_eq, TetraSentAt_propose] at hsent'
              rw [FastSentTetraAt_tetra, TetraSentAt_propose]
              simpa [hcore.2.1] using hsent'
            | vote1 q x =>
              have hqF := hs.1
              have hql := hblk_len1 q hqF
              have hblk : equivBlock E k = [.vote1 q x] := by
                rw [equivBlock_of_tetra_vote1 hek, hql]; rfl
              have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
              have hcore := blockInv_core_eq (equiv_blockInv E hqF k) hs.2.1.1
              have hn_eq : n = blockOffset (equivBlock E) k := by omega
              simp only [hblk, hi0, List.getElem_cons_zero] at hsent'
              rw [hn_eq, TetraSentAt_vote1] at hsent'
              rw [FastSentTetraAt_tetra, TetraSentAt_vote1]
              simpa [hcore.2.1] using hsent'
            | vote2 q x =>
              have hqF := hs.1
              have hblk := equivBlock_of_tetra_vote2 hek
              have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
              have hcore := blockInv_core_eq (equiv_blockInv E hqF k) hs.2.1
              have hn_eq : n = blockOffset (equivBlock E) k := by omega
              simp only [hblk, hi0, List.getElem_cons_zero] at hsent'
              rw [hn_eq, TetraSentAt_vote2] at hsent'
              rw [FastSentTetraAt_tetra, TetraSentAt_vote2]
              simpa [hcore.2.1] using hsent'
            | vote3 q x =>
              have hqF := hs.1
              have hblk := equivBlock_of_tetra_vote3 hek
              have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
              have hcore := blockInv_core_eq (equiv_blockInv E hqF k) hs.2.1
              have hn_eq : n = blockOffset (equivBlock E) k := by omega
              simp only [hblk, hi0, List.getElem_cons_zero] at hsent'
              rw [hn_eq, TetraSentAt_vote3] at hsent'
              rw [FastSentTetraAt_tetra, TetraSentAt_vote3]
              simpa [hcore.2.1] using hsent'
            | vote4 q x =>
              have hqF := hs.1
              have hblk := equivBlock_of_tetra_vote4 hek
              have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
              have hcore := blockInv_core_eq (equiv_blockInv E hqF k) hs.2.1
              have hn_eq : n = blockOffset (equivBlock E) k := by omega
              simp only [hblk, hi0, List.getElem_cons_zero] at hsent'
              rw [hn_eq, TetraSentAt_vote4] at hsent'
              rw [FastSentTetraAt_tetra, TetraSentAt_vote4]
              simpa [hcore.2.1] using hsent'
            | deliver env' =>
              rw [equivBlock_of_tetra_deliver hek] at hmem
              cases hb : env'.body <;> simp only [hb] at hmem <;>
                (try split_ifs at hmem) <;>
                simp only [List.mem_singleton] at hmem <;>
                rw [hmem] at hsent_ev <;> simp at hsent_ev
            | decide _ _ =>
              rw [equivBlock_of_tetra_decide hek] at hmem
              simp only [List.mem_singleton] at hmem
              rw [hmem] at hsent_ev; simp at hsent_ev
            | stutter =>
              rw [equivBlock_of_tetra_stutter hek] at hmem
              simp only [List.mem_singleton] at hmem
              rw [hmem] at hsent_ev; simp at hsent_ev
          | _ =>
            rw [equivBlock_of_non_tetra_ne_unlock (by rw [hek]; trivial)] at hmem
            simp only [List.mem_singleton] at hmem
            rw [hmem] at hsent_ev; simp at hsent_ev
        obtain ⟨k', hk'_gt, hk'_del, hk'_t⟩ :=
          ps.timely_tetra k env (le_trans hgst'_ge hk_t) hsrcF hdestF hdest_st hfsent
        have hdest_lk' : (E.states k' env.dest).lock = none :=
          (hready_after k' (le_trans hk_t (E.times_mono (le_of_lt hk'_gt))) env.dest hdestF).2
        have hn'_gt : n < blockOffset (equivBlock E) k' := by
          have h1 : n < blockOffset (equivBlock E) (k + 1) := lt_blockOffset_succ_blockOf hne n
          have h2 := (blockOffset_strictMono hne).monotone (show k + 1 ≤ k' by omega)
          omega
        refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_, ?_⟩
        · change equivEvents E (blockOffset (equivBlock E) k') = .deliver env
          have hdel_blk : equivBlock E k' = [.deliver env] := by
            rw [equivBlock_of_tetra_deliver hk'_del]
            cases env.body <;> simp [hdest_lk']
          exact equivEvents_blockOffset_of_singleton E hdel_blk
        · have ht' := equivTimes_add E (k := k') (i := 0) (hne k')
          have ht_n : E'.times n = E.times k := rfl
          change equivTimes E (blockOffset (equivBlock E) k') ≤ E'.times n + ps.δ
          rw [← Nat.add_zero (blockOffset (equivBlock E) k'), ht', ht_n]; exact hk'_t
      view_sync := fun v hv ↦ by
        obtain ⟨t₀, ht₀_gst', _, hen, hst⟩ := hV'_sync v hv
        refine ⟨t₀, ht₀_gst', fun p hp ↦ ?_, fun p hp n v' hn_ev hv' ↦ ?_⟩
        · obtain ⟨k, hk_ev, hk_gt, _, hk_le⟩ := hen p hp
          have htk : equivTimes E (blockOffset (equivBlock E) k) = E.times k := by
            simpa using equivTimes_add E (k := k) (i := 0) (hne k)
          refine ⟨blockOffset (equivBlock E) k,
            equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_newView hk_ev), ?_, ?_⟩
          · change gst' ≤ equivTimes E (blockOffset (equivBlock E) k)
            rw [htk]; exact le_of_lt hk_gt
          · change equivTimes E (blockOffset (equivBlock E) k) ≤ t₀
            rw [htk]; exact hk_le
        · let k := blockOf (equivBlock E) hne n
          have hi := subIdx_lt hne n
          have hmem : TetraEvent.newView p v' ∈ equivBlock E k := by
            have : equivEvents E n = .newView p v' := hn_ev
            rw [← this, ← blockOffset_add_subIdx hne n, equivEvents_add E hi]
            exact List.getElem_mem hi
          have hk_ev : E.events k = .tetra (.newView p v') :=
            equivBlock_mem_of_not_aux E hmem ⟨by simp, by simp, by simp, by simp⟩
          exact hst p hp k v' hk_ev hv' }
  exact ⟨equivInitVal E, fun _ hp ↦ equivInitVal_valid E hres hF hinitValid hp,
    E', equiv_decided_iff E hres, ⟨hps'⟩⟩

/-- **Lemma 6** (`arXiv:2606.03754`, Appendix A):
If two correct processes decide values `x` and `y` in views `> 0` in Fast TetraBFT, then
`x = y`. -/
theorem agree_higher_views (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    {p q : P} {v₁ v₂ : ℕ} {x y : V}
    (h₁ : E.DecidedHigherView p v₁ x) (h₂ : E.DecidedHigherView q v₂ y) :
    x = y := by
  obtain ⟨_, _, E', hiff⟩ := equiv_tetra_async E hres hF hinitValid
  exact tetra_agreement E' hres hF ((hiff p v₁ x).mp h₁) ((hiff q v₂ y).mp h₂)

/-- **Full Agreement** of Fast TetraBFT (§2, §5):
Under `3 * f + 1 ≤ |P|`, `|F| ≤ f`, and valid initial inputs, no two correct processes decide
different values (whether in view `0` or in higher views). -/
theorem fast_agreement (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    {p q : P} {x y : V} (h₁ : E.Decided p x) (h₂ : E.Decided q y) :
    x = y := by
  rcases h₁ with h₁0 | ⟨v₁, h₁h⟩ <;> rcases h₂ with h₂0 | ⟨v₂, h₂h⟩
  · exact view0_agree E hres hF h₁0 h₂0
  · exact agree_view0_and_higher_view E hres hF h₁0 h₂h
  · exact (agree_view0_and_higher_view E hres hF h₂0 h₁h).symm
  · exact agree_higher_views E hres hF hinitValid h₁h h₂h

/-- **Lemma 7** (`prop:live_tetra`, `arXiv:2606.03754` Appendix A):
Under partial synchrony and round-robin leader rotation, if all correct processes eventually have
`lock = none` from some point onwards, then every correct process eventually decides. -/
theorem liveness_of_eventually_unlocked (E : FastExecution valid initLeader leader f F initVal)
    (ps : FastPartialSync E)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    (hrr : ∀ p : P, ∀ v₀ : ℕ, ∃ v ≥ v₀, leader v = p)
    (hunlock : ∀ p ∉ F, ∃ ku, ∀ k ≥ ku, (E.states k p).lock = none) :
    ∀ p ∉ F, ∃ x, E.Decided p x := by
  obtain ⟨initVal', hinit', E', hiff, ⟨ps'⟩⟩ :=
    equiv_tetra_partial_sync E ps hres hF hinitValid hunlock
  intro p hp
  obtain ⟨x, v, hdec⟩ := tetra_liveness E' hres hF hinit' hrr ps' p hp
  exact ⟨x, Or.inr ⟨v, (hiff p v x).mpr hdec⟩⟩

/-! ### Fast-execution TetraBFT safety corollaries lifted via `equivTetraExec` -/

private theorem equiv_lift_singleton_at (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) {k : ℕ} {p : P} {ev : TetraEvent P V}
    (hp : p ∉ F) (hst : (E.states k p).startedTetra = true) (hblk : equivBlock E k = [ev]) :
    (equivTetraExec E hres).events (blockOffset (equivBlock E) k) = ev ∧
      ((equivTetraExec E hres).states (blockOffset (equivBlock E) k) p).view =
        (E.states k p).tetra.view :=
  ⟨equivEvents_blockOffset_of_singleton E hblk,
    (blockInv_core_eq (equiv_blockInv E hp k) hst).2.1⟩

private theorem equiv_lift_vote1_at (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) {k : ℕ} {p : P} {x : V}
    (hk : E.events k = .tetra (.vote1 p x)) :
    ∃ j, blockOffset (equivBlock E) k ≤ j ∧ j < blockOffset (equivBlock E) (k + 1) ∧
      (equivTetraExec E hres).events j = .vote1 p x ∧
      ((equivTetraExec E hres).states j p).view = (E.states k p).tetra.view := by
  have hs := E.step_valid k; rw [hk] at hs
  have hcore := blockInv_core_eq (equiv_blockInv E hs.1 k) hs.2.1.1
  cases hlk : (E.states k p).lock with
  | none =>
    refine ⟨blockOffset (equivBlock E) k, le_rfl,
      by rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (equivBlock_length_pos E k),
      equivEvents_blockOffset_of_singleton E (by rw [equivBlock_of_tetra_vote1 hk, hlk]; rfl),
      hcore.2.1⟩
  | some l =>
    have hblk : equivBlock E k =
        [.deliver ⟨leader (E.states k p).tetra.view, p,
          .propose ⟨(E.states k p).tetra.view, x⟩⟩, .vote1 p x] := by
      rw [equivBlock_of_tetra_vote1 hk, hlk]; rfl
    have hlt : 1 < (equivBlock E k).length := by rw [hblk]; simp
    refine ⟨blockOffset (equivBlock E) k + 1, Nat.le_add_right _ _,
      by rw [blockOffset_succ]; omega, ?_, ?_⟩
    · change equivEvents E (blockOffset (equivBlock E) k + 1) = .vote1 p x
      rw [equivEvents_add E hlt]; simp [hblk]
    · change (equivStates E (blockOffset (equivBlock E) k + 1) p).view = _
      rw [equivStates_add_foldl E k 1 (le_of_lt hlt), hblk]; simp [hcore.2.1]

/-- Lift helper: any `.vote1 p x` at step `k` in `E` yields a matching `.vote1 p x` in
`equivTetraExec E hres` at the same view. -/
theorem fast_vote1_unique_in_view (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P)
    {p : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .tetra (.vote1 p x₁)) (h₂ : E.events k₂ = .tetra (.vote1 p x₂))
    (hv : (E.states k₁ p).tetra.view = (E.states k₂ p).tetra.view) :
    k₁ = k₂ ∧ x₁ = x₂ := by
  obtain ⟨j₁, hj₁_lo, hj₁_hi, hj₁_ev, hj₁_v⟩ := equiv_lift_vote1_at E hres h₁
  obtain ⟨j₂, hj₂_lo, hj₂_hi, hj₂_ev, hj₂_v⟩ := equiv_lift_vote1_at E hres h₂
  have ⟨hjeq, hxeq⟩ := tetra_vote1_unique_in_view (equivTetraExec E hres) hj₁_ev hj₂_ev (by omega)
  have hkeq : k₁ = k₂ := by
    have h1 := blockOf_eq_of_bounds (equivBlock_length_pos E) hj₁_lo hj₁_hi
    have h2 := blockOf_eq_of_bounds (equivBlock_length_pos E) hj₂_lo hj₂_hi
    rw [hjeq] at h1; exact h1.symm.trans h2
  exact ⟨hkeq, hxeq⟩

/-- In any `FastExecution`, two `VOTE2`s by correct processes in the same view carry the same
value (lifted from `tetra_vote2_same_view_eq` via `equivTetraExec`). -/
theorem fast_vote2_same_view_eq (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .tetra (.vote2 p₁ x₁)) (h₂ : E.events k₂ = .tetra (.vote2 p₂ x₂))
    (hv : (E.states k₁ p₁).tetra.view = (E.states k₂ p₂).tetra.view) :
    x₁ = x₂ := by
  have hs₁ := E.step_valid k₁; rw [h₁] at hs₁
  have hs₂ := E.step_valid k₂; rw [h₂] at hs₂
  have ⟨he₁, hv₁⟩ := equiv_lift_singleton_at E hres hs₁.1 hs₁.2.1 (equivBlock_of_tetra_vote2 h₁)
  have ⟨he₂, hv₂⟩ := equiv_lift_singleton_at E hres hs₂.1 hs₂.2.1 (equivBlock_of_tetra_vote2 h₂)
  exact tetra_vote2_same_view_eq _ hres hF he₁ he₂ (hv₁.trans (hv.trans hv₂.symm))

/-- In any `FastExecution`, two `VOTE3`s by correct processes in the same view carry the same
value (lifted from `tetra_vote3_same_view_eq` via `equivTetraExec`). -/
theorem fast_vote3_same_view_eq (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .tetra (.vote3 p₁ x₁)) (h₂ : E.events k₂ = .tetra (.vote3 p₂ x₂))
    (hv : (E.states k₁ p₁).tetra.view = (E.states k₂ p₂).tetra.view) :
    x₁ = x₂ := by
  have hs₁ := E.step_valid k₁; rw [h₁] at hs₁
  have hs₂ := E.step_valid k₂; rw [h₂] at hs₂
  have ⟨he₁, hv₁⟩ := equiv_lift_singleton_at E hres hs₁.1 hs₁.2.1 (equivBlock_of_tetra_vote3 h₁)
  have ⟨he₂, hv₂⟩ := equiv_lift_singleton_at E hres hs₂.1 hs₂.2.1 (equivBlock_of_tetra_vote3 h₂)
  exact tetra_vote3_same_view_eq _ hres hF he₁ he₂ (hv₁.trans (hv.trans hv₂.symm))

/-- In any `FastExecution`, two `VOTE4`s by correct processes in the same view carry the same
value (lifted from `tetra_vote4_same_view_eq` via `equivTetraExec`). -/
theorem fast_vote4_same_view_eq (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .tetra (.vote4 p₁ x₁)) (h₂ : E.events k₂ = .tetra (.vote4 p₂ x₂))
    (hv : (E.states k₁ p₁).tetra.view = (E.states k₂ p₂).tetra.view) :
    x₁ = x₂ := by
  have hs₁ := E.step_valid k₁; rw [h₁] at hs₁
  have hs₂ := E.step_valid k₂; rw [h₂] at hs₂
  have ⟨he₁, hv₁⟩ := equiv_lift_singleton_at E hres hs₁.1 hs₁.2.1 (equivBlock_of_tetra_vote4 h₁)
  have ⟨he₂, hv₂⟩ := equiv_lift_singleton_at E hres hs₂.1 hs₂.2.1 (equivBlock_of_tetra_vote4 h₂)
  exact tetra_vote4_same_view_eq _ hres hF he₁ he₂ (hv₁.trans (hv.trans hv₂.symm))

/-- Forward persistence of `tetra.v1`/`tetra.prevV1` in `FastExecution` (lifted from
`tetra_v1_persist` via `equivTetraExec`). -/
theorem fast_v1_persist (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) {p : P} (hp : p ∉ F)
    {j : ℕ} {x : V} (hev : E.events j = .tetra (.vote1 p x)) :
    ∀ k > j,
      (∃ e, (E.states k p).tetra.v1 = some e ∧ (E.states j p).tetra.view ≤ e.view ∧ e.val = x) ∨
      (∃ e e', (E.states k p).tetra.v1 = some e ∧ (E.states k p).tetra.prevV1 = some e' ∧
        (E.states j p).tetra.view ≤ e'.view ∧ e'.val ≠ e.val) := by
  have hs := E.step_valid j; rw [hev] at hs
  have hst_j : (E.states j p).startedTetra = true := hs.2.1.1
  obtain ⟨n, _, hn_hi, hn_ev, hn_v⟩ := equiv_lift_vote1_at E hres hev
  intro k hk
  have hst_k : (E.states k p).startedTetra = true := fast_startedTetra_mono E (le_of_lt hk) hst_j
  have hck := blockInv_core_eq (equiv_blockInv E hp k) hst_k
  have hn_lt : n < blockOffset (equivBlock E) k :=
    lt_of_lt_of_le hn_hi ((blockOffset_strictMono (equivBlock_length_pos E)).monotone (by omega))
  have hres' :=
    tetra_v1_persist (equivTetraExec E hres) hp hn_ev (blockOffset (equivBlock E) k) hn_lt
  change (equivStates E n p).view = (E.states j p).tetra.view at hn_v
  simpa [equivTetraExec, hn_v, hck.2.2.2.2.2.2.2.2.1, hck.2.2.2.2.2.2.2.2.2.1] using hres'

/-- Forward persistence of `tetra.v2`/`tetra.prevV2` in `FastExecution` (lifted from
`tetra_v2_persist` via `equivTetraExec`). -/
theorem fast_v2_persist (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) {p : P} (hp : p ∉ F)
    {j : ℕ} {x : V} (hev : E.events j = .tetra (.vote2 p x)) :
    ∀ k > j,
      (∃ e, (E.states k p).tetra.v2 = some e ∧ (E.states j p).tetra.view ≤ e.view ∧ e.val = x) ∨
      (∃ e e', (E.states k p).tetra.v2 = some e ∧ (E.states k p).tetra.prevV2 = some e' ∧
        (E.states j p).tetra.view ≤ e'.view ∧ e'.val ≠ e.val) := by
  have hs := E.step_valid j; rw [hev] at hs
  have hst_j : (E.states j p).startedTetra = true := hs.2.1
  have ⟨hev', hcjv⟩ := equiv_lift_singleton_at E hres hp hst_j (equivBlock_of_tetra_vote2 hev)
  intro k hk
  have hst_k : (E.states k p).startedTetra = true := fast_startedTetra_mono E (le_of_lt hk) hst_j
  have hck := blockInv_core_eq (equiv_blockInv E hp k) hst_k
  have hlt : blockOffset (equivBlock E) j < blockOffset (equivBlock E) k :=
    blockOffset_strictMono (equivBlock_length_pos E) hk
  have hres' := tetra_v2_persist (equivTetraExec E hres) hp hev' (blockOffset (equivBlock E) k) hlt
  change (equivStates E (blockOffset (equivBlock E) j) p).view = (E.states j p).tetra.view at hcjv
  simpa [equivTetraExec, hcjv, hck.2.2.2.2.2.2.2.2.2.2.1,
    hck.2.2.2.2.2.2.2.2.2.2.2.1] using hres'

/-- History of `tetra.v3` at any correct process in `FastExecution`. -/
theorem fast_v3_history (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) (k : ℕ) :
    ∀ e, (E.states k p).tetra.v3 = some e →
      1 ≤ e.view ∧ e.view ≤ (E.states k p).tetra.view ∧
        ∃ j < k, E.events j = .tetra (.vote3 p e.val) ∧ (E.states j p).tetra.view = e.view := by
  induction k with
  | zero => intro e he; rw [E.init_eq p hp] at he; simp at he
  | succ k ih =>
    intro e he
    have hpres : (E.states (k + 1) p).tetra.v3 = (E.states k p).tetra.v3 →
        (E.states k p).tetra.view ≤ (E.states (k + 1) p).tetra.view →
        1 ≤ e.view ∧ e.view ≤ (E.states (k + 1) p).tetra.view ∧
          ∃ j < k + 1, E.events j = .tetra (.vote3 p e.val) ∧
            (E.states j p).tetra.view = e.view := by
      intro hv3 hvw
      rw [hv3] at he
      obtain ⟨h1, h2, j, hj, hev, hjv⟩ := ih e he
      exact ⟨h1, le_trans h2 hvw, j, Nat.lt_succ_of_lt hj, hev, hjv⟩
    rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
      ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, hlt, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
      ⟨x, hev, _, hpre, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
      try (apply hpres <;> (simp [hs]; done))
    · exact hpres (by rw [hs]; rfl) (by rw [hs]; exact le_of_lt hlt)
    · rw [hs] at he ⊢; simp only [TetraProcState.castVote3_v3, Option.some.injEq] at he
      subst he; exact ⟨hpre.1, le_rfl, k, Nat.lt_succ_self k, hev, rfl⟩

/-- History of `tetra.v4` at any correct process in `FastExecution`. -/
theorem fast_v4_history (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) (k : ℕ) :
    ∀ e, (E.states k p).tetra.v4 = some e →
      1 ≤ e.view ∧ e.view ≤ (E.states k p).tetra.view ∧
        ∃ j < k, E.events j = .tetra (.vote4 p e.val) ∧ (E.states j p).tetra.view = e.view := by
  induction k with
  | zero => intro e he; rw [E.init_eq p hp] at he; simp at he
  | succ k ih =>
    intro e he
    have hpres : (E.states (k + 1) p).tetra.v4 = (E.states k p).tetra.v4 →
        (E.states k p).tetra.view ≤ (E.states (k + 1) p).tetra.view →
        1 ≤ e.view ∧ e.view ≤ (E.states (k + 1) p).tetra.view ∧
          ∃ j < k + 1, E.events j = .tetra (.vote4 p e.val) ∧
            (E.states j p).tetra.view = e.view := by
      intro hv4 hvw
      rw [hv4] at he
      obtain ⟨h1, h2, j, hj, hev, hjv⟩ := ih e he
      exact ⟨h1, le_trans h2 hvw, j, Nat.lt_succ_of_lt hj, hev, hjv⟩
    rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
      ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, hlt, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨x, hev, _, hpre, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
      try (apply hpres <;> (simp [hs]; done))
    · exact hpres (by rw [hs]; rfl) (by rw [hs]; exact le_of_lt hlt)
    · rw [hs] at he ⊢; simp only [TetraProcState.castVote4_v4, Option.some.injEq] at he
      subst he; exact ⟨hpre.1, le_rfl, k, Nat.lt_succ_self k, hev, rfl⟩

end EquivMain

end Papers.arxiv_2606_03754
