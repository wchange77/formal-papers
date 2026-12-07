module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kelly, Barak A. Pearlmutter, Phil
   Maguire, "Concurrent Robin Hood Hashing", arXiv:1809.04339v2,
   https://arxiv.org/abs/1809.04339v2. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_04339.Defs
import Papers.arxiv_1809_04339.TraceInvariant
import Mathlib.Tactic.FinCases

/-!
# Linearizability of Concurrent `K-CAS` Robin Hood Hashing

This module proves linearizability (Section 3.4, "Proof Of Correctness", `main.tex:497-499`) of
the concurrent `K-CAS` Robin Hood hash table (`robinHoodSystem`) with respect to `setSeqSpec`,
directly using `Cslib.Distributed.ConcurrentObjects.IsLinearizable`.

The proof closes the inductive trace invariant `TraceInv` across all fine-grained transitions of
`Contains` (Fig. 7), repaired `Add` (Fig. 8), and `Remove` (Fig. 9 + `shuffle_items`), using
exact linearization points (`K_CAS` for `Add → true` and `Remove → true`, `K_CAS_load` for
`Contains → true` and `Add → false`, and the last `read_timestamp` of the probe loop for
`Contains → false` and `Remove → false`, `main.tex:498`).

## Main results

* `Papers.arxiv_1809_04339.robinHood_rhInv_of_reachable`: every reachable configuration satisfies
  the Robin Hood invariant `RHInv`.
* `Papers.arxiv_1809_04339.robinHood_isLinearizable`: every reachable configuration's history is
  linearizable with respect to `setSeqSpec` (`main.tex:497-499`).
* `Papers.arxiv_1809_04339.robinHood_isSequentiallyConsistent`: every reachable configuration's
  history is sequentially consistent.
* `Papers.arxiv_1809_04339.robinHood_nonvacuity_witness`: concrete 3-thread, 4-bucket, 2-shard
  reachable execution exercising hash collisions, backward shifting, and timestamp increments.
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

section ExecPreservation

/-- Factored timestamp-validation soundness for both `containsCheck` and `removeCheck` when
`tsLog[idx]? = none`: certifies `key ∉ tableKeys (states t_last).table`. -/
private theorem not_mem_of_check_done {P K S : Type u} [DecidableEq K] {n : ℕ}
    {hash : K → Fin n} {shard : Fin n → S} {N : ℕ}
    {states : ℕ → RobinHoodState P K S n}
    (hts_m : ∀ t < N, ∀ sh : S, (states t).timestamps sh ≤ (states (t + 1)).timestamps sh)
    (htab_ts : ∀ t < N, ∀ i : Fin n, (states (t + 1)).table i ≠ (states t).table i →
      (states t).timestamps (shard i) < (states (t + 1)).timestamps (shard i))
    (hrh : ∀ t ≤ N, RHInv hash (states t).table)
    {key : K} {tsLog : List (Fin n × ℕ)} {idx t_last t_ld_m : ℕ}
    (hpos : 0 < tsLog.length) (hidx_ge : tsLog.length ≤ idx)
    (h2 : t_last < t_ld_m) (h3 : t_ld_m < N)
    (hts_m_eq : (states t_last).timestamps (shard (advance (hash key) (tsLog.length - 1))) =
      (tsLog[tsLog.length - 1]'(by omega)).2)
    (hcull : (states t_ld_m).table (advance (hash key) (tsLog.length - 1)) = none ∨
      ∃ x, (states t_ld_m).table (advance (hash key) (tsLog.length - 1)) = some x ∧
        dfb hash x (advance (hash key) (tsLog.length - 1)) < tsLog.length - 1)
    (hprev : ∀ j (hj : j < tsLog.length - 1),
      tsLog[j]'(by omega) = (advance (hash key) j, (tsLog[j]'(by omega)).2) ∧
      ∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < t_last ∧
        (states t_ts).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2 ∧
        (states t_ld).table (advance (hash key) j) ≠ some key)
    (hchk : ∀ j (hj : j < min idx tsLog.length),
      ∃ t_chk, t_ld_m < t_chk ∧ t_chk < N ∧
        (states t_chk).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2) :
    key ∉ tableKeys (states t_last).table := by
  set m := tsLog.length - 1
  have hprev_last : ∀ j < m, (states t_last).table (advance (hash key) j) ≠ some key := by
    intro j hj
    obtain ⟨_, t_ts, t_ld, ha, hb, hts_j, hld_j⟩ := hprev j hj
    obtain ⟨t_chk, hc1, hc2, hts_chk⟩ := hchk j (by omega)
    have heq1 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt ha)
      (le_of_lt (lt_trans hb (lt_trans h2 hc1)))
      (le_of_lt hc2) (advance (hash key) j) (hts_j.trans hts_chk.symm)
    have heq2 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt (lt_trans ha hb))
      (le_of_lt (lt_trans h2 hc1)) (le_of_lt hc2) (advance (hash key) j) (hts_j.trans hts_chk.symm)
    rw [heq2, ← heq1]
    exact hld_j
  have hm_last : (states t_last).table (advance (hash key) m) =
      (states t_ld_m).table (advance (hash key) m) := by
    obtain ⟨t_chk, hc1, hc2, hts_chk⟩ := hchk m (by omega)
    exact (table_eq_of_ts_eq hts_m htab_ts (le_of_lt h2) (le_of_lt hc1) (le_of_lt hc2)
      (advance (hash key) m) (hts_m_eq.trans hts_chk.symm)).symm
  rw [mem_tableKeys_iff]
  rintro ⟨pos, hpos_k⟩
  exact (hrh t_last (by omega)).not_mem_of_cull key hprev_last
    (Or.inr (hm_last ▸ hcull)) pos hpos_k

/-- Factored `PhaseValid` preservation for `containsCheck` / `removeCheck` when one timestamp
matches and `idx` advances to `idx + 1`. -/
private theorem check_advance_valid {P K S : Type u}
    {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {N invT : ℕ}
    {states : ℕ → RobinHoodState P K S n} {actor : ℕ → Option P} {p : P}
    {key : K} {tsLog : List (Fin n × ℕ)} {idx : ℕ} {i_e : Fin n} {t_e : ℕ}
    {s' : RobinHoodState P K S n}
    (hpos : 0 < tsLog.length) (hget : tsLog[idx]? = some (i_e, t_e))
    (hmatch_ts : (states N).timestamps (shard i_e) = t_e)
    (t_last t_ld_m : ℕ) (h1 : invT < t_last) (h2 : t_last < t_ld_m) (h3 : t_ld_m < N)
    (hact_l : actor t_last = some p)
    (htab_l : (states (t_last + 1)).table = (states t_last).table)
    (hget_m : tsLog[tsLog.length - 1]'(by omega) =
      (advance (hash key) (tsLog.length - 1), (tsLog[tsLog.length - 1]'(by omega)).2))
    (hts_m_eq : (states t_last).timestamps (shard (advance (hash key) (tsLog.length - 1))) =
      (tsLog[tsLog.length - 1]'(by omega)).2)
    (hcull : (states t_ld_m).table (advance (hash key) (tsLog.length - 1)) = none ∨
      ∃ x, (states t_ld_m).table (advance (hash key) (tsLog.length - 1)) = some x ∧
        dfb hash x (advance (hash key) (tsLog.length - 1)) < tsLog.length - 1)
    (hprev : ∀ j (hj : j < tsLog.length - 1),
      tsLog[j]'(by omega) = (advance (hash key) j, (tsLog[j]'(by omega)).2) ∧
      ∃ t_ts t_ld, invT < t_ts ∧ t_ts < t_ld ∧ t_ld < t_last ∧
        (states t_ts).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2 ∧
        (states t_ld).table (advance (hash key) j) ≠ some key)
    (hchk : ∀ j (hj : j < min idx tsLog.length),
      ∃ t_chk, t_ld_m < t_chk ∧ t_chk < N ∧
        (states t_chk).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2) :
    let st' := extStates states N s'
    let act' := extActor actor N p
    ∃ (hpos' : 0 < tsLog.length),
      let m := tsLog.length - 1
      ∃ t_last' t_ld_m', invT < t_last' ∧ t_last' < t_ld_m' ∧ t_ld_m' < N + 1 ∧
        act' t_last' = some p ∧
        (st' (t_last' + 1)).table = (st' t_last').table ∧
        tsLog[m]'(by omega) = (advance (hash key) m, (tsLog[m]'(by omega)).2) ∧
        (st' t_last').timestamps (shard (advance (hash key) m)) = (tsLog[m]'(by omega)).2 ∧
        ((st' t_ld_m').table (advance (hash key) m) = none ∨
          ∃ x, (st' t_ld_m').table (advance (hash key) m) = some x ∧
            dfb hash x (advance (hash key) m) < m) ∧
        (∀ j (hj : j < m),
          tsLog[j]'(by omega) = (advance (hash key) j, (tsLog[j]'(by omega)).2) ∧
          ∃ t_ts t_ld, invT < t_ts ∧ t_ts < t_ld ∧ t_ld < t_last' ∧
            (st' t_ts).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2 ∧
            (st' t_ld).table (advance (hash key) j) ≠ some key) ∧
        (∀ j (hj : j < min (idx + 1) tsLog.length),
          ∃ t_chk, t_ld_m' < t_chk ∧ t_chk < N + 1 ∧
            (st' t_chk).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2) := by
  have hidx_lt : idx < tsLog.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hget
    nomatch hget
  have hentry : tsLog[idx]'hidx_lt = (i_e, t_e) := by
    rw [List.getElem?_eq_getElem hidx_lt] at hget
    exact Option.some.inj hget
  have hi_eq : i_e = advance (hash key) idx := by
    by_cases hlt_m : idx < tsLog.length - 1
    · have h1' := (hprev idx hlt_m).1
      rw [hentry] at h1'
      exact (Prod.mk.inj h1').1
    · have heqm : idx = tsLog.length - 1 := by omega
      have h1' := hget_m
      have h2' : tsLog[tsLog.length - 1]'(by omega) = (i_e, t_e) := by
        simpa only [heqm] using hentry
      rw [h2'] at h1'
      simpa only [heqm] using (Prod.mk.inj h1').1
  refine ⟨hpos, t_last, t_ld_m, h1, h2, by omega, by rwa [extActor_lt _ _ _ (by omega)],
    by rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact htab_l,
    hget_m, by rwa [extStates_le _ _ _ (by omega)], by rwa [extStates_le _ _ _ (by omega)],
    fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hprev j hj
    exact ⟨hg, t_ts, t_ld, ha, hb, hc, by rwa [extStates_le _ _ _ (by omega)],
      by rwa [extStates_le _ _ _ (by omega)]⟩
  · by_cases hj_old : j < idx
    · obtain ⟨t_chk, ha, hb, hts⟩ := hchk j (by omega)
      exact ⟨t_chk, ha, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
    · obtain rfl : j = idx := by omega
      refine ⟨N, h3, Nat.lt_succ_self N, ?_⟩
      rw [extStates_le _ _ _ le_rfl, hentry, ← hi_eq]
      exact hmatch_ts

/-- Preserve `TraceInv` across every fine-grained implementation step of `robinHoodStep`. -/
private theorem traceInv_exec {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S]
    {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n} {p : P}
    (hinv : TraceInv hash shard s) (hact : s.threads p ≠ .idle) :
    TraceInv hash shard (robinHoodStep hash shard s p).1 := by
  obtain ⟨N, states, actor, R, L, hinit, hsN, hts_m, htab_ts, hhist_m, hrh, hmut, hR_resp,
    hL_b, hL_st, hL_inj, hpm⟩ := hinv.witness
  subst hsN
  cases htp : (states N).threads p with
  | idle => exact absurd htp hact
  | returning resp =>
    rw [robinHoodStep_returning hash shard htp]
    exact traceInv_returning_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
      hpm htp
  | containsReadTs key dist tsLog =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hlen, hbody⟩ := hv
    rw [robinHoodStep_containsReadTs hash shard htp]; dsimp only
    refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
      ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
    refine ⟨by simp [hlen], N, hinv_lt, Nat.lt_succ_self N, extActor_self actor N p,
      by rw [extStates_succ, extStates_le _ _ _ le_rfl], ?_, ?_, ?_⟩
    · simp [hlen]
    · simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self, List.getElem_cons_zero]
      rw [extStates_le _ _ _ le_rfl]
    · intro j hj
      obtain ⟨h1, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j hj
      simp only [List.getElem_append_left (by omega : j < tsLog.length)]
      exact ⟨h1, t_ts, t_ld, ha, hb, hc, by rwa [extStates_le _ _ _ (by omega)],
        by rwa [extStates_le _ _ _ (by omega)]⟩
  | containsLoad key dist tsLog =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hlen, t_last, h1, h2, hact_l, htab_l, hget_d, hts_d, hbody⟩ := hv
    rw [robinHoodStep_containsLoad hash shard htp]; dsimp only
    cases htab : (states N).table (advance (hash key) dist) with
    | none =>
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
      refine ⟨by omega, t_last, N, h1, h2, Nat.lt_succ_self N,
        by rwa [extActor_lt _ _ _ h2],
        by rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact htab_l,
        by simpa only [hlen, Nat.add_sub_cancel] using hget_d,
        by rw [extStates_le _ _ _ (by omega)]; simpa only [hlen, Nat.add_sub_cancel] using hts_d,
        Or.inl (by
          rw [extStates_le _ _ _ le_rfl]; simpa only [hlen, Nat.add_sub_cancel] using htab),
        fun j hj => ?_, fun j hj => by omega⟩
      obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j (by omega)
      exact ⟨hg, t_ts, t_ld, ha, hb, hc, by rwa [extStates_le _ _ _ (by omega)],
        by rwa [extStates_le _ _ _ (by omega)]⟩
    | some k =>
      by_cases hkeq : k = key
      · subst hkeq
        simp only [↓reduceIte]
        have hmem : k ∈ tableKeys (states N).table := mem_tableKeys_iff.mpr ⟨_, htab⟩
        refine traceInv_linearize_step (linT := N) (table' := (states N).table)
          (ts' := (states N).timestamps)
          hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
          ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ (fun _ => le_rfl)
          (fun _ h => absurd rfl h) (hrh N le_rfl) hinv_lt le_rfl (extActor_self actor N p)
          (fun h => absurd rfl h) ?_
        rw [extStates_le _ _ _ le_rfl, extStates_succ]
        simp only [setStep_contains, hmem, decide_true]
      · simp only [hkeq, ↓reduceIte]
        by_cases hdf : dfb hash k (advance (hash key) dist) < dist
        · simp only [hdf, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
          refine ⟨by omega, t_last, N, h1, h2, Nat.lt_succ_self N,
            by rwa [extActor_lt _ _ _ h2],
            by rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact htab_l,
            by simpa only [hlen, Nat.add_sub_cancel] using hget_d,
            by
              rw [extStates_le _ _ _ (by omega)]; simpa only [hlen, Nat.add_sub_cancel] using hts_d,
            Or.inr ⟨k, by rw [extStates_le _ _ _ le_rfl]
                          simpa only [hlen, Nat.add_sub_cancel] using htab,
              by simpa only [hlen, Nat.add_sub_cancel] using hdf⟩,
            fun j hj => ?_, fun j hj => by omega⟩
          obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j (by omega)
          exact ⟨hg, t_ts, t_ld, ha, hb, hc, by rwa [extStates_le _ _ _ (by omega)],
            by rwa [extStates_le _ _ _ (by omega)]⟩
        · simp only [hdf, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
          refine ⟨hlen, fun j hj => ?_⟩
          by_cases hjd : j < dist
          · obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j hjd
            exact ⟨hg, t_ts, t_ld, ha, hb, by omega, by rwa [extStates_le _ _ _ (by omega)],
              by rwa [extStates_le _ _ _ (by omega)]⟩
          · obtain rfl : j = dist := by omega
            refine ⟨hget_d, t_last, N, h1, h2, Nat.lt_succ_self N,
              by rwa [extStates_le _ _ _ (by omega)], ?_⟩
            rw [extStates_le _ _ _ le_rfl, htab]
            intro h; exact hkeq (Option.some.inj h)
  | containsCheck key tsLog idx =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hpos, t_last, t_ld_m, h1, h2, h3, hact_l, htab_l, hget_m, hts_m_eq, hcull, hprev,
      hchk⟩ := hv
    rw [robinHoodStep_containsCheck hash shard htp]
    cases hget : tsLog[idx]? with
    | none =>
      have hnot_mem := not_mem_of_check_done hts_m htab_ts hrh hpos
        (List.getElem?_eq_none_iff.mp hget) h2 h3 hts_m_eq hcull
        (fun j hj => let ⟨hg, t1, t2, _, ha, hb, hts, hld⟩ := hprev j hj
          ⟨hg, t1, t2, ha, hb, hts, hld⟩) hchk
      refine traceInv_linearize_step (linT := t_last) (table' := (states N).table)
        (ts' := (states N).timestamps)
        hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ (fun _ => le_rfl)
        (fun _ h => absurd rfl h) (hrh N le_rfl) h1 (by omega)
        (by rw [extActor_lt _ _ _ (by omega)]; exact hact_l)
        (fun h => absurd rfl h) ?_
      rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega), htab_l]
      simp only [setStep_contains, hnot_mem, decide_false]
    | some entry =>
      rcases entry with ⟨i_e, t_e⟩
      dsimp only
      split_ifs with hne
      · refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
          hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ⟨rfl, fun _ hj => by omega⟩
      · push Not at hne
        refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
          hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
        exact check_advance_valid hpos hget hne t_last t_ld_m h1 h2 h3 hact_l htab_l hget_m
          hts_m_eq hcull hprev hchk
  | addReadTs key activeKey stepIdx activeDist tsRead modShards writes =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hle, hnd, hts, hms, hws, loaded, hlen, hne, hld, hloop⟩ := hv
    rw [robinHoodStep_addReadTs hash shard htp]; dsimp only
    by_cases hge : stepIdx ≥ n
    · simp only [hge, ↓reduceIte]
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl
        ⟨Nat.zero_le n, List.nodup_nil,
          fun _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h),
          [], rfl, fun _ h => by omega, fun _ h => by omega,
          fun _ _ _ => by rw [Nat.zero_add, applyUpdates_nil]⟩
    · simp only [hge, ↓reduceIte]
      have hlt_n : stepIdx < n := by omega
      set sh := shard (advance (hash key) stepIdx)
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
      refine ⟨hlt_n, recordShardTs_nodup sh _ hnd, ?_,
        fun s hs => let ⟨t, ht⟩ := hms s hs; ⟨t, mem_recordShardTs_of_mem ht⟩,
        hws, exists_mem_recordShardTs_self tsRead sh _, loaded, hlen, hne, ?_, hloop⟩
      · intro q hq
        rcases mem_recordShardTs_iff hq with h1 | ⟨rfl, _⟩
        · obtain ⟨t_ts, hlt', heq⟩ := hts q h1
          exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
        · exact ⟨N, Nat.lt_succ_self N, by rw [extStates_le _ _ _ le_rfl]⟩
      · intro t ht
        obtain ⟨t_ts, t_ld, ha, hb, hmem, htab⟩ := hld t ht
        exact ⟨t_ts, t_ld, ha, by omega,
          by rw [extStates_le _ _ _ (by omega)]; exact mem_recordShardTs_of_mem hmem,
          by rwa [extStates_le _ _ _ (by omega)]⟩
  | addLoad key activeKey stepIdx activeDist tsRead modShards writes =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hlt_n, hnd, hts, hms, hws, hsh_cur, loaded, hlen, hne, hld, hloop⟩ := hv
    rw [robinHoodStep_addLoad hash shard htp]; dsimp only
    set i := advance (hash key) stepIdx
    set sh := shard i
    have hwrites_not_i : ∀ op ∈ writes, op.1 ≠ i := by
      intro op hop heq
      obtain ⟨_, t, ht, hopt⟩ := hws op hop
      have := advance_inj_of_lt (hash key) (by omega) hlt_n (hopt.symm.trans heq)
      omega
    cases htab : (states N).table i with
    | none =>
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
      refine ⟨stepIdx, tsRead, addModShard modShards sh, loaded, hlen, hlt_n, hnd, rfl, ?_, ?_, ?_,
        ⟨activeKey, List.mem_append_right _ List.mem_cons_self⟩, hne, ?_, ?_⟩
      · intro q hq
        obtain ⟨t_ts, hlt', heq⟩ := hts q hq
        exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
      · intro s hs
        rcases mem_addModShard_iff.mp hs with h1 | rfl
        · exact hms s h1
        · exact hsh_cur
      · intro op hop
        rcases List.mem_append.mp hop with h1 | h2
        · exact mem_addModShard_iff.mpr (Or.inl (hws op h1).1)
        · rw [List.mem_singleton.mp h2]; exact mem_addModShard_iff.mpr (Or.inr rfl)
      · intro t ht
        obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t ht
        exact ⟨t_ts, t_ld, ha, by omega, by rwa [extStates_le _ _ _ (by omega)],
          by rwa [extStates_le _ _ _ (by omega)]⟩
      · intro T hT_loaded hT_none
        have hfuel : stepIdx + (n - stepIdx) = n := by omega
        have hseq := hloop T hT_loaded (n - stepIdx)
        rw [hfuel] at hseq
        rw [hseq]
        have hpos_f : n - stepIdx = (n - stepIdx - 1) + 1 := by omega
        rw [hpos_f]
        have hcur_i : applyUpdates T writes i = none := by
          rw [applyUpdates_eq_of_not_mem T writes hwrites_not_i]; exact hT_none
        rw [seqInsertLoop_succ_none hash (hash key) _ stepIdx activeKey activeDist _ hcur_i,
          applyUpdates_append, applyUpdates_cons, applyUpdates_nil]
    | some k =>
      by_cases hkeq : k = key
      · subst hkeq
        simp only [↓reduceIte]
        have hmem : k ∈ tableKeys (states N).table := mem_tableKeys_iff.mpr ⟨i, htab⟩
        refine traceInv_linearize_step (linT := N) (table' := (states N).table)
          (ts' := (states N).timestamps)
          hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
          ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ (fun _ => le_rfl)
          (fun _ h => absurd rfl h) (hrh N le_rfl) hinv_lt le_rfl (extActor_self actor N p)
          (fun h => absurd rfl h) ?_
        rw [extStates_le _ _ _ le_rfl, extStates_succ]
        simp only [setStep_add, hmem, ↓reduceIte]
      · simp only [hkeq, ↓reduceIte]
        obtain ⟨t_sh, ht_sh_mem⟩ := hsh_cur
        obtain ⟨t_ts_i, ht_ts_lt, ht_ts_eq⟩ := hts (sh, t_sh) ht_sh_mem
        have hne_ext : ∀ t (ht : t < stepIdx + 1),
            (loaded ++ [k])[t]'(by simp [hlen]; omega) ≠ key := by
          intro t ht
          by_cases htl : t < stepIdx
          · rw [List.getElem_append_left (by omega)]; exact hne t htl
          · obtain rfl : t = stepIdx := by omega
            simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
              List.getElem_cons_zero]
            exact hkeq
        by_cases hswap : dfb hash k i < activeDist
        · simp only [hswap, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
          refine ⟨by omega, hnd, ?_, ?_, ?_, loaded ++ [k], by simp [hlen], hne_ext, ?_, ?_⟩
          · intro q hq
            obtain ⟨t_ts, hlt', heq⟩ := hts q hq
            exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
          · intro s hs
            rcases mem_addModShard_iff.mp hs with h1 | rfl
            · exact hms s h1
            · exact ⟨t_sh, ht_sh_mem⟩
          · intro op hop
            rcases List.mem_append.mp hop with h1 | h2
            · obtain ⟨hm, t, ht, heq⟩ := hws op h1
              exact ⟨mem_addModShard_iff.mpr (Or.inl hm), t, by omega, heq⟩
            · rw [List.mem_singleton.mp h2]
              exact ⟨mem_addModShard_iff.mpr (Or.inr rfl), stepIdx, Nat.lt_succ_self _, rfl⟩
          · intro t ht
            by_cases htl : t < stepIdx
            · rw [List.getElem_append_left (by omega)]
              obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t htl
              exact ⟨t_ts, t_ld, ha, by omega, by rwa [extStates_le _ _ _ (by omega)],
                by rwa [extStates_le _ _ _ (by omega)]⟩
            · obtain rfl : t = stepIdx := by omega
              simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
                List.getElem_cons_zero]
              refine ⟨t_ts_i, N, ht_ts_lt, Nat.lt_succ_self N, ?_, ?_⟩
              · rw [extStates_le _ _ _ (by omega)]
                change (sh, (states t_ts_i).timestamps sh) ∈ tsRead
                rwa [ht_ts_eq]
              · rw [extStates_le _ _ _ le_rfl]; exact htab
          · intro T hT_ld fuel
            have hT_prev : ∀ t (ht : t < stepIdx), T (advance (hash key) t) =
                some (loaded[t]'(by omega)) := by
              intro t ht
              have h1 := hT_ld t (by omega)
              rwa [List.getElem_append_left (by omega)] at h1
            have hT_cur : T i = some k := by
              have h1 := hT_ld stepIdx (Nat.lt_succ_self _)
              simpa only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
                List.getElem_cons_zero] using h1
            have hadd_f : stepIdx + 1 + fuel = stepIdx + (fuel + 1) := by omega
            rw [hadd_f, hloop T hT_prev (fuel + 1)]
            have hcur_i : applyUpdates T writes i = some k := by
              rw [applyUpdates_eq_of_not_mem T writes hwrites_not_i]; exact hT_cur
            rw [seqInsertLoop_succ_some_lt hash (hash key) fuel stepIdx activeKey k activeDist _
              hcur_i hswap, applyUpdates_append, applyUpdates_cons, applyUpdates_nil]
        · simp only [hswap, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
          refine ⟨by omega, hnd, ?_, hms, ?_, loaded ++ [k], by simp [hlen], hne_ext, ?_, ?_⟩
          · intro q hq
            obtain ⟨t_ts, hlt', heq⟩ := hts q hq
            exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
          · intro op hop
            obtain ⟨hm, t, ht, heq⟩ := hws op hop
            exact ⟨hm, t, by omega, heq⟩
          · intro t ht
            by_cases htl : t < stepIdx
            · rw [List.getElem_append_left (by omega)]
              obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t htl
              exact ⟨t_ts, t_ld, ha, by omega, by rwa [extStates_le _ _ _ (by omega)],
                by rwa [extStates_le _ _ _ (by omega)]⟩
            · obtain rfl : t = stepIdx := by omega
              simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
                List.getElem_cons_zero]
              refine ⟨t_ts_i, N, ht_ts_lt, Nat.lt_succ_self N, ?_, ?_⟩
              · rw [extStates_le _ _ _ (by omega)]
                change (sh, (states t_ts_i).timestamps sh) ∈ tsRead
                rwa [ht_ts_eq]
              · rw [extStates_le _ _ _ le_rfl]; exact htab
          · intro T hT_ld fuel
            have hT_prev : ∀ t (ht : t < stepIdx), T (advance (hash key) t) =
                some (loaded[t]'(by omega)) := by
              intro t ht
              have h1 := hT_ld t (by omega)
              rwa [List.getElem_append_left (by omega)] at h1
            have hT_cur : T i = some k := by
              have h1 := hT_ld stepIdx (Nat.lt_succ_self _)
              simpa only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
                List.getElem_cons_zero] using h1
            have hadd_f : stepIdx + 1 + fuel = stepIdx + (fuel + 1) := by omega
            rw [hadd_f, hloop T hT_prev (fuel + 1)]
            have hcur_i : applyUpdates T writes i = some k := by
              rw [applyUpdates_eq_of_not_mem T writes hwrites_not_i]; exact hT_cur
            rw [seqInsertLoop_succ_some_ge hash (hash key) fuel stepIdx activeKey k activeDist _
              hcur_i hswap]
  | addKCas key desc =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨L_len, tsRead, modShards, loaded, hlen, hL_lt, hnd, htsOps, hts, hms, hbo, hnone_op,
      hne, hld, hloop⟩ := hv
    rw [robinHoodStep_addKCas hash shard htp]; dsimp only
    by_cases hen : desc.enabled (states N).table (states N).timestamps = true
    · simp only [hen, ↓reduceIte]
      obtain ⟨hb_en, hts_en⟩ := KCasDesc.enabled_eq_true_iff.mp hen
      rw [htsOps] at hts_en
      have hT_ld : ∀ t (ht : t < L_len),
          (states N).table (advance (hash key) t) = some (loaded[t]'(by omega)) := by
        intro t ht
        obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t ht
        have hts_now : (states N).timestamps (shard (advance (hash key) t)) =
            (states t_ts).timestamps (shard (advance (hash key) t)) :=
          hts_en _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        have h1 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt ha) (le_of_lt hb) le_rfl
          (advance (hash key) t) hts_now.symm
        have h2 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt (lt_trans ha hb)) le_rfl le_rfl
          (advance (hash key) t) hts_now.symm
        rw [h2, ← h1]; exact htab'
      have hT_none : (states N).table (advance (hash key) L_len) = none := by
        obtain ⟨v, hv_op⟩ := hnone_op
        exact hb_en _ hv_op
      have hnot_mem : key ∉ tableKeys (states N).table := by
        rw [mem_tableKeys_iff]
        rintro ⟨pos, hpos⟩
        refine (hrh N le_rfl).not_mem_of_cull key (fun s hs hsk => ?_) (Or.inr (Or.inl hT_none))
          pos hpos
        rw [hT_ld s hs] at hsk
        exact hne s hs (Option.some.inj hsk)
      have happ_eq : (desc.apply (states N).table (states N).timestamps).1 =
          (seqAdd hash (states N).table key).1 := by
        have hcont_f : seqContains hash (states N).table key = false := by
          cases hc : seqContains hash (states N).table key
          · rfl
          · exact absurd ((seqContains_eq_true_iff (hrh N le_rfl) key).mp hc) hnot_mem
        rw [seqAdd_fst_of_seqContains_false hash (states N).table key hcont_f]
        exact hloop (states N).table hT_ld hT_none
      obtain ⟨hrh', hkeys', _⟩ := seqAdd_spec (hrh N le_rfl) key (Or.inr ⟨_, hT_none⟩)
      rw [← happ_eq] at hrh' hkeys'
      refine traceInv_linearize_step (linT := N)
        (table' := (desc.apply (states N).table (states N).timestamps).1)
        (ts' := (desc.apply (states N).table (states N).timestamps).2)
        hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ ?_ ?_ hrh' hinv_lt le_rfl
        (extActor_self actor N p) (fun _ => rfl) ?_
      · intro sh
        simp only [KCasDesc.apply_snd, htsOps]
        exact applyUpdates_buildTsOps_ge hnd hts_en sh
      · intro i hne_i
        have hex_op : ∃ op ∈ desc.bucketOps, op.1 = i := by
          by_contra hnone
          push Not at hnone
          exact hne_i (applyUpdates_eq_of_not_mem (states N).table desc.bucketOps hnone)
        obtain ⟨op, hop, rfl⟩ := hex_op
        have hmod : shard op.1 ∈ modShards := hbo op hop
        obtain ⟨t_s, ht_s⟩ := hms (shard op.1) hmod
        simp only [KCasDesc.apply_snd, htsOps]
        exact applyUpdates_buildTsOps_gt_of_mem hnd hts_en ht_s hmod
      · rw [extStates_le _ _ _ le_rfl, extStates_succ]
        dsimp only
        rw [hkeys']
        simp only [setStep_add, hnot_mem, ↓reduceIte]
    · simp only [hen, Bool.false_eq_true, ↓reduceIte]
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl
        ⟨Nat.zero_le n, List.nodup_nil,
          fun _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h),
          [], rfl, fun _ h => by omega, fun _ h => by omega,
          fun _ _ _ => by rw [Nat.zero_add, applyUpdates_nil]⟩
  | removeReadTs key dist tsLog =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hlen, hbody⟩ := hv
    rw [robinHoodStep_removeReadTs hash shard htp]; dsimp only
    refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
      ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
    refine ⟨by simp [hlen], N, hinv_lt, Nat.lt_succ_self N, extActor_self actor N p,
      by rw [extStates_succ, extStates_le _ _ _ le_rfl], ?_, ?_, ?_⟩
    · simp [hlen]
    · simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self, List.getElem_cons_zero]
      rw [extStates_le _ _ _ le_rfl]
    · intro j hj
      obtain ⟨h1, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j hj
      simp only [List.getElem_append_left (by omega : j < tsLog.length)]
      exact ⟨h1, t_ts, t_ld, ha, hb, hc, by rwa [extStates_le _ _ _ (by omega)],
        by rwa [extStates_le _ _ _ (by omega)]⟩
  | removeLoad key dist tsLog =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hlen, t_last, h1, h2, hact_l, htab_l, hget_d, hts_d, hbody⟩ := hv
    rw [robinHoodStep_removeLoad hash shard htp]; dsimp only
    set i := advance (hash key) dist
    cases htab : (states N).table i with
    | none =>
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
      refine ⟨by omega, t_last, N, h1, h2, Nat.lt_succ_self N,
        by rwa [extActor_lt _ _ _ h2],
        by rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact htab_l,
        by simpa only [hlen, Nat.add_sub_cancel] using hget_d,
        by rw [extStates_le _ _ _ (by omega)]; simpa only [hlen, Nat.add_sub_cancel] using hts_d,
        Or.inl (by
          rw [extStates_le _ _ _ le_rfl]; simpa only [hlen, Nat.add_sub_cancel] using htab),
        fun j hj => ?_, fun j hj => by omega⟩
      obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j (by omega)
      exact ⟨hg, t_ts, t_ld, ha, hb, hc, by rwa [extStates_le _ _ _ (by omega)],
        by rwa [extStates_le _ _ _ (by omega)]⟩
    | some k =>
      by_cases hkeq : k = key
      · subst hkeq
        simp only [↓reduceIte]
        have hgl : tsLog.getLast? = some (tsLog[dist]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          simp only [hlen, Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by omega : dist < tsLog.length)]
        rw [hgl]; dsimp only
        refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
          hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
        refine ⟨Nat.zero_lt_of_lt i.isLt, by simp, ?_, ?_,
          List.mem_singleton.mpr (by rw [advance_zero]), fun _ h => False.elim (List.not_mem_nil h),
          [k], rfl, rfl, rfl, ?_, fun _ ht1 ht2 => by omega, ?_⟩
        · intro q hq
          rw [List.mem_singleton.mp hq]
          exact ⟨t_last, by omega, by rw [extStates_le _ _ _ (by omega)]; exact hts_d⟩
        · intro s hs
          rw [List.mem_singleton.mp hs]
          exact ⟨(tsLog[dist]'(by omega)).2, List.mem_singleton.mpr rfl⟩
        · intro t ht
          obtain rfl : t = 0 := by omega
          refine ⟨t_last, N, h2, Nat.lt_succ_self N, ?_, ?_⟩
          · rw [extStates_le _ _ _ (by omega), advance_zero, hts_d]
            exact List.mem_singleton.mpr rfl
          · rw [extStates_le _ _ _ le_rfl, advance_zero]; exact htab
        · intro T _
          funext j
          rw [applyUpdates_nil, advance_zero]
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, backwardShift_of_eq T i i (cyclicDist_self i)]
          · have hpos : 0 < cyclicDist i j := by
              have hnz : cyclicDist i j ≠ 0 := fun h => hj ((cyclicDist_eq_zero_iff i j).mp h)
              omega
            rw [Function.update_of_ne hj, backwardShift_of_gt T i j hpos]
      · simp only [hkeq, ↓reduceIte]
        by_cases hdf : dfb hash k i < dist
        · simp only [hdf, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
          refine ⟨by omega, t_last, N, h1, h2, Nat.lt_succ_self N,
            by rwa [extActor_lt _ _ _ h2],
            by rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact htab_l,
            by simpa only [hlen, Nat.add_sub_cancel] using hget_d,
            by
              rw [extStates_le _ _ _ (by omega)]; simpa only [hlen, Nat.add_sub_cancel] using hts_d,
            Or.inr ⟨k, by rw [extStates_le _ _ _ le_rfl]
                          simpa only [hlen, Nat.add_sub_cancel] using htab,
              by simpa only [hlen, Nat.add_sub_cancel] using hdf⟩,
            fun j hj => ?_, fun j hj => by omega⟩
          obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j (by omega)
          exact ⟨hg, t_ts, t_ld, ha, hb, hc, by rwa [extStates_le _ _ _ (by omega)],
            by rwa [extStates_le _ _ _ (by omega)]⟩
        · simp only [hdf, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
          refine ⟨hlen, fun j hj => ?_⟩
          by_cases hjd : j < dist
          · obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j hjd
            exact ⟨hg, t_ts, t_ld, ha, hb, by omega, by rwa [extStates_le _ _ _ (by omega)],
              by rwa [extStates_le _ _ _ (by omega)]⟩
          · obtain rfl : j = dist := by omega
            refine ⟨hget_d, t_last, N, h1, h2, Nat.lt_succ_self N,
              by rwa [extStates_le _ _ _ (by omega)], ?_⟩
            rw [extStates_le _ _ _ le_rfl, htab]
            intro h; exact hkeq (Option.some.inj h)
  | removeCheck key tsLog idx =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hpos, t_last, t_ld_m, h1, h2, h3, hact_l, htab_l, hget_m, hts_m_eq, hcull, hprev,
      hchk⟩ := hv
    rw [robinHoodStep_removeCheck hash shard htp]
    cases hget : tsLog[idx]? with
    | none =>
      have hnot_mem := not_mem_of_check_done hts_m htab_ts hrh hpos
        (List.getElem?_eq_none_iff.mp hget) h2 h3 hts_m_eq hcull
        (fun j hj => let ⟨hg, t1, t2, _, ha, hb, hts, hld⟩ := hprev j hj
          ⟨hg, t1, t2, ha, hb, hts, hld⟩) hchk
      refine traceInv_linearize_step (linT := t_last) (table' := (states N).table)
        (ts' := (states N).timestamps)
        hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ (fun _ => le_rfl)
        (fun _ h => absurd rfl h) (hrh N le_rfl) h1 (by omega)
        (by rw [extActor_lt _ _ _ (by omega)]; exact hact_l)
        (fun h => absurd rfl h) ?_
      rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega), htab_l]
      simp only [setStep_remove, hnot_mem, ↓reduceIte]
    | some entry =>
      rcases entry with ⟨i_e, t_e⟩
      dsimp only
      split_ifs with hne
      · refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
          hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ⟨rfl, fun _ hj => by omega⟩
      · push Not at hne
        refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
          hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
        exact check_advance_valid hpos hget hne t_last t_ld_m h1 h2 h3 hact_l htab_l hget_m
          hts_m_eq hcull hprev hchk
  | removeShuffleReadTs key pos shiftLen curVal tsRead modShards writes =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hsl, hnd, hts, hms, hsh_m, hws, vals, hlen, hv0, hvl, hld, hdf, hbs⟩ := hv
    rw [robinHoodStep_removeShuffleReadTs hash shard htp]; dsimp only
    have hnot_ge : ¬ shiftLen ≥ n := by omega
    simp only [hnot_ge, ↓reduceIte]
    set nextPos := advance pos (shiftLen + 1)
    set sh := shard nextPos
    set tsRead' := recordShardTs tsRead sh ((states N).timestamps sh)
    refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
      ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
    have hts' : ∀ q ∈ tsRead', ∃ t_ts < N + 1,
        (extStates states N { states N with
          threads := Function.update (states N).threads p
            (.removeShuffleLoad key pos shiftLen curVal tsRead' modShards writes) } t_ts).timestamps
            q.1 = q.2 := by
      intro q hq
      rcases mem_recordShardTs_iff hq with h1 | ⟨rfl, _⟩
      · obtain ⟨t_ts, hlt', heq⟩ := hts q h1
        exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
      · exact ⟨N, Nat.lt_succ_self N, by rw [extStates_le _ _ _ le_rfl]⟩
    have hnxt_mem : ∃ t_ts < N + 1, (sh,
        (extStates states N { states N with
          threads := Function.update (states N).threads p
            (.removeShuffleLoad key pos shiftLen curVal tsRead' modShards writes) } t_ts).timestamps
            sh) ∈ tsRead' := by
      obtain ⟨t', ht'⟩ := exists_mem_recordShardTs_self tsRead sh ((states N).timestamps sh)
      obtain ⟨t_ts, hlt', heq⟩ := hts' (sh, t') ht'
      exact ⟨t_ts, hlt', by rwa [heq]⟩
    refine ⟨hsl, recordShardTs_nodup sh _ hnd, hts',
      fun s hs => let ⟨t, ht⟩ := hms s hs; ⟨t, mem_recordShardTs_of_mem ht⟩,
      hsh_m, hws, hnxt_mem, vals, hlen, hv0, hvl, ?_, hdf, hbs⟩
    intro t ht
    obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t ht
    exact ⟨t_ts, t_ld, ha, by omega,
      by rw [extStates_le _ _ _ (by omega)]; exact mem_recordShardTs_of_mem hmem,
      by rwa [extStates_le _ _ _ (by omega)]⟩
  | removeShuffleLoad key pos shiftLen curVal tsRead modShards writes =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨hsl, hnd, hts, hms, hsh_m, hws, hnxt_ts, vals, hlen, hv0, hvl, hld, hdf, hbs⟩ := hv
    obtain ⟨t_n, htn_lt, htn_mem⟩ := hnxt_ts
    rw [robinHoodStep_removeShuffleLoad hash shard htp]; dsimp only
    set curSlot := advance pos shiftLen
    set nextPos := advance pos (shiftLen + 1)
    cases htab : (states N).table nextPos with
    | none =>
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
      refine ⟨pos, shiftLen, tsRead, modShards, vals, hlen, hsl, hnd, rfl, ?_, hms, ?_, hv0, ?_,
        hdf, ⟨t_n, N, htn_lt, Nat.lt_succ_self N, by rwa [extStates_le _ _ _ (by omega)],
          Or.inl (by rw [extStates_le _ _ _ le_rfl]; exact htab)⟩, ?_⟩
      · intro q hq
        obtain ⟨t_ts, hlt', heq⟩ := hts q hq
        exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
      · intro op hop
        rcases List.mem_append.mp hop with h1 | h2
        · exact (hws op h1).1
        · rw [List.mem_singleton.mp h2]; exact hsh_m
      · intro t ht
        obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t ht
        exact ⟨t_ts, t_ld, ha, by omega, by rwa [extStates_le _ _ _ (by omega)],
          by rwa [extStates_le _ _ _ (by omega)]⟩
      · intro T hT
        rw [applyUpdates_append, applyUpdates_cons, applyUpdates_nil]
        exact hbs T hT
    | some z =>
      by_cases hdz : dfb hash z nextPos = 0
      · simp only [hdz, ↓reduceIte]
        refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
          hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
        refine ⟨pos, shiftLen, tsRead, modShards, vals, hlen, hsl, hnd, rfl, ?_, hms, ?_, hv0, ?_,
          hdf, ⟨t_n, N, htn_lt, Nat.lt_succ_self N, by rwa [extStates_le _ _ _ (by omega)],
            Or.inr ⟨z, by rw [extStates_le _ _ _ le_rfl]; exact htab, hdz⟩⟩, ?_⟩
        · intro q hq
          obtain ⟨t_ts, hlt', heq⟩ := hts q hq
          exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
        · intro op hop
          rcases List.mem_append.mp hop with h1 | h2
          · exact (hws op h1).1
          · rw [List.mem_singleton.mp h2]; exact hsh_m
        · intro t ht
          obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t ht
          exact ⟨t_ts, t_ld, ha, by omega, by rwa [extStates_le _ _ _ (by omega)],
            by rwa [extStates_le _ _ _ (by omega)]⟩
        · intro T hT
          rw [applyUpdates_append, applyUpdates_cons, applyUpdates_nil]
          exact hbs T hT
      · simp only [hdz, ↓reduceIte]
        by_cases hlt_n1 : shiftLen + 1 < n
        · simp only [hlt_n1, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ?_
          refine ⟨hlt_n1, hnd, ?_, ?_, mem_addModShard_iff.mpr (Or.inr rfl), ?_, vals ++ [z],
            by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq
            obtain ⟨t_ts, hlt', heq⟩ := hts q hq
            exact ⟨t_ts, by omega, by rwa [extStates_le _ _ _ (by omega)]⟩
          · intro s hs
            rcases mem_addModShard_iff.mp hs with h1 | rfl
            · exact hms s h1
            · exact ⟨(states t_n).timestamps (shard nextPos), htn_mem⟩
          · intro op hop
            rcases List.mem_append.mp hop with h1 | h2
            · obtain ⟨hm, t, ht, heq⟩ := hws op h1
              exact ⟨mem_addModShard_iff.mpr (Or.inl hm), t, by omega, heq⟩
            · rw [List.mem_singleton.mp h2]
              exact ⟨mem_addModShard_iff.mpr (Or.inl hsh_m), shiftLen, Nat.lt_succ_self _, rfl⟩
          · rw [List.getElem_append_left (by omega)]; exact hv0
          · simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
              List.getElem_cons_zero]
          · intro t ht
            by_cases hle : t ≤ shiftLen
            · rw [List.getElem_append_left (by omega)]
              obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t hle
              exact ⟨t_ts, t_ld, ha, by omega, by rwa [extStates_le _ _ _ (by omega)],
                by rwa [extStates_le _ _ _ (by omega)]⟩
            · obtain rfl : t = shiftLen + 1 := by omega
              simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨t_n, N, htn_lt, Nat.lt_succ_self N, by rwa [extStates_le _ _ _ (by omega)],
                by rw [extStates_le _ _ _ le_rfl]; exact htab⟩
          · intro t ht1 ht2
            by_cases hle : t ≤ shiftLen
            · rw [List.getElem_append_left (by omega)]; exact hdf t ht1 hle
            · obtain rfl : t = shiftLen + 1 := by omega
              simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
                List.getElem_cons_zero]
              change 0 < dfb hash z nextPos
              omega
          · intro T hT
            have hT_prev :
                ∀ t (ht : t ≤ shiftLen), T (advance pos t) = some (vals[t]'(by omega)) := by
              intro t ht
              have h1 := hT t (by omega)
              rwa [List.getElem_append_left (by omega)] at h1
            have hT_nxt : T nextPos = some z := by
              have h1 := hT (shiftLen + 1) le_rfl
              simpa only [List.getElem_append_right hlen.le, hlen, Nat.sub_self,
                List.getElem_cons_zero] using h1
            have hbs_prev := hbs T hT_prev
            rw [applyUpdates_append, applyUpdates_cons, applyUpdates_nil]
            funext j
            by_cases hj1 : j = nextPos
            · subst hj1
              rw [Function.update_self,
                backwardShift_of_eq T pos nextPos (cyclicDist_advance pos hlt_n1)]
            · rw [Function.update_of_ne hj1]
              by_cases hj0 : j = curSlot
              · subst hj0
                rw [Function.update_self,
                  backwardShift_of_lt T pos curSlot
                    (by rw [cyclicDist_advance pos hsl]; omega),
                  stepFwd_advance]
                exact hT_nxt.symm
              · rw [Function.update_of_ne hj0]
                have hprev_j := congrFun hbs_prev j
                rw [Function.update_of_ne hj0] at hprev_j
                rw [hprev_j]
                have hcd_ne0 : cyclicDist pos j ≠ shiftLen := fun h =>
                  hj0 (by rw [← advance_cyclicDist pos j, h])
                have hcd_ne1 : cyclicDist pos j ≠ shiftLen + 1 := fun h =>
                  hj1 (by rw [← advance_cyclicDist pos j, h])
                by_cases hlt : cyclicDist pos j < shiftLen
                · rw [backwardShift_of_lt T pos j hlt,
                    backwardShift_of_lt T pos j (by omega)]
                · rw [backwardShift_of_gt T pos j (by omega),
                    backwardShift_of_gt T pos j (by omega)]
        · simp only [hlt_n1, ↓reduceIte]
          refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj
            hpm ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ⟨rfl, fun _ hj => by omega⟩
  | removeKCas key desc =>
    obtain ⟨_, _, hmatch⟩ := hpm p
    rw [htp] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hHp, hinvP, hv⟩ := hmatch
    cases Option.some.inj hop
    obtain ⟨pos, L_len, tsRead, modShards, vals, hlen, hL_lt, hnd, htsOps, hts, hms, hbo, hv0,
      hld, hdf, hstop_t, hbs⟩ := hv
    rw [robinHoodStep_removeKCas hash shard htp]; dsimp only
    by_cases hen : desc.enabled (states N).table (states N).timestamps = true
    · simp only [hen, ↓reduceIte]
      obtain ⟨_, hts_en⟩ := KCasDesc.enabled_eq_true_iff.mp hen
      rw [htsOps] at hts_en
      have hT_vals : ∀ t (ht : t ≤ L_len),
          (states N).table (advance pos t) = some (vals[t]'(by omega)) := by
        intro t ht
        obtain ⟨t_ts, t_ld, ha, hb, hmem, htab'⟩ := hld t ht
        have hts_now : (states N).timestamps (shard (advance pos t)) =
            (states t_ts).timestamps (shard (advance pos t)) :=
          hts_en _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        have h1 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt ha) (le_of_lt hb) le_rfl
          (advance pos t) hts_now.symm
        have h2 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt (lt_trans ha hb)) le_rfl le_rfl
          (advance pos t) hts_now.symm
        rw [h2, ← h1]; exact htab'
      have hT_pos : (states N).table pos = some key := by
        have h0 := hT_vals 0 (Nat.zero_le L_len)
        rwa [advance_zero, hv0] at h0
      have hT_stop : (states N).table (advance pos (L_len + 1)) = none ∨
          ∃ z, (states N).table (advance pos (L_len + 1)) = some z ∧
            dfb hash z (advance pos (L_len + 1)) = 0 := by
        obtain ⟨t_ts, t_ld, ha, hb, hmem, hst_c⟩ := hstop_t
        have hts_now : (states N).timestamps (shard (advance pos (L_len + 1))) =
            (states t_ts).timestamps (shard (advance pos (L_len + 1))) :=
          hts_en _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        have h1 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt ha) (le_of_lt hb) le_rfl
          (advance pos (L_len + 1)) hts_now.symm
        have h2 := table_eq_of_ts_eq hts_m htab_ts (le_of_lt (lt_trans ha hb)) le_rfl le_rfl
          (advance pos (L_len + 1)) hts_now.symm
        rwa [h2, ← h1]
      have hT_shift : ∀ t, 1 ≤ t → t ≤ L_len →
          ∃ z, (states N).table (advance pos t) = some z ∧ 0 < dfb hash z (advance pos t) :=
        fun t ht1 ht2 => ⟨vals[t]'(by omega), hT_vals t ht2, hdf t ht1 ht2⟩
      have happ_eq : (desc.apply (states N).table (states N).timestamps).1 =
          backwardShift (states N).table pos L_len := hbs (states N).table hT_vals
      obtain ⟨hrh', hkeys'⟩ := backwardShift_spec (hrh N le_rfl) hT_pos hL_lt hT_shift hT_stop
      rw [← happ_eq] at hrh' hkeys'
      have hmem : key ∈ tableKeys (states N).table := mem_tableKeys_iff.mpr ⟨pos, hT_pos⟩
      refine traceInv_linearize_step (linT := N)
        (table' := (desc.apply (states N).table (states N).timestamps).1)
        (ts' := (desc.apply (states N).table (states N).timestamps).2)
        hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ ?_ ?_ hrh' hinv_lt le_rfl
        (extActor_self actor N p) (fun _ => rfl) ?_
      · intro sh
        simp only [KCasDesc.apply_snd, htsOps]
        exact applyUpdates_buildTsOps_ge hnd hts_en sh
      · intro i hne_i
        have hex_op : ∃ op ∈ desc.bucketOps, op.1 = i := by
          by_contra hnone
          push Not at hnone
          exact hne_i (applyUpdates_eq_of_not_mem (states N).table desc.bucketOps hnone)
        obtain ⟨op, hop, rfl⟩ := hex_op
        have hmod : shard op.1 ∈ modShards := hbo op hop
        obtain ⟨t_s, ht_s⟩ := hms (shard op.1) hmod
        simp only [KCasDesc.apply_snd, htsOps]
        exact applyUpdates_buildTsOps_gt_of_mem hnd hts_en ht_s hmod
      · rw [extStates_le _ _ _ le_rfl, extStates_succ]
        dsimp only
        rw [hkeys']
        simp only [setStep_remove, hmem, ↓reduceIte]
    · simp only [hen, Bool.false_eq_true, ↓reduceIte]
      refine traceInv_local_step hinit hts_m htab_ts hhist_m hrh hmut hR_resp hL_b hL_st hL_inj hpm
        ⟨hinv_lt, hlin_lt, hR, hresp, hHp, hinvP⟩ rfl ⟨rfl, fun _ hj => by omega⟩

private theorem traceInv_of_reachable {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n}
    (hs : (robinHoodSystem P K S n hash shard).Reachable s) :
    TraceInv hash shard s := by
  refine ProgressSystem.Reachable.induction (traceInv_init hn hash shard) ?_ hs
  intro s₁ lbl s₂ _ htr hinv
  cases lbl with
  | invoke p => exact traceInv_invoke hinv htr
  | exec p done =>
    exact (Prod.mk.inj htr.2).1 ▸ traceInv_exec hinv htr.1

end ExecPreservation

/-! ### Correctness & Linearizability Theorems (§3.4, `main.tex:497-499`) -/

/-- Every reachable configuration of the concurrent `K-CAS` Robin Hood hash table preserves the
Robin Hood invariant `RHInv` (`main.tex:326, 497-499`). -/
theorem robinHood_rhInv_of_reachable {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n}
    (hs : (robinHoodSystem P K S n hash shard).Reachable s) :
    RHInv hash s.table := by
  obtain ⟨N, states, _, _, _, _, hsN, _, _, _, hrh, _⟩ := (traceInv_of_reachable hn hs).witness
  exact hsN ▸ hrh N le_rfl

/-- **Linearizability of Concurrent `K-CAS` Robin Hood Hashing** (Section 3.4, `main.tex:497-499`):
for any positive table capacity `n`, arbitrary hash function `hash : K → Fin n`, and arbitrary
timestamp sharding `shard : Fin n → S`, the concurrent history `s.history` of every reachable
configuration `s` of `robinHoodSystem` is linearizable with respect to `setSeqSpec K`. -/
theorem robinHood_isLinearizable {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n}
    (hs : (robinHoodSystem P K S n hash shard).Reachable s) :
    IsLinearizable (fun _ : Unit => setSeqSpec K) s.history := by
  obtain ⟨N, states, actor, R, L, hinit, hsN, _, _, hhist_m, _, hmut, hR_resp, hL_b, hL_st,
    hL_inj, hpm⟩ := (traceInv_of_reachable hn hs).witness
  set S_calls := orderedCalls L N
  set S_hist := S_calls.flatMap OpCall.toEvents
  have hwf : History.WellFormed (s.history ++ R) := hsN ▸ wellFormed_of_procMatch hpm
  have hmono_p : ∀ p, (L.filter fun c => decide (c.call.proc = p)).Pairwise
      (fun c₁ c₂ => c₁.linStep < c₂.linStep) := fun p => (hpm p).2.1
  have hidx_p : ∀ p, ((L.filter fun c => decide (c.call.proc = p)).map LinCall.callIdx) =
      List.range (L.filter fun c => decide (c.call.proc = p)).length := fun p => (hpm p).1
  have hcomplete_calls :
      ∀ (cs : List (OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp))),
        History.complete (cs.flatMap OpCall.toEvents) = cs.flatMap OpCall.toEvents := fun cs =>
    History.complete_eq_self_of_isSequential_even (History.isSequential_flatMap_toEvents cs)
      (by rw [History.length_flatMap_toEvents]; omega)
  refine ⟨s.history ++ R, ⟨R, hR_resp, rfl, hwf⟩, S_hist,
    History.isSequential_flatMap_toEvents S_calls, ?_, ?_, ?_⟩
  · -- Legality against `setSeqSpec K`.
    rintro ⟨⟩
    rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl, mem_setSeqSpec_allowed]
    have habs0 : tableKeys (states 0).table = ∅ := by rw [hinit]; exact tableKeys_empty
    let abs : ℕ → Finset K := fun t => tableKeys (states (min t N)).table
    have hev : EvalSet (abs 0) (orderedCalls L N) (abs N) :=
      evalSet_orderedCalls L abs hL_inj
        (fun c hc => by
          have hlt := (hL_b c hc).2.1
          simp only [abs, Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left hlt]
          exact hL_st c hc)
        (fun t hne => by
          by_cases hlt : t < N
          · simp only [abs, Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left hlt] at hne
            exact hmut t hlt hne
          · exfalso
            apply hne
            simp only [abs, Nat.min_eq_right (by omega : N ≤ t + 1),
              Nat.min_eq_right (by omega : N ≤ t)]) N
    have habs0' : abs 0 = ∅ := by simpa only [abs, Nat.zero_min] using habs0
    rw [habs0'] at hev
    exact evalSet_mem_allowed hev
  · -- Equivalence `complete (s.history ++ R) ~ S_hist`.
    intro p
    rw [History.procSubhistory_complete (s.history ++ R) p, History.procSubhistory_append]
    rw [History.procSubhistory_flatMap_toEvents]
    have hfilt_eq := filter_orderedCalls_proc L p hL_inj (hmono_p p) N
    have hlt_all : (L.filter fun c => decide (c.call.proc = p) && decide (c.linStep < N)) =
        L.filter (fun c => decide (c.call.proc = p)) :=
      List.filter_congr fun c hc => by
        have hlt := (hL_b c hc).2.1
        simp [hlt]
    rw [hlt_all] at hfilt_eq
    rw [hfilt_eq]
    obtain ⟨_, _, hm⟩ := hpm p
    rw [hsN] at hm
    cases htp : s.threads p with
    | idle =>
      rw [htp] at hm
      obtain ⟨hR, _, hH⟩ := hm
      rw [hR, List.append_nil, hH, hcomplete_calls]
    | returning resp =>
      rw [htp] at hm
      obtain ⟨hR, prev, cl, hLp, _, _, hres, hH⟩ := hm
      have hmem_cl : cl ∈ L.filter (fun c => decide (c.call.proc = p)) := by
        rw [hLp]; exact List.mem_append_right _ List.mem_cons_self
      have hclp : cl.call.proc = p := of_decide_eq_true (List.mem_filter.mp hmem_cl).2
      have hobj : cl.call.obj = () := rfl
      have hcat : (prev.map LinCall.call).flatMap OpCall.toEvents ++ [.inv p () cl.call.op] ++
          [.resp p () resp] = ((prev.map LinCall.call) ++ [cl.call]).flatMap OpCall.toEvents := by
        simp [List.flatMap_append, OpCall.toEvents, hres, hclp, hobj, List.append_assoc]
      rw [hR, hH, hLp, hcat, hcomplete_calls, List.map_append, List.map_cons, List.map_nil]
    | _ =>
      rw [htp] at hm
      obtain ⟨hR, _, op, _, _, _, _, hH, _, _⟩ := hm
      rw [hR, List.append_nil, hH, History.complete_flatMap_append_inv]
  · -- Real-time precedence `<_H ⊆ <_S`.
    intro e₀ e₁ hc₀ hc₁ hprec
    have hex_call : ∀ e : OpId P, History.IsCompletedOp (s.history ++ R) e →
        ∃ c ∈ L, c.call.proc = e.proc ∧ c.callIdx = e.idx := by
      intro e he
      have he_c := (History.isCompletedOp_complete_iff hwf e).mpr he
      have hlt_c := (History.isCompletedOp_iff_lt_length _ e).mp he_c
      have hlen_p : (History.procSubhistory (History.complete (s.history ++ R)) e.proc).length =
          2 * (L.filter fun c => decide (c.call.proc = e.proc)).length := by
        rw [History.procSubhistory_complete (s.history ++ R) e.proc, History.procSubhistory_append]
        obtain ⟨_, _, hm⟩ := hpm e.proc
        rw [hsN] at hm
        cases htp : s.threads e.proc with
        | idle =>
          rw [htp] at hm
          rw [hm.1, List.append_nil, hm.2.2, hcomplete_calls,
            History.length_flatMap_toEvents, List.length_map]
        | returning resp =>
          rw [htp] at hm
          obtain ⟨hR, prev, cl, hLp, _, _, hres, hH⟩ := hm
          have hmem_cl : cl ∈ L.filter (fun c => decide (c.call.proc = e.proc)) := by
            rw [hLp]; exact List.mem_append_right _ List.mem_cons_self
          have hclp : cl.call.proc = e.proc := of_decide_eq_true (List.mem_filter.mp hmem_cl).2
          have hobj : cl.call.obj = () := rfl
          rw [hR, hH, hLp, List.length_append, List.length_singleton]
          have hcat : (prev.map LinCall.call).flatMap OpCall.toEvents ++
              [.inv e.proc () cl.call.op] ++ [.resp e.proc () resp] =
              ((prev.map LinCall.call) ++ [cl.call]).flatMap OpCall.toEvents := by
            simp [List.flatMap_append, OpCall.toEvents, hres, hclp, hobj, List.append_assoc]
          rw [hcat, hcomplete_calls, History.length_flatMap_toEvents,
            List.length_append, List.length_map, List.length_singleton]
        | _ =>
          rw [htp] at hm
          obtain ⟨hR, _, op, _, _, _, _, hH, _, _⟩ := hm
          rw [hR, List.append_nil, hH, History.complete_flatMap_append_inv,
            History.length_flatMap_toEvents, List.length_map]
      have hidx_lt : e.idx < (L.filter fun c => decide (c.call.proc = e.proc)).length := by omega
      set Lp := L.filter fun c => decide (c.call.proc = e.proc)
      refine ⟨Lp[e.idx]'hidx_lt, (List.mem_filter.mp (List.getElem_mem hidx_lt)).1,
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hidx_lt)).2, ?_⟩
      have hm := congrArg (·[e.idx]?) (hidx_p e.proc)
      have h1 : (Lp.map LinCall.callIdx)[e.idx]? = some (Lp[e.idx]'hidx_lt).callIdx := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hidx_lt, Option.map_some]
      have h2 : (List.range Lp.length)[e.idx]? = some e.idx := by
        rw [List.getElem?_range hidx_lt]
      have hEq : some (Lp[e.idx]'hidx_lt).callIdx = some e.idx := by
        calc some (Lp[e.idx]'hidx_lt).callIdx
          _ = (Lp.map LinCall.callIdx)[e.idx]? := h1.symm
          _ = (List.range Lp.length)[e.idx]? := hm
          _ = some e.idx := h2
      exact Option.some.inj hEq
    obtain ⟨c₀, hc₀_mem, hc₀_p, hc₀_i⟩ := hex_call e₀ hc₀
    obtain ⟨c₁, hc₁_mem, hc₁_p, hc₁_i⟩ := hex_call e₁ hc₁
    obtain ⟨r, i, hr, hi, hri⟩ := hprec
    cases hr0 : c₀.respStep with
    | none =>
      have hnone := (hL_b c₀ hc₀_mem).2.2.2.2.2.2 hr0
      rw [hc₀_p, hc₀_i, hr] at hnone
      nomatch hnone
    | some t_r =>
      have hr_eq := (hL_b c₀ hc₀_mem).2.2.2.2.2.1 t_r hr0
      rw [hc₀_p, hc₀_i, hr] at hr_eq
      have hr_len : r = (states t_r).history.length := Option.some.inj hr_eq
      have hi_eq := (hL_b c₁ hc₁_mem).2.2.2.2.1
      rw [hc₁_p, hc₁_i, hi] at hi_eq
      have hi_len : i = (states c₁.invStep).history.length := Option.some.inj hi_eq
      have htr_lt_inv : t_r < c₁.invStep := by
        by_contra hge
        have hle := hist_len_mono hhist_m (by omega : c₁.invStep ≤ t_r)
          (Nat.le_of_lt ((hL_b c₀ hc₀_mem).2.2.2.1 t_r hr0).2)
        omega
      have hlin_lt : c₀.linStep < c₁.linStep := by
        have h1 := ((hL_b c₀ hc₀_mem).2.2.2.1 t_r hr0).1
        have h2 := (hL_b c₁ hc₁_mem).1
        omega
      obtain ⟨j₀, hj₀, hj₀_eq, hop₀⟩ :=
        orderedCalls_opIdAt_of_mem hL_inj hmono_p hidx_p hc₀_mem (hL_b c₀ hc₀_mem).2.1
      obtain ⟨j₁, hj₁, hj₁_eq, hop₁⟩ :=
        orderedCalls_opIdAt_of_mem hL_inj hmono_p hidx_p hc₁_mem (hL_b c₁ hc₁_mem).2.1
      have he₀_eq : opIdAt S_calls j₀ hj₀ = e₀ := by
        rw [hop₀]; exact OpId.ext hc₀_p hc₀_i
      have he₁_eq : opIdAt S_calls j₁ hj₁ = e₁ := by
        rw [hop₁]; exact OpId.ext hc₁_p hc₁_i
      rw [← he₀_eq, ← he₁_eq]
      refine (prec_flatMap_toEvents_opIdAt_iff S_calls hj₀ hj₁).mpr ?_
      rw [hj₀_eq, hj₁_eq]
      exact orderedCalls_length_lt_of_linStep_lt hL_inj hc₀_mem hlin_lt

/-- Every reachable configuration of `robinHoodSystem` is sequentially consistent. -/
theorem robinHood_isSequentiallyConsistent {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n}
    (hs : (robinHoodSystem P K S n hash shard).Reachable s) :
    IsSequentiallyConsistent (fun _ : Unit => setSeqSpec K) s.history :=
  (robinHood_isLinearizable hn hs).isSequentiallyConsistent

/-! ### Concrete Multi-Thread Reachability Example -/

/-- Concrete reachable execution of `robinHoodSystem`: with `3` threads
(`P = Fin 3`), `3` keys (`K = Fin 3`), `4` buckets (`n = 4`), `2` coarse timestamp shards
(`S = Fin 2`, 2 buckets per shard), and colliding hash `hash 0 = 0, hash 1 = 0, hash 2 = 1`, there
exists a reachable configuration after `Add 0`, colliding `Add 1`, `Add 2`, and `Remove 1` (with
backward shifting) that satisfies `RHInv` and `IsLinearizable` with key set `{0, 2}`,
incremented timestamp, and 8 history events. -/
theorem robinHood_nonvacuity_witness :
    let hash : Fin 3 → Fin 4 := fun k =>
      if k = 0 then ⟨0, by omega⟩ else if k = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    let shard : Fin 4 → Fin 2 := fun i => ⟨i.val / 2, by omega⟩
    let sys := robinHoodSystem (Fin 3) (Fin 3) (Fin 2) 4 hash shard
    ∃ s : RobinHoodState (Fin 3) (Fin 3) (Fin 2) 4,
      sys.Reachable s ∧
      RHInv hash s.table ∧
      IsLinearizable (fun _ : Unit => setSeqSpec (Fin 3)) s.history ∧
      tableKeys s.table = {0, 2} ∧
      0 < s.timestamps ⟨0, by omega⟩ ∧
      s.history.length = 8 := by
  let hash : Fin 3 → Fin 4 := fun k =>
    if k = 0 then ⟨0, by omega⟩ else if k = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let shard : Fin 4 → Fin 2 := fun i => ⟨i.val / 2, by omega⟩
  let sys := robinHoodSystem (Fin 3) (Fin 3) (Fin 2) 4 hash shard
  have hstep : ∀ {st st' : RobinHoodState (Fin 3) (Fin 3) (Fin 2) 4} (p : Fin 3),
      sys.Reachable st → st.threads p ≠ .idle →
      (robinHoodStep hash shard st p).1 = st' → sys.Reachable st' := fun p hr ha he =>
    he ▸ hr.step (lbl := .exec p (robinHoodStep hash shard _ p).2) ⟨ha, rfl⟩
  let mkState (tab : Fin 4 → Option (Fin 3)) (ts : Fin 2 → ℕ)
      (h : History (Fin 3) (fun _ : Unit => SetOp (Fin 3)) (fun _ : Unit => SetResp)) :
      RobinHoodState (Fin 3) (Fin 3) (Fin 2) 4 :=
    { table := tab, timestamps := ts, threads := fun _ => .idle, history := h }
  let setTh (st : RobinHoodState (Fin 3) (Fin 3) (Fin 2) 4) (p : Fin 3)
      (ph : RobinHoodPhase (Fin 3) (Fin 2) 4) (h : History (Fin 3) (fun _ : Unit => SetOp (Fin 3))
        (fun _ : Unit => SetResp)) : RobinHoodState (Fin 3) (Fin 3) (Fin 2) 4 :=
    { st with threads := Function.update st.threads p ph, history := h }
  have hth_set : ∀ st p ph h, (setTh st p ph h).threads p = ph := fun st p ph _ =>
    Function.update_self p ph st.threads
  have hret : ∀ {st st' : RobinHoodState (Fin 3) (Fin 3) (Fin 2) 4} (p : Fin 3) (r : SetResp),
      sys.Reachable (setTh st p (.returning r) st.history) →
      st.threads = (fun _ => .idle) →
      st' = { st with history := st.history ++ [Event.resp p () r] } →
      sys.Reachable st' := by
    intro st st' p r hr hth hst'
    refine hstep p hr (by simp [setTh]) ?_
    rw [hst', robinHoodStep_returning hash shard (hth_set _ _ _ _)]
    apply RobinHoodState.ext <;> simp [setTh, hth]
  let h1 : History (Fin 3) (fun _ : Unit => SetOp (Fin 3)) (fun _ : Unit => SetResp) :=
    [Event.inv 0 () (.add 0), Event.resp 0 () (.addRet true)]
  let st1 := mkState
    (fun i => if i.val = 0 then some 0 else none)
    (fun sh => if sh.val = 0 then 1 else 0) h1
  have hr1 : sys.Reachable st1 := by
    let b0 := robinHoodInit (Fin 3) (Fin 3) (Fin 2) 4
    have h0 : sys.Reachable (setTh b0 0 (.addReadTs 0 0 0 0 [] [] [])
        [Event.inv 0 () (.add 0)]) :=
      (ProgressSystem.Reachable.init sys).step (lbl := .invoke 0) ⟨rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩
    have h1a : sys.Reachable (setTh b0 0
        (.addLoad 0 0 0 0 [(⟨0, by omega⟩, 0)] [] []) [Event.inv 0 () (.add 0)]) :=
      hstep 0 h0 (by simp [setTh]) (by
        rw [robinHoodStep_addReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, b0, advance_eq_add, Fin.add_def, hash, shard])
    have h1b : sys.Reachable (setTh b0 0
        (.addKCas 0 ⟨[(⟨0, by omega⟩, none, some 0)], [(⟨0, by omega⟩, 0, 1)]⟩)
        [Event.inv 0 () (.add 0)]) :=
      hstep 0 h1a (by simp [setTh]) (by
        rw [robinHoodStep_addLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, b0, advance_eq_add, Fin.add_def, hash, shard])
    have h1c : sys.Reachable (setTh { st1 with history := [Event.inv 0 () (.add 0)] } 0
        (.returning (.addRet true)) [Event.inv 0 () (.add 0)]) := by
      refine hstep 0 h1b (by simp [setTh]) ?_
      rw [robinHoodStep_addKCas hash shard (hth_set _ _ _ _)]
      apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [setTh, st1, mkState, b0]
      · funext i; fin_cases i <;> simp [setTh, st1, mkState, b0]
      · funext i; fin_cases i <;> simp [setTh, st1, mkState, b0]
      · simp [setTh, b0]
    exact hret 0 (.addRet true) h1c rfl rfl
  let h2 := h1 ++ [Event.inv 1 () (.add 1), Event.resp 1 () (.addRet true)]
  let st2 := mkState
    (fun i => if i.val = 0 then some 0 else if i.val = 1 then some 1 else none)
    (fun sh => if sh.val = 0 then 2 else 0) h2
  have hr2 : sys.Reachable st2 := by
    let hi := h1 ++ [Event.inv 1 () (.add 1)]
    have h0 : sys.Reachable (setTh st1 1 (.addReadTs 1 1 0 0 [] [] []) hi) :=
      hr1.step (lbl := .invoke 1) ⟨rfl, Or.inr (Or.inl ⟨1, rfl⟩)⟩
    have h1a : sys.Reachable (setTh st1 1 (.addLoad 1 1 0 0 [(⟨0, by omega⟩, 1)] [] []) hi) :=
      hstep 1 h0 (by simp [setTh]) (by
        rw [robinHoodStep_addReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, st1, mkState, advance_eq_add, Fin.add_def, hash, shard])
    have h1b : sys.Reachable (setTh st1 1
        (.addReadTs 1 1 1 1 [(⟨0, by omega⟩, 1)] [] []) hi) :=
      hstep 1 h1a (by simp [setTh]) (by
        rw [robinHoodStep_addLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st1, mkState, advance_eq_add, Fin.add_def, hash, dfb_eq_sub_val])
    have h1c : sys.Reachable (setTh st1 1 (.addLoad 1 1 1 1 [(⟨0, by omega⟩, 1)] [] []) hi) :=
      hstep 1 h1b (by simp [setTh]) (by
        rw [robinHoodStep_addReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, st1, mkState, advance_eq_add, Fin.add_def, hash, shard,
          recordShardTs_singleton])
    have h1d : sys.Reachable (setTh st1 1
        (.addKCas 1 ⟨[(⟨1, by omega⟩, none, some 1)], [(⟨0, by omega⟩, 1, 2)]⟩) hi) :=
      hstep 1 h1c (by simp [setTh]) (by
        rw [robinHoodStep_addLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st1, mkState, advance_eq_add, Fin.add_def, hash, shard])
    have h1e :
        sys.Reachable (setTh { st2 with history := hi } 1 (.returning (.addRet true)) hi) := by
      refine hstep 1 h1d (by simp [setTh]) ?_
      rw [robinHoodStep_addKCas hash shard (hth_set _ _ _ _)]
      apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [setTh, st1, st2, mkState]
      · funext i; fin_cases i <;> simp [setTh, st1, st2, mkState]
      · funext i; fin_cases i <;> simp [setTh, st1, st2, mkState]
      · simp [setTh, st1, mkState]
    exact hret 1 (.addRet true) h1e rfl (by simp [st2, mkState, h2, hi, List.append_assoc])
  let h3 := h2 ++ [Event.inv 2 () (.add 2), Event.resp 2 () (.addRet true)]
  let st3 := mkState
    (fun i => if i.val = 0 then some 0 else if i.val = 1 then some 1
      else if i.val = 2 then some 2 else none)
    (fun sh => if sh.val = 0 then 2 else 1) h3
  have hr3 : sys.Reachable st3 := by
    let hi := h2 ++ [Event.inv 2 () (.add 2)]
    have h0 : sys.Reachable (setTh st2 2 (.addReadTs 2 2 0 0 [] [] []) hi) :=
      hr2.step (lbl := .invoke 2) ⟨rfl, Or.inr (Or.inl ⟨2, rfl⟩)⟩
    have h1a : sys.Reachable (setTh st2 2 (.addLoad 2 2 0 0 [(⟨0, by omega⟩, 2)] [] []) hi) :=
      hstep 2 h0 (by simp [setTh]) (by
        rw [robinHoodStep_addReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, st2, mkState, advance_eq_add, Fin.add_def, hash, shard])
    have h1b : sys.Reachable (setTh st2 2
        (.addReadTs 2 2 1 1 [(⟨0, by omega⟩, 2)] [] []) hi) :=
      hstep 2 h1a (by simp [setTh]) (by
        rw [robinHoodStep_addLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st2, mkState, advance_eq_add, Fin.add_def, hash, dfb_eq_sub_val])
    have h1c : sys.Reachable (setTh st2 2
        (.addLoad 2 2 1 1 [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 0)] [] []) hi) :=
      hstep 2 h1b (by simp [setTh]) (by
        rw [robinHoodStep_addReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, st2, mkState, advance_eq_add, Fin.add_def, hash, shard,
          recordShardTs_singleton])
    have h1d : sys.Reachable (setTh st2 2
        (.addKCas 2 ⟨[(⟨2, by omega⟩, none, some 2)],
          [(⟨0, by omega⟩, 2, 2), (⟨1, by omega⟩, 0, 1)]⟩) hi) :=
      hstep 2 h1c (by simp [setTh]) (by
        rw [robinHoodStep_addLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st2, mkState, advance_eq_add, Fin.add_def, hash, shard])
    have h1e :
        sys.Reachable (setTh { st3 with history := hi } 2 (.returning (.addRet true)) hi) := by
      refine hstep 2 h1d (by simp [setTh]) ?_
      rw [robinHoodStep_addKCas hash shard (hth_set _ _ _ _)]
      apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [setTh, st2, st3, mkState]
      · funext i; fin_cases i <;> simp [setTh, st2, st3, mkState]
      · funext i; fin_cases i <;> simp [setTh, st2, st3, mkState]
      · simp [setTh, st2, mkState]
    exact hret 2 (.addRet true) h1e rfl (by simp [st3, mkState, h3, hi, List.append_assoc])
  let h4 := h3 ++ [Event.inv 1 () (.remove 1), Event.resp 1 () (.removeRet true)]
  let st4 := mkState
    (fun i => if i.val = 0 then some 0 else if i.val = 1 then some 2 else none)
    (fun sh => if sh.val = 0 then 3 else 2) h4
  have hr4 : sys.Reachable st4 := by
    let hi := h3 ++ [Event.inv 1 () (.remove 1)]
    have h0 : sys.Reachable (setTh st3 1 (.removeReadTs 1 0 []) hi) :=
      hr3.step (lbl := .invoke 1) ⟨rfl, Or.inr (Or.inr ⟨1, rfl⟩)⟩
    have h1a : sys.Reachable (setTh st3 1 (.removeLoad 1 0 [(⟨0, by omega⟩, 2)]) hi) :=
      hstep 1 h0 (by simp [setTh]) (by
        rw [robinHoodStep_removeReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def, hash, shard])
    have h1b : sys.Reachable (setTh st3 1 (.removeReadTs 1 1 [(⟨0, by omega⟩, 2)]) hi) :=
      hstep 1 h1a (by simp [setTh]) (by
        rw [robinHoodStep_removeLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def, hash, dfb_eq_sub_val])
    have h1c : sys.Reachable (setTh st3 1
        (.removeLoad 1 1 [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 2)]) hi) :=
      hstep 1 h1b (by simp [setTh]) (by
        rw [robinHoodStep_removeReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def, hash, shard])
    have h1d : sys.Reachable (setTh st3 1
        (.removeShuffleReadTs 1 ⟨1, by omega⟩ 0 1 [(⟨0, by omega⟩, 2)] [⟨0, by omega⟩] []) hi) :=
      hstep 1 h1c (by simp [setTh]) (by
        rw [robinHoodStep_removeLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def, hash, shard])
    have h1e : sys.Reachable (setTh st3 1
        (.removeShuffleLoad 1 ⟨1, by omega⟩ 0 1 [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 1)]
          [⟨0, by omega⟩] []) hi) :=
      hstep 1 h1d (by simp [setTh]) (by
        rw [robinHoodStep_removeShuffleReadTs hash shard (hth_set _ _ _ _)]
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def, shard, recordShardTs_singleton])
    have h1f : sys.Reachable (setTh st3 1
        (.removeShuffleReadTs 1 ⟨1, by omega⟩ 1 2 [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 1)]
          [⟨0, by omega⟩, ⟨1, by omega⟩] [(⟨1, by omega⟩, some 1, some 2)]) hi) :=
      hstep 1 h1e (by simp [setTh]) (by
        rw [robinHoodStep_removeShuffleLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def, hash, shard, dfb_eq_sub_val,
          addModShard_singleton])
    have h1g : sys.Reachable (setTh st3 1
        (.removeShuffleLoad 1 ⟨1, by omega⟩ 1 2 [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 1)]
          [⟨0, by omega⟩, ⟨1, by omega⟩] [(⟨1, by omega⟩, some 1, some 2)]) hi) :=
      hstep 1 h1f (by simp [setTh]) (by
        rw [robinHoodStep_removeShuffleReadTs hash shard (hth_set _ _ _ _)]
        have hmem : ((1 : Fin 2), 1) ∈ [((0 : Fin 2), 2), ((1 : Fin 2), 1)] := by simp
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def, shard, recordShardTs_of_mem hmem])
    have h1h : sys.Reachable (setTh st3 1
        (.removeKCas 1 ⟨[(⟨1, by omega⟩, some 1, some 2), (⟨2, by omega⟩, some 2, none)],
          [(⟨0, by omega⟩, 2, 3), (⟨1, by omega⟩, 1, 2)]⟩) hi) :=
      hstep 1 h1g (by simp [setTh]) (by
        rw [robinHoodStep_removeShuffleLoad hash shard (hth_set _ _ _ _)]
        simp [setTh, st3, mkState, advance_eq_add, Fin.add_def])
    have h1i : sys.Reachable (setTh { st4 with history := hi } 1
        (.returning (.removeRet true)) hi) := by
      refine hstep 1 h1h (by simp [setTh]) ?_
      rw [robinHoodStep_removeKCas hash shard (hth_set _ _ _ _)]
      apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [setTh, st3, st4, mkState]
      · funext i; fin_cases i <;> simp [setTh, st3, st4, mkState]
      · funext i; fin_cases i <;> simp [setTh, st3, st4, mkState]
      · simp [setTh, st3, mkState]
    exact hret 1 (.removeRet true) h1i rfl (by simp [st4, mkState, h4, hi, List.append_assoc])
  have hkeys4 : tableKeys st4.table = {0, 2} := by
    ext k
    rw [mem_tableKeys_iff]
    fin_cases k
    · exact ⟨fun _ => by simp, fun _ => ⟨⟨0, by omega⟩, rfl⟩⟩
    · refine ⟨?_, by simp⟩
      rintro ⟨i, hi⟩
      fin_cases i <;> exact nomatch hi
    · exact ⟨fun _ => by simp, fun _ => ⟨⟨1, by omega⟩, rfl⟩⟩
  exact ⟨st4, hr4, robinHood_rhInv_of_reachable (by omega) hr4,
    robinHood_isLinearizable (by omega) hr4, hkeys4, by decide, rfl⟩

end Papers.arxiv_1809_04339
