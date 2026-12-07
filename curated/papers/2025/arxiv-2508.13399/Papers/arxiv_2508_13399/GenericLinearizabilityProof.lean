module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiota Fatourou, Eric Ruppert, Ioannis
   Xiradakis, "Concurrent Double-Ended Priority Queues", arXiv:2508.13399,
   https://arxiv.org/abs/2508.13399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13399.GenericObservations
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Claims 1–2, Lemma 1 & Theorem 1 for Algorithm 1 (§3.1 of `arXiv:2508.13399`)

This module completes the linearizability proof of Algorithm 1 (`generic-alg`) from
`arXiv:2508.13399` (§3.1, lines 506–603), formalizing Claims 1 and 2, Lemma 1, and Theorem 1 for
both `withDelete = false` (without optional deletions) and `withDelete = true` (with optional lines
`mindel`/`maxdel`) under the dual-consumer precondition (`dualConsumer = true`).

## Main definitions

* `Papers.arxiv_2508_13399.GenericExec.seqItemsOf`: exact finite set of items present in the
  sequential DEPQ after executing a prefix of `exec.linearization`.
* `Papers.arxiv_2508_13399.GenericExec.prefixBefore`: strict prefix `L_e` of `exec.linearization`
  preceding a timestamp `k : ℕ × ℕ`.

## Main results

* `Papers.arxiv_2508_13399.GenericExec.claim_inserted` (**Claim 1**): every
  item inserted into and not yet extracted from the sequential DEPQ during `L_e` was inserted into
  `Q` before step `t_e`.
* `Papers.arxiv_2508_13399.GenericExec.claim_removed` (**Claim 2**): every item removed from `Q`
  strictly before step `t_e` was removed by some `Extract` in `L_e`.
* `GenericExec.lemma_right_responses` (**Lemma 1**): the sequential execution defined by
  `exec.linearization` is legal for
  `depqSeqSpec Key`.
* `Papers.arxiv_2508_13399.genericDEPQ_isLinearizable` (**Theorem 1**): every dual-consumer
  execution of Algorithm 1 is Herlihy–Wing linearizable with respect to `depqSeqSpec Key`.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

namespace GenericExec

variable {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}

/-! ### Sequential Item Set & Prefix Characterization -/

/-- Exact set of items present in the sequential DEPQ after executing a list of linearized entries
`L` (each `Insert` inserts its item; each non-empty `Extract` erases its item). -/
@[expose]
def seqItemsOf (L : List (LinEntry P Key)) : Finset (PQItem Key) :=
  L.foldl (fun S entry =>
    match entry.op, entry.item with
    | .insert _, some it => insert it S
    | .extract _, some it => S.erase it
    | _, _ => S) ∅

/-- Decidable `linKeyLt` predicate for filtering `exec.linearization` into strict prefixes. -/
@[expose]
def linKeyLtBool (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

theorem linKeyLtBool_eq_true (a b : ℕ × ℕ) :
    linKeyLtBool a b = true ↔ linKeyLt a b := by
  simp only [linKeyLtBool, decide_eq_true_eq, linKeyLt_iff]

/-- The strict prefix `L_e` of `exec.linearization` preceding a key `k : ℕ × ℕ`. -/
@[expose]
noncomputable def prefixBefore (exec : GenericExec P Key wd dc) (k : ℕ × ℕ) :
    List (LinEntry P Key) :=
  exec.linearization.filter fun x => linKeyLtBool x.key k

omit [DecidableEq P] in
private theorem seqItemsOf_append (L₁ L₂ : List (LinEntry P Key)) :
    seqItemsOf (L₁ ++ L₂) =
      L₂.foldl (fun S entry =>
        match entry.op, entry.item with
        | .insert _, some it => insert it S
        | .extract _, some it => S.erase it
        | _, _ => S) (seqItemsOf L₁) :=
  List.foldl_append ..

omit [DecidableEq P] in
private theorem mem_seqItemsOf_of_no_dup_extracts {L : List (LinEntry P Key)}
    {it : PQItem Key}
    (hins : ∃ e ∈ L, (∃ k, e.op = .insert k) ∧ e.item = some it)
    (hnoex : ∀ e ∈ L, (∃ d, e.op = .extract d) → e.item ≠ some it) :
    it ∈ seqItemsOf L := by
  have hfold : ∀ (l : List (LinEntry P Key)) (S : Finset (PQItem Key)),
      (it ∈ S ∨ ∃ e ∈ l, (∃ k, e.op = .insert k) ∧ e.item = some it) →
      (∀ e ∈ l, (∃ d, e.op = .extract d) → e.item ≠ some it) →
      it ∈ l.foldl (fun S entry =>
        match entry.op, entry.item with
        | .insert _, some x => insert x S
        | .extract _, some x => S.erase x
        | _, _ => S) S := by
    intro l
    induction l with
    | nil =>
      intro S h _
      rcases h with hS | ⟨_, hm, _⟩
      · exact hS
      · exact absurd hm List.not_mem_nil
    | cons a as ih =>
      intro S h hno
      rw [List.foldl_cons]
      apply ih
      · rcases h with hS | ⟨e, he, hop, hi⟩
        · left
          cases ha_op : a.op with
          | insert k =>
            cases ha_it : a.item with
            | none => exact hS
            | some x => exact Finset.mem_insert_of_mem hS
          | extract d =>
            cases ha_it : a.item with
            | none => exact hS
            | some x =>
              have hne : x ≠ it := fun hxeq =>
                hno a List.mem_cons_self ⟨d, ha_op⟩ (by rw [ha_it, hxeq])
              exact Finset.mem_erase.mpr ⟨hne.symm, hS⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · left
            rcases hop with ⟨k, hk⟩
            rw [hk, hi]
            exact Finset.mem_insert_self _ _
          · exact Or.inr ⟨e, he', hop, hi⟩
      · intro e he
        exact hno e (List.mem_cons_of_mem _ he)
  exact hfold L ∅ (Or.inr hins) hnoex

/-- Every non-empty `Extract` entry in `exec.linearization` on item `it` is strictly preceded by an
`Insert` entry in `exec.linearization` on the same item `it`. -/
theorem exists_insert_before_extract (exec : GenericExec P Key wd dc)
    {e_ex : LinEntry P Key} (hmem : e_ex ∈ exec.linearization)
    {d : End} (hop : e_ex.op = .extract d) {it : PQItem Key} (hit : e_ex.item = some it) :
    ∃ e_ins ∈ exec.linearization,
      e_ins.op = .insert it.key ∧ e_ins.item = some it ∧ linKeyLt e_ins.key e_ex.key := by
  obtain ⟨t_ex, ht_ex⟩ := exec.mem_linearization_iff.mp hmem
  rcases exec.mem_emitAt_iff.mp ht_ex with
    ⟨_, _, _, rfl⟩ | ⟨p, d', x, hwin, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · nomatch hit
  · cases hit; cases hop
    have hmem_pq := (step_exPQSome_spec (hwin.1 ▸ exec.valid t_ex)).2.1
    obtain ⟨t_ins, q, hlt_ins, hins⟩ := exec.exists_insPQ_of_mem_pq hmem_pq
    cases d
    · by_cases hmax : exec.HasInsMaxBefore it t_ex.1
      · obtain ⟨t_max, r, hlt_max, hact_max⟩ := hmax
        have hnowin : ¬ exec.HasWinningMinExtractBefore it t_max.1 := by
          rintro ⟨t_ex', p', hlt', hwin'⟩
          have heq := exec.exPQSome_unique_id hwin'.1 hwin.1 rfl
          subst heq; omega
        refine ⟨⟨exec.stepOp t_max, .insert it.key, .insertAck, t_max.1, 1, some it⟩,
          exec.mem_linearization_iff.mpr ⟨t_max, exec.mem_emitAt_iff.mpr
            (Or.inr (Or.inr (Or.inr ⟨r, it, hact_max, hnowin, rfl⟩)))⟩,
          rfl, rfl, Or.inl hlt_max⟩
      · refine ⟨⟨exec.stepOp t_ins, .insert it.key, .insertAck, t_ex.1, 0, some it⟩,
          exec.mem_linearization_iff.mpr ⟨t_ex, exec.mem_emitAt_iff.mpr
            (Or.inr (Or.inr (Or.inl ⟨p, it, t_ins, q, hwin, hmax, hlt_ins, hins, rfl⟩)))⟩,
          rfl, rfl, Or.inr ⟨rfl, Nat.zero_lt_one⟩⟩
    · have hnowin : ¬ exec.HasWinningMinExtractBefore it t_ins.1 := by
        rintro ⟨t_ex', p', _, _, tt', htt', _⟩
        obtain ⟨tt, htt, _⟩ := hwin.2
        have heq := exec.exTASSucc_unique htt' htt rfl
        subst heq; rw [htt'] at htt; nomatch htt
      refine ⟨⟨exec.stepOp t_ins, .insert it.key, .insertAck, t_ins.1, 1, some it⟩,
        exec.mem_linearization_iff.mpr ⟨t_ins, exec.mem_emitAt_iff.mpr
          (Or.inr (Or.inr (Or.inr ⟨q, it, hins, hnowin, rfl⟩)))⟩,
        rfl, rfl, Or.inl hlt_ins⟩
  · nomatch hop
  · nomatch hop

/-- Exact membership characterization for `seqItemsOf (exec.prefixBefore k)`: an item `it` is in
the sequential DEPQ just before timestamp `k` iff it was inserted strictly before `k` and not yet
extracted strictly before `k`. -/
theorem mem_seqItemsOf_prefixBefore_iff (exec : GenericExec P Key wd dc)
    (k : ℕ × ℕ) (it : PQItem Key) :
    it ∈ seqItemsOf (exec.prefixBefore k) ↔
      (∃ e ∈ exec.prefixBefore k, (∃ key, e.op = .insert key) ∧ e.item = some it) ∧
      (∀ e ∈ exec.prefixBefore k, (∃ d, e.op = .extract d) → e.item ≠ some it) := by
  constructor
  · intro hmem
    have hgen : ∀ (l : List (LinEntry P Key)) (S : Finset (PQItem Key)),
        it ∈ l.foldl (fun S entry =>
          match entry.op, entry.item with
          | .insert _, some x => insert x S
          | .extract _, some x => S.erase x
          | _, _ => S) S →
        (it ∈ S ∧ ∀ e ∈ l, (∃ d, e.op = .extract d) → e.item ≠ some it) ∨
        ∃ i : ℕ, ∃ hi : i < l.length,
          (∃ key, (l[i]'hi).op = .insert key) ∧ (l[i]'hi).item = some it ∧
          ∀ j : ℕ, (hj : j < l.length) → i < j →
            (∃ d, (l[j]'hj).op = .extract d) → (l[j]'hj).item ≠ some it := by
      intro l
      induction l with
      | nil =>
        intro S hm
        exact Or.inl ⟨hm, fun _ h => absurd h List.not_mem_nil⟩
      | cons a as ih =>
        intro S hm
        rw [List.foldl_cons] at hm
        rcases ih _ hm with ⟨hS', hno⟩ | ⟨i, hi, hop, hit, hno⟩
        · cases ha_op : a.op with
          | insert key =>
            cases ha_it : a.item with
            | none =>
              rw [ha_op, ha_it] at hS'
              refine Or.inl ⟨hS', fun e he hd => ?_⟩
              rcases List.mem_cons.mp he with rfl | he'
              · rcases hd with ⟨_, hd⟩; rw [ha_op] at hd; nomatch hd
              · exact hno e he' hd
            | some x =>
              rw [ha_op, ha_it] at hS'
              rcases Finset.mem_insert.mp hS' with rfl | hS
              · refine Or.inr ⟨0, Nat.zero_lt_succ _, ⟨key, ha_op⟩, ha_it, fun j hj hpos hd => ?_⟩
                cases j with
                | zero => omega
                | succ j' => exact hno _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hd
              · refine Or.inl ⟨hS, fun e he hd => ?_⟩
                rcases List.mem_cons.mp he with rfl | he'
                · rcases hd with ⟨_, hd⟩; rw [ha_op] at hd; nomatch hd
                · exact hno e he' hd
          | extract d =>
            cases ha_it : a.item with
            | none =>
              rw [ha_op, ha_it] at hS'
              refine Or.inl ⟨hS', fun e he hd => ?_⟩
              rcases List.mem_cons.mp he with rfl | he'
              · rw [ha_it]; exact nofun
              · exact hno e he' hd
            | some x =>
              rw [ha_op, ha_it] at hS'
              obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hS'
              refine Or.inl ⟨hS, fun e he hd => ?_⟩
              rcases List.mem_cons.mp he with rfl | he'
              · rw [ha_it]; intro heq; exact hne (Option.some.inj heq).symm
              · exact hno e he' hd
        · refine Or.inr ⟨i + 1, Nat.succ_lt_succ hi, hop, hit, fun j hj hlt hd => ?_⟩
          cases j with
          | zero => omega
          | succ j' => exact hno j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hlt) hd
    rcases hgen (exec.prefixBefore k) ∅ hmem with ⟨h0, _⟩ | ⟨i, hi, ⟨key, hop_i⟩, hit_i, hno⟩
    · exact absurd h0 (Finset.notMem_empty _)
    · refine ⟨⟨(exec.prefixBefore k)[i]'hi, List.getElem_mem hi, ⟨key, hop_i⟩, hit_i⟩, ?_⟩
      intro e he ⟨d, hop_e⟩ hit_e
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hpw : (exec.prefixBefore k).Pairwise (fun a b => linKeyLt a.key b.key) :=
        exec.linearization_pairwise_lt.filter _
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hno j hj hlt ⟨d, hop_e⟩ hit_e
      · subst heq; rw [hop_i] at hop_e; nomatch hop_e
      · have hj_lin : ((exec.prefixBefore k)[j]'hj) ∈ exec.linearization :=
          (List.mem_filter.mp (List.getElem_mem hj)).1
        have hi_lin : ((exec.prefixBefore k)[i]'hi) ∈ exec.linearization :=
          (List.mem_filter.mp (List.getElem_mem hi)).1
        obtain ⟨e_ins, hins_lin, hins_op, hins_it, hins_lt⟩ :=
          exec.exists_insert_before_extract hj_lin hop_e hit_e
        have heq_ins : e_ins = (exec.prefixBefore k)[i]'hi :=
          exec.insert_entry_unique_item hins_lin hi_lin hins_op hop_i hins_it hit_i rfl
        have hji_lt := (List.pairwise_iff_getElem.mp hpw) j i hj hi hgt
        rw [heq_ins] at hins_lt
        exact linKeyLt_asymm hins_lt hji_lt
  · rintro ⟨hins, hnoex⟩
    exact mem_seqItemsOf_of_no_dup_extracts hins hnoex

/-! ### Claims 1 & 2 (`\label{inserted}`, `main.tex:537–590`) -/

/-- **Claim 1 (`\label{inserted}`, `main.tex:537`)**: for any linearized `Extract(end_e)` step
`t_e`, every item `x` present in the sequential DEPQ immediately before `(t_e, 1)` was inserted into
`pq end_e` at some step strictly before `t_e`. -/
theorem claim_inserted (exec : GenericExec P Key wd dc)
    {t_e : Fin exec.len} {p_e : P} {end_e : End}
    (he_act : exec.actions t_e = .exPQEmpty p_e end_e ∨
      ∃ it_e, exec.IsWinningExtract t_e p_e end_e it_e)
    {x : PQItem Key} (hx : x ∈ seqItemsOf (exec.prefixBefore (t_e.1, 1))) :
    ∃ (t_ins : Fin exec.len) (q : P), t_ins.1 < t_e.1 ∧ exec.actions t_ins = .insPQ q end_e x := by
  obtain ⟨⟨e_ins, hins_pref, ⟨k, hop_ins⟩, hit_ins⟩, hnoex⟩ :=
    (exec.mem_seqItemsOf_prefixBefore_iff (t_e.1, 1) x).mp hx
  obtain ⟨hins_lin, hins_lt_b⟩ := List.mem_filter.mp hins_pref
  have hins_lt : linKeyLt e_ins.key (t_e.1, 1) := (linKeyLtBool_eq_true _ _).mp hins_lt_b
  obtain ⟨t, ht⟩ := exec.mem_linearization_iff.mp hins_lin
  rcases exec.mem_emitAt_iff.mp ht with
    ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨p, x', t_min, q, hwin, _, hlt_min, hmin, rfl⟩ | ⟨p, x', hmax, _, rfl⟩
  · nomatch hop_ins
  · nomatch hop_ins
  · cases hit_ins
    have ht_le : t.1 ≤ t_e.1 := by
      rcases hins_lt with h1 | ⟨h1, _⟩
      · exact Nat.le_of_lt h1
      · exact Nat.le_of_eq h1
    rcases Nat.lt_or_eq_of_le ht_le with hlt | heq
    · exfalso
      let e_ex : LinEntry P Key :=
        ⟨exec.stepOp t, .extract .min, .extractRet (some x.key), t.1, 1, some x⟩
      have hex_lin : e_ex ∈ exec.linearization :=
        exec.mem_linearization_iff.mpr ⟨t, exec.mem_emitAt_iff.mpr
          (Or.inr (Or.inl ⟨p, .min, x, hwin, rfl⟩))⟩
      have hex_pref : e_ex ∈ exec.prefixBefore (t_e.1, 1) :=
        List.mem_filter.mpr ⟨hex_lin, (linKeyLtBool_eq_true _ _).mpr (Or.inl hlt)⟩
      exact hnoex e_ex hex_pref ⟨.min, rfl⟩ rfl
    · have ht_eq : t = t_e := Fin.ext heq
      subst ht_eq
      rcases he_act with hemp | ⟨it_e, hwin_e⟩
      · have h1 := hwin.1; rw [hemp] at h1; nomatch h1
      · have h1 := hwin_e.1.symm.trans hwin.1
        injection h1 with _ hend _
        subst hend
        exact ⟨t_min, q, hlt_min, hmin⟩
  · cases hit_ins
    have hlt : t.1 < t_e.1 := by
      rcases hins_lt with h1 | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (Nat.lt_irrefl 1)
    cases end_e
    · obtain ⟨t_min, hlt_min, hmin, _⟩ := exec.exists_insMin_before_insMax hmax
      exact ⟨t_min, p, lt_trans hlt_min hlt, hmin⟩
    · exact ⟨t, p, hlt, hmax⟩

/-- **Claim 2 (`main.tex:547`)**: under `dualConsumer = true`, for any linearized `Extract(end_e)`
step `t_e`, any item `x` removed from `pq end_e` strictly before `t_e` (either by `exPQSome _ end_e`
or by `exDelete _ end_e.other`) was already extracted by some `Extract` entry in
`exec.prefixBefore (t_e.1, 1)`. -/
theorem claim_removed (exec : GenericExec P Key wd true)
    {t_e : Fin exec.len} {p_e : P} {end_e : End}
    (he_act : exec.actions t_e = .exPQEmpty p_e end_e ∨
      ∃ it_e, exec.IsWinningExtract t_e p_e end_e it_e)
    {s : Fin exec.len} (hs_lt : s.1 < t_e.1) {x : PQItem Key}
    (hx_alloc : ∃ (ta : Fin exec.len) (qa : P), exec.actions ta = .insAlloc qa x.key x.id)
    (hrem : (∃ q, exec.actions s = .exPQSome q end_e x) ∨
      (∃ q x', x'.id = x.id ∧ exec.actions s = .exDelete q end_e.other x')) :
    ∃ e_ex ∈ exec.prefixBefore (t_e.1, 1),
      (∃ d, e_ex.op = .extract d) ∧ e_ex.item = some x := by
  have hres_at_te : (exec.states ⟨t_e.1, Nat.lt_succ_of_lt t_e.2⟩).reserved x.id = true := by
    rcases hrem with ⟨q, hs_ex⟩ | ⟨q, x', hid', hs_del⟩
    · have hph_te : (exec.states ⟨t_e.1, Nat.lt_succ_of_lt t_e.2⟩).threads p_e = .exLoop end_e := by
        rcases he_act with hemp | ⟨_, hwin⟩
        · exact (step_exPQEmpty_spec (hemp ▸ exec.valid t_e)).1
        · exact (step_exPQSome_spec (hwin.1 ▸ exec.valid t_e)).1
      by_cases hsame : exec.stepOp s = exec.stepOp t_e
      · have hqp : q = p_e := by
          have := congrArg OpId.proc hsame
          rcases he_act with hemp | ⟨_, hwin⟩
          · simpa [hs_ex, hemp] using this
          · simpa [hs_ex, hwin.1] using this
        subst hqp
        exact exec.reserved_before_next_extract_or_ret hs_ex hs_lt (by rw [hph_te]; exact nofun)
      · have hact_s : ((exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).threads
            (exec.actions s).proc).isActiveExtract end_e := by
          simp [hs_ex, (step_exPQSome_spec (hs_ex ▸ exec.valid s)).1]
        have hact_te : ((exec.states ⟨t_e.1, Nat.lt_succ_of_lt t_e.2⟩).threads
            (exec.actions t_e).proc).isActiveExtract end_e := by
          rcases he_act with hemp | ⟨_, hwin⟩
          · simp [hemp, hph_te]
          · simp [hwin.1, hph_te]
        obtain ⟨t_ret, resp, hs_le, hret_lt, hret, _⟩ :=
          exec.dualConsumer_prev_ret_before hact_s hact_te hs_lt hsame
        simp only [hs_ex, GenericAction.proc_exPQSome] at hret
        have hs_lt_ret : s.1 < t_ret.1 := Nat.lt_of_le_of_ne hs_le fun heq => by
          have : s = t_ret := Fin.ext heq; subst this; rw [hs_ex] at hret; nomatch hret
        obtain ⟨_, hph_ret, _, _, _⟩ := step_ret_spec (hret ▸ exec.valid t_ret)
        have hres_ret := exec.reserved_before_next_extract_or_ret hs_ex hs_lt_ret
          (by rw [hph_ret]; exact nofun)
        exact exec.reserved_mono (Nat.le_of_lt hret_lt) hres_ret
    · obtain ⟨t_tas, hlt_tas, htas, _⟩ := exec.exists_exTASSucc_before_exDelete hs_del
      have hres_tas := (step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.2.1
      rw [hid'] at hres_tas
      exact exec.reserved_mono (Nat.succ_le_of_lt (lt_trans hlt_tas hs_lt)) hres_tas
  obtain ⟨t_tas, r, d, x', hlt_tas, hid', htas⟩ := exec.exists_exTASSucc_of_reserved hres_at_te
  obtain ⟨ta₁, qa₁, ha₁⟩ := hx_alloc
  obtain ⟨ta₂, qa₂, _, ha₂⟩ := exec.exists_insAlloc_of_exTASSucc htas
  have hx_eq : x' = x := exec.item_eq_of_insAlloc ha₂ ha₁ hid'
  subst x'
  obtain ⟨t_ex, hlt_ex, hex, hso_ex⟩ := exec.exists_exPQSome_before_exTASSucc htas
  have hwin : exec.IsWinningExtract t_ex r d x := ⟨hex, t_tas, htas, hso_ex.symm⟩
  let e_ex : LinEntry P Key :=
    ⟨exec.stepOp t_ex, .extract d, .extractRet (some x.key), t_ex.1, 1, some x⟩
  have hex_lin : e_ex ∈ exec.linearization :=
    exec.mem_linearization_iff.mpr ⟨t_ex, exec.mem_emitAt_iff.mpr
      (Or.inr (Or.inl ⟨r, d, x, hwin, rfl⟩))⟩
  have hex_pref : e_ex ∈ exec.prefixBefore (t_e.1, 1) :=
    List.mem_filter.mpr ⟨hex_lin, (linKeyLtBool_eq_true _ _).mpr (Or.inl (lt_trans hlt_ex hlt_tas))⟩
  exact ⟨e_ex, hex_pref, ⟨d, rfl⟩, rfl⟩

/-- Immediate consequence of Claims 1 and 2: at the linearization point `t_e` of `Extract(end_e)`,
every item present in the sequential DEPQ `seqItemsOf (prefixBefore (t_e, 1))` is currently in the
underlying priority queue `(exec.states t_e).pq end_e`. -/
theorem seqItemsOf_subset_pq (exec : GenericExec P Key wd true)
    {t_e : Fin exec.len} {p_e : P} {end_e : End}
    (he_act : exec.actions t_e = .exPQEmpty p_e end_e ∨
      ∃ it_e, exec.IsWinningExtract t_e p_e end_e it_e) :
    seqItemsOf (exec.prefixBefore (t_e.1, 1)) ⊆
      (exec.states ⟨t_e.1, Nat.lt_succ_of_lt t_e.2⟩).pq end_e := by
  intro x hx
  obtain ⟨t_ins, q, hlt_ins, hins⟩ := exec.claim_inserted he_act hx
  have hmem_after : x ∈ (exec.states ⟨t_ins.1 + 1, Nat.succ_lt_succ t_ins.2⟩).pq end_e := by
    cases end_e
    · rw [(step_insMin_spec (hins ▸ exec.valid t_ins)).2.2.1]; exact Finset.mem_insert_self _ _
    · rw [(step_insMax_spec (hins ▸ exec.valid t_ins)).2.2.1]; exact Finset.mem_insert_self _ _
  by_contra hnot
  obtain ⟨s, _, hs_lt, hrem⟩ :=
    exec.exists_remove_pq (t₁ := ⟨t_ins.1 + 1, Nat.succ_lt_succ t_ins.2⟩)
      (t₂ := ⟨t_e.1, Nat.lt_succ_of_lt t_e.2⟩) (Nat.succ_le_of_lt hlt_ins) hmem_after hnot
  obtain ⟨ta, qa, _, ha, _⟩ := exec.exists_insAlloc_of_insPQ hins
  obtain ⟨e_ex, hex_pref, hd, hit⟩ := exec.claim_removed he_act hs_lt ⟨ta, qa, ha⟩ hrem
  exact ((exec.mem_seqItemsOf_prefixBefore_iff (t_e.1, 1) x).mp hx).2 e_ex hex_pref hd hit

private theorem take_eq_prefixBefore (exec : GenericExec P Key wd dc)
    (i : ℕ) (hi : i < exec.linearization.length) :
    exec.linearization.take i = exec.prefixBefore (exec.linearization[i]'hi).key := by
  have haux : ∀ (n : ℕ) (l : List (LinEntry P Key)) (hn : n < l.length),
      l.Pairwise (fun a b => linKeyLt a.key b.key) →
      l.take n = l.filter (fun x => linKeyLtBool x.key (l[n]'hn).key) := by
    intro n
    induction n with
    | zero =>
      intro l hn hpl
      cases l with
      | nil => nomatch hn
      | cons a as =>
        rw [List.take_zero, List.filter_cons]
        have hirr : linKeyLtBool a.key a.key = false :=
          Bool.eq_false_iff.mpr fun h => linKeyLt_irrefl a.key ((linKeyLtBool_eq_true _ _).mp h)
        simp only [List.getElem_cons_zero, hirr, Bool.false_eq_true, ↓reduceIte]
        symm
        rw [List.filter_eq_nil_iff]
        intro x hx hlt
        rw [List.pairwise_cons] at hpl
        exact linKeyLt_asymm (hpl.1 x hx) ((linKeyLtBool_eq_true _ _).mp hlt)
    | succ m ih =>
      intro l hn hpl
      cases l with
      | nil => nomatch hn
      | cons a as =>
        rw [List.pairwise_cons] at hpl
        have hlt_a : linKeyLtBool a.key (as[m]'(Nat.lt_of_succ_lt_succ hn)).key = true :=
          (linKeyLtBool_eq_true _ _).mpr (hpl.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hn)))
        rw [List.take_succ_cons, List.filter_cons]
        simp only [List.getElem_cons_succ, hlt_a]
        congr 1
        exact ih as (Nat.lt_of_succ_lt_succ hn) hpl.2
  exact haux i exec.linearization hi exec.linearization_pairwise_lt

/-! ### Lemma 1 (`\label{right-responses}`, `main.tex:506`) -/

/-- **Lemma 1 (`\label{right-responses}`, `main.tex:506`)**: under `dualConsumer = true`, the
sequential execution defined by `exec.linearization` is legal for `depqSeqSpec Key`. -/
theorem lemma_right_responses (exec : GenericExec P Key wd true) :
    ((exec.linearization.map LinEntry.toOpCall).flatMap OpCall.toEvents) ∈
      (depqSeqSpec Key (P := P)).allowed := by
  suffices h : ∀ n (hn : n ≤ exec.linearization.length),
      EvalCalls (depqStep (Key := Key)) (0 : Multiset Key)
        ((exec.linearization.take n).map LinEntry.toOpCall)
        ((seqItemsOf (exec.linearization.take n)).val.map PQItem.key) by
    have hfull := h exec.linearization.length (le_refl _)
    rw [List.take_length] at hfull
    exact hfull.mem_ofMachine_allowed
  intro n
  induction n with
  | zero =>
    intro _
    simp [seqItemsOf, EvalCalls.nil]
  | succ m ih =>
    intro hm
    have hm_lt : m < exec.linearization.length := Nat.lt_of_succ_le hm
    set e := exec.linearization[m]'hm_lt
    set pref := exec.linearization.take m
    have htake : exec.linearization.take (m + 1) = pref ++ [e] :=
      List.take_succ_eq_append_getElem hm_lt
    have hpref_eq : pref = exec.prefixBefore e.key := exec.take_eq_prefixBefore m hm_lt
    have hih := ih (Nat.le_of_lt hm_lt)
    rw [htake, List.map_append, List.map_singleton]
    refine EvalCalls.append hih (EvalCalls.cons ?_ (EvalCalls.nil _))
    have hmem_e : e ∈ exec.linearization := List.getElem_mem hm_lt
    obtain ⟨t_e, ht_e⟩ := exec.mem_linearization_iff.mp hmem_e
    rcases exec.mem_emitAt_iff.mp ht_e with
      ⟨p, d, hact, he⟩ | ⟨p, d, it, hwin, he⟩ |
      ⟨p, it, t_min, q, hwin, hnomax, hlt_min, hmin, he⟩ | ⟨p, it, hmax, hnowin, he⟩
    · -- L1 empty extract
      have hsub := exec.seqItemsOf_subset_pq (t_e := t_e) (p_e := p) (end_e := d) (Or.inl hact)
      have hemp : (exec.states ⟨t_e.1, Nat.lt_succ_of_lt t_e.2⟩).pq d = ∅ :=
        (step_exPQEmpty_spec (hact ▸ exec.valid t_e)).2.1
      have hS_empty : seqItemsOf pref = ∅ := by
        rw [hpref_eq, he]
        exact Finset.subset_empty.mp (hemp ▸ hsub)
      have hnext_eq : seqItemsOf (pref ++ [e]) = seqItemsOf pref := by
        rw [seqItemsOf_append, List.foldl_cons, List.foldl_nil, he]
      rw [hnext_eq, hS_empty, he]
      simp only [LinEntry.toOpCall_op, LinEntry.toOpCall_res,
        Finset.empty_val, Multiset.map_zero, depqStep_extract_zero]
    · -- L1 non-empty extract
      have hsub := exec.seqItemsOf_subset_pq (t_e := t_e) (p_e := p) (end_e := d)
        (Or.inr ⟨it, hwin⟩)
      have hkey_eq : e.key = (t_e.1, 1) := by rw [he]; rfl
      have hit_mem : it ∈ seqItemsOf pref := by
        rw [hpref_eq, exec.mem_seqItemsOf_prefixBefore_iff]
        constructor
        · obtain ⟨e_ins, hins_lin, hins_op, hins_it, hins_lt⟩ :=
            exec.exists_insert_before_extract hmem_e (by rw [he]) (by rw [he])
          exact ⟨e_ins, List.mem_filter.mpr ⟨hins_lin, (linKeyLtBool_eq_true _ _).mpr hins_lt⟩,
            ⟨it.key, hins_op⟩, hins_it⟩
        · intro e' he' ⟨d', hop'⟩ hit'
          obtain ⟨he'_lin, he'_lt_b⟩ := List.mem_filter.mp he'
          have he'_lt : linKeyLt e'.key e.key := (linKeyLtBool_eq_true _ _).mp he'_lt_b
          have heq' := exec.extract_entry_unique_item he'_lin hmem_e hop' (by rw [he]) hit'
            (by rw [he]) rfl
          exact linKeyLt_irrefl _ (heq' ▸ he'_lt)
      have hext : ∀ k ∈ (seqItemsOf pref).val.map PQItem.key, beforeLe it.key k d := by
        intro k hk
        obtain ⟨y, hy_val, rfl⟩ := Multiset.mem_map.mp hk
        have hy_pq : y ∈ (exec.states ⟨t_e.1, Nat.lt_succ_of_lt t_e.2⟩).pq d := by
          apply hsub
          rwa [← hkey_eq, ← hpref_eq]
        exact (step_exPQSome_spec (hwin.1 ▸ exec.valid t_e)).2.2.1 y hy_pq
      have hnext_eq : seqItemsOf (pref ++ [e]) = (seqItemsOf pref).erase it := by
        rw [seqItemsOf_append, List.foldl_cons, List.foldl_nil, he]
      have hmap_erase : ((seqItemsOf pref).erase it).val.map PQItem.key =
          ((seqItemsOf pref).val.map PQItem.key).erase it.key := by
        have h1 : (seqItemsOf pref).val = it ::ₘ ((seqItemsOf pref).erase it).val := by
          rw [Finset.erase_val]
          exact (Multiset.cons_erase hit_mem).symm
        have h2 := congrArg (Multiset.map PQItem.key) h1
        rw [Multiset.map_cons] at h2
        rw [h2, Multiset.erase_cons_head]
      rw [hnext_eq, hmap_erase, he]
      simp only [LinEntry.toOpCall_op, LinEntry.toOpCall_res]
      exact depqStep_extract_of_extremal (Multiset.mem_map.mpr ⟨it, hit_mem, rfl⟩) hext
    · -- L2b insert
      have hnot_mem : it ∉ seqItemsOf pref := by
        intro hm
        rw [hpref_eq, exec.mem_seqItemsOf_prefixBefore_iff] at hm
        obtain ⟨⟨e_ins, hins_pref, ⟨k', hop'⟩, hit'⟩, _⟩ := hm
        obtain ⟨hins_lin, hins_lt_b⟩ := List.mem_filter.mp hins_pref
        have heq' := exec.insert_entry_unique_item hins_lin hmem_e hop' (by rw [he]) hit'
          (by rw [he]) rfl
        exact linKeyLt_irrefl _ (heq' ▸ (linKeyLtBool_eq_true _ _).mp hins_lt_b)
      have hnext_eq : seqItemsOf (pref ++ [e]) = insert it (seqItemsOf pref) := by
        rw [seqItemsOf_append, List.foldl_cons, List.foldl_nil, he]
      have hmap_ins : (insert it (seqItemsOf pref)).val.map PQItem.key =
          it.key ::ₘ (seqItemsOf pref).val.map PQItem.key := by
        rw [Finset.insert_val_of_notMem hnot_mem, Multiset.map_cons]
      rw [hnext_eq, hmap_ins, he]
      simp only [LinEntry.toOpCall_op, LinEntry.toOpCall_res]
      exact depqStep_insert _ _
    · -- L2a insert
      have hnot_mem : it ∉ seqItemsOf pref := by
        intro hm
        rw [hpref_eq, exec.mem_seqItemsOf_prefixBefore_iff] at hm
        obtain ⟨⟨e_ins, hins_pref, ⟨k', hop'⟩, hit'⟩, _⟩ := hm
        obtain ⟨hins_lin, hins_lt_b⟩ := List.mem_filter.mp hins_pref
        have heq' := exec.insert_entry_unique_item hins_lin hmem_e hop' (by rw [he]) hit'
          (by rw [he]) rfl
        exact linKeyLt_irrefl _ (heq' ▸ (linKeyLtBool_eq_true _ _).mp hins_lt_b)
      have hnext_eq : seqItemsOf (pref ++ [e]) = insert it (seqItemsOf pref) := by
        rw [seqItemsOf_append, List.foldl_cons, List.foldl_nil, he]
      have hmap_ins : (insert it (seqItemsOf pref)).val.map PQItem.key =
          it.key ::ₘ (seqItemsOf pref).val.map PQItem.key := by
        rw [Finset.insert_val_of_notMem hnot_mem, Multiset.map_cons]
      rw [hnext_eq, hmap_ins, he]
      simp only [LinEntry.toOpCall_op, LinEntry.toOpCall_res]
      exact depqStep_insert _ _

/-! ### Connecting Process Subhistories to `exec.linearization` -/

private theorem step_history_prefix {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') : ∃ suf, s'.history = s.history ++ suf := by
  cases h <;> first | exact ⟨_, rfl⟩ | exact ⟨[], (List.append_nil _).symm⟩

private theorem history_prefix_of_le (exec : GenericExec P Key wd dc)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ exec.len) :
    ∃ suf, (exec.states ⟨j, Nat.lt_succ_of_le hj⟩).history =
      (exec.states ⟨i, Nat.lt_succ_of_le (le_trans hi hj)⟩).history ++ suf := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨[], (List.append_nil _).symm⟩
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨[], (List.append_nil _).symm⟩
    · have hm : m < exec.len := Nat.lt_of_succ_le hj
      obtain ⟨s1, hs1⟩ := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hm)
      obtain ⟨s2, hs2⟩ := step_history_prefix (exec.valid ⟨m, hm⟩)
      exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

private theorem completed_call_in_linearization (exec : GenericExec P Key wd dc)
    (p : P) (cs : List (OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)))
    (hlen : cs.length = (exec.finalState).completed p)
    (hpref : ∀ k (hk : k < cs.length),
      (History.procSubhistory exec.history p)[2 * k]? = some (.inv p () cs[k].op) ∧
      (History.procSubhistory exec.history p)[2 * k + 1]? = some (.resp p () cs[k].res) ∧
      cs[k].proc = p)
    (k : ℕ) (hk : k < cs.length) :
    ∃ entry ∈ exec.linearization, entry.opId = ⟨p, k⟩ ∧ entry.toOpCall = cs[k] := by
  have hk_lt : k < (exec.finalState).completed p := hlen ▸ hk
  have h0 : ¬ k < (exec.states ⟨0, Nat.zero_lt_succ _⟩).completed p := by
    rw [exec.init_eq]; simp
  obtain ⟨t_ret, _, _, hns, hss, _⟩ :=
    exists_first_true (fun u => k < (exec.states u).completed p)
      (Nat.zero_le exec.len) (le_refl exec.len) h0 hk_lt
  have hchg : (exec.states ⟨t_ret.1 + 1, Nat.succ_lt_succ t_ret.2⟩).completed p ≠
      (exec.states ⟨t_ret.1, Nat.lt_succ_of_lt t_ret.2⟩).completed p := by omega
  obtain ⟨resp, hret, _⟩ := step_completed_eq_of_ne_ret (exec.valid t_ret) hchg
  have hck : (exec.states ⟨t_ret.1, Nat.lt_succ_of_lt t_ret.2⟩).completed p = k := by omega
  have hso_ret : exec.stepOp t_ret = ⟨p, k⟩ := by
    rw [stepOp_eq_mk]; simp [hret, hck]
  obtain ⟨entry, hmem, hid, hres, _⟩ := exec.observation_assigned hret
  rw [hso_ret] at hid
  obtain ⟨t_inv, _, hso_inv, hact_inv⟩ := exec.exists_invoke_lt_entry hmem
  rw [hid] at hso_inv
  have hact_inv' : exec.actions t_inv = .invoke p entry.op := by simpa [hid] using hact_inv
  have hpos_inv := (exec.step_event_pos t_inv).1 p entry.op hact_inv'
  rw [hso_inv] at hpos_inv
  have hpos_ret := (exec.step_event_pos t_ret).2 p resp hret
  rw [hso_ret] at hpos_ret
  have hinv_ev : (History.procSubhistory exec.history p)[2 * k]? = some (.inv p () entry.op) := by
    have hget := History.nthProcPos_getElem? hpos_inv
    obtain ⟨suf, hsuf⟩ := exec.history_prefix_of_le t_inv.2 (le_refl exec.len)
    have hstep_h := (step_invoke_spec (hact_inv' ▸ exec.valid t_inv)).2.1
    have hpref_ev :
        exec.history[(exec.states ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩).history.length]? =
        some (.inv p () entry.op) := by
      rw [history_eq_states_last, hsuf, hstep_h, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    exact hget.symm.trans hpref_ev
  have hret_ev : (History.procSubhistory exec.history p)[2 * k + 1]? = some (.resp p () resp) := by
    have hget := History.nthProcPos_getElem? hpos_ret
    obtain ⟨suf, hsuf⟩ := exec.history_prefix_of_le t_ret.2 (le_refl exec.len)
    obtain ⟨_, _, hstep_h, _, _⟩ := step_ret_spec (hret ▸ exec.valid t_ret)
    have hpref_ev :
        exec.history[(exec.states ⟨t_ret.1, Nat.lt_succ_of_lt t_ret.2⟩).history.length]? =
        some (.resp p () resp) := by
      rw [history_eq_states_last, hsuf, hstep_h, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    exact hget.symm.trans hpref_ev
  obtain ⟨hcs_inv, hcs_ret, hcs_proc⟩ := hpref k hk
  have hop_cs : entry.op = cs[k].op := by
    have := Option.some.inj (hinv_ev.symm.trans hcs_inv)
    injection this
  have hres_cs : entry.res = cs[k].res := by
    have := Option.some.inj (hret_ev.symm.trans hcs_ret)
    injection this with _ _ hreq
    exact hres.trans hreq
  refine ⟨entry, hmem, hid,
    LinEntry.toOpCall_eq_of_fields (by rw [hid]; exact hcs_proc.symm) hop_cs hres_cs⟩

omit [LinearOrder Key] in
private theorem flatMap_toEvents_getElem? {P : Type u}
    (p : P) (cs : List (OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)))
    (hproc : ∀ c ∈ cs, c.proc = p) :
    ∀ k (hk : k < cs.length),
      (cs.flatMap OpCall.toEvents)[2 * k]? = some (.inv p () cs[k].op) ∧
      (cs.flatMap OpCall.toEvents)[2 * k + 1]? = some (.resp p () cs[k].res) ∧
      cs[k].proc = p := by
  induction cs with
  | nil => intro k hk; nomatch hk
  | cons c rest ih =>
    intro k hk
    have hc_proc : c.proc = p := hproc c List.mem_cons_self
    cases k with
    | zero =>
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
        Nat.mul_zero, List.getElem?_cons_zero, Nat.zero_add, List.getElem?_cons_succ,
        List.getElem_cons_zero, hc_proc, and_self]
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have hrest := ih (fun x hx => hproc x (List.mem_cons_of_mem _ hx)) k' hk'
      have h2k : 2 * (k' + 1) = (2 * k') + 1 + 1 := by omega
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
        h2k, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact hrest

end GenericExec

/-! ### Theorem 1: Linearizability of Algorithm 1 -/

/-- **Theorem 1 (`main.tex:440–603`)**: Algorithm 1 (`generic-alg`) is a linearizable dual-consumer
double-ended priority queue (for both `withDelete = false` without optional deletions and
`withDelete = true` with optional lines `mindel`/`maxdel`). -/
theorem genericDEPQ_isLinearizable {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd : Bool} (exec : GenericExec P Key wd true) :
    IsLinearizable (fun _ : Unit => depqSeqSpec Key (P := P)) exec.history := by
  classical
  let linOps := exec.linearization.map fun e => (e.opId, e.toOpCall)
  let linKey : OpId P → ℕ × ℕ := fun id =>
    if h : ∃ e ∈ exec.linearization, e.opId = id then h.choose.key else (0, 0)
  have hlinKey_eq : ∀ e ∈ exec.linearization, linKey e.opId = e.key := by
    intro e he
    have hex : ∃ e' ∈ exec.linearization, e'.opId = e.opId := ⟨e, he, rfl⟩
    simp only [linKey, hex, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h1
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he
    have hinj := List.nodup_iff_injective_getElem.mp exec.linearization_nodup_opId
    have hij_fin : (⟨i, by simpa using hi⟩ : Fin (exec.linearization.map _).length) =
        ⟨j, by simpa using hj⟩ := hinj (by
      simp only [List.getElem_map, hi_eq, hj_eq]; exact h2)
    have hij : i = j := congrArg Fin.val hij_fin
    subst hij
    rw [← hi_eq, hj_eq]
  have hproc : ∀ x ∈ linOps, x.2.proc = x.1.proc := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have hnodup : (linOps.map Prod.fst).Nodup := by
    have : linOps.map Prod.fst = exec.linearization.map GenericExec.LinEntry.opId := by
      simp [linOps, List.map_map, Function.comp_def]
    rw [this]
    exact exec.linearization_nodup_opId
  have hsort : linOps.Pairwise (fun a b => linKeyLt (linKey a.1) (linKey b.1)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [linOps, List.length_map] at hi hj
    simp only [linOps, List.getElem_map]
    rw [hlinKey_eq _ (List.getElem_mem hi), hlinKey_eq _ (List.getElem_mem hj)]
    exact (List.pairwise_iff_getElem.mp exec.linearization_pairwise_lt) i j hi hj hij
  have hmatch : ∀ p : P,
      (∀ (cs : List (OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key))),
        History.procSubhistory exec.history p = cs.flatMap OpCall.toEvents →
        (∀ k (hk : k < cs.length), (⟨p, k⟩, cs[k]) ∈ linOps) ∧
        (∀ x ∈ linOps, x.1.proc = p → x.1.idx < cs.length)) ∧
      (∀ (cs : List (OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)))
          (op : DEPQOp Key),
        History.procSubhistory exec.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op] →
        (∀ k (hk : k < cs.length), (⟨p, k⟩, cs[k]) ∈ linOps) ∧
        (∀ x ∈ linOps, x.1.proc = p →
          x.1.idx < cs.length ∨ (x.1.idx = cs.length ∧ x.2.op = op))) := by
    intro p
    obtain ⟨cs0, hlen0, hmatch0⟩ :=
      (exec.procHistInv ⟨exec.len, Nat.lt_succ_self _⟩).of_proc p
    have hcs_proc : ∀ cs' : List (OpCall P (fun _ : Unit => DEPQOp Key)
        (fun _ : Unit => DEPQResp Key)),
        (History.procSubhistory exec.history p = cs'.flatMap OpCall.toEvents ∨
         ∃ op', History.procSubhistory exec.history p =
           cs'.flatMap OpCall.toEvents ++ [.inv p () op']) →
        ∀ c ∈ cs', c.proc = p := by
      intro cs' hEq c hc
      have hmem : Event.inv c.proc () c.op ∈ History.procSubhistory exec.history p := by
        rcases hEq with h1 | ⟨_, h2⟩
        · rw [h1]; exact List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩
        · rw [h2]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩)
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    constructor
    · intro cs hHp
      have hlen_eq : cs.length = (exec.states ⟨exec.len, Nat.lt_succ_self _⟩).completed p ∧
          ((exec.states ⟨exec.len, Nat.lt_succ_self _⟩).threads p).currentOp = none := by
        have hL := congrArg List.length hHp
        rw [History.length_flatMap_toEvents, GenericExec.history_eq_states_last] at hL
        cases hcur : ((exec.states ⟨exec.len, Nat.lt_succ_self _⟩).threads p).currentOp with
        | none =>
          rw [hcur] at hmatch0
          dsimp only at hmatch0
          rw [hmatch0, History.length_flatMap_toEvents, hlen0] at hL
          exact ⟨by omega, rfl⟩
        | some op =>
          rw [hcur] at hmatch0
          dsimp only at hmatch0
          rw [hmatch0, List.length_append, History.length_flatMap_toEvents, List.length_singleton,
            hlen0] at hL
          omega
      have hpref := GenericExec.flatMap_toEvents_getElem? p cs (hcs_proc cs (Or.inl hHp))
      refine ⟨fun k hk => ?_, fun x hx hxp => ?_⟩
      · obtain ⟨entry, hmem, hid, hcall⟩ := exec.completed_call_in_linearization p cs hlen_eq.1
          (fun j hj => by rw [hHp]; exact hpref j hj) k hk
        exact List.mem_map.mpr ⟨entry, hmem, Prod.ext hid hcall⟩
      · obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp hx
        dsimp only at hxp ⊢
        obtain ⟨t_inv, _, hso_inv, hact_inv⟩ := exec.exists_invoke_lt_entry hmem
        have hcomp_le := exec.completed_mono p
          (t₁ := ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩)
          (t₂ := ⟨exec.len, Nat.lt_succ_self _⟩) (Nat.le_of_lt t_inv.2)
        have hidx_eq : (exec.states ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩).completed p =
            entry.opId.idx := by
          have := congrArg OpId.idx hso_inv
          simpa [hact_inv, hxp] using this
        rw [hidx_eq] at hcomp_le
        rcases Nat.lt_or_eq_of_le hcomp_le with hlt | heq
        · omega
        · exfalso
          have hact_inv' : exec.actions t_inv = .invoke p entry.op := by
            simpa [hxp] using hact_inv
          have hcur_inv := GenericExec.step_invoke_currentOp (hact_inv' ▸ exec.valid t_inv)
          have hcomp_inv : (exec.states ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩).completed p =
              entry.opId.idx :=
            ((GenericExec.step_invoke_spec (hact_inv' ▸ exec.valid t_inv)).2.2).trans hidx_eq
          have hcur_end := exec.currentOp_persists
            (t₁ := ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩)
            (t₂ := ⟨exec.len, Nat.lt_succ_self _⟩) t_inv.2 hcur_inv (heq.symm.trans hcomp_inv.symm)
          rw [hlen_eq.2] at hcur_end
          nomatch hcur_end
    · intro cs op hHp
      have hlen_eq : cs.length = (exec.states ⟨exec.len, Nat.lt_succ_self _⟩).completed p ∧
          ((exec.states ⟨exec.len, Nat.lt_succ_self _⟩).threads p).currentOp = some op := by
        have hL := congrArg List.length hHp
        rw [List.length_append, History.length_flatMap_toEvents, List.length_singleton,
          GenericExec.history_eq_states_last] at hL
        cases hcur : ((exec.states ⟨exec.len, Nat.lt_succ_self _⟩).threads p).currentOp with
        | none =>
          rw [hcur] at hmatch0
          dsimp only at hmatch0
          rw [hmatch0, History.length_flatMap_toEvents, hlen0] at hL
          omega
        | some op0 =>
          rw [hcur] at hmatch0
          dsimp only at hmatch0
          rw [hmatch0, List.length_append, History.length_flatMap_toEvents, List.length_singleton,
            hlen0] at hL
          have hl : cs.length = (exec.states ⟨exec.len, Nat.lt_succ_self _⟩).completed p := by omega
          have heq_hist : cs0.flatMap OpCall.toEvents ++ [.inv p () op0] =
              cs.flatMap OpCall.toEvents ++ [.inv p () op] := hmatch0.symm.trans hHp
          have hlast := congrArg List.getLast? heq_hist
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.some.injEq, Event.inv.injEq] at hlast
          exact ⟨hl, by rw [eq_of_heq hlast.2.2]⟩
      have hpref := GenericExec.flatMap_toEvents_getElem? p cs (hcs_proc cs (Or.inr ⟨op, hHp⟩))
      refine ⟨fun k hk => ?_, fun x hx hxp => ?_⟩
      · obtain ⟨entry, hmem, hid, hcall⟩ := exec.completed_call_in_linearization p cs hlen_eq.1
          (fun j hj => by
            rw [hHp]
            have h1 := hpref j hj
            have hlt1 : 2 * j < (cs.flatMap OpCall.toEvents).length := by
              rw [History.length_flatMap_toEvents]; omega
            have hlt2 : 2 * j + 1 < (cs.flatMap OpCall.toEvents).length := by
              rw [History.length_flatMap_toEvents]; omega
            rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
            exact h1) k hk
        exact List.mem_map.mpr ⟨entry, hmem, Prod.ext hid hcall⟩
      · obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp hx
        dsimp only at hxp ⊢
        obtain ⟨t_inv, _, hso_inv, hact_inv⟩ := exec.exists_invoke_lt_entry hmem
        have hcomp_le := exec.completed_mono p
          (t₁ := ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩)
          (t₂ := ⟨exec.len, Nat.lt_succ_self _⟩) (Nat.le_of_lt t_inv.2)
        have hidx_eq : (exec.states ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩).completed p =
            entry.opId.idx := by
          have := congrArg OpId.idx hso_inv
          simpa [hact_inv, hxp] using this
        rw [hidx_eq] at hcomp_le
        rcases Nat.lt_or_eq_of_le hcomp_le with hlt | heq
        · left; omega
        · right
          refine ⟨by omega, ?_⟩
          have hact_inv' : exec.actions t_inv = .invoke p entry.op := by
            simpa [hxp] using hact_inv
          have hcur_inv := GenericExec.step_invoke_currentOp (hact_inv' ▸ exec.valid t_inv)
          have hcomp_inv : (exec.states ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩).completed p =
              entry.opId.idx :=
            ((GenericExec.step_invoke_spec (hact_inv' ▸ exec.valid t_inv)).2.2).trans hidx_eq
          have hcur_end := exec.currentOp_persists
            (t₁ := ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩)
            (t₂ := ⟨exec.len, Nat.lt_succ_self _⟩) t_inv.2 hcur_inv (heq.symm.trans hcomp_inv.symm)
          exact Option.some.inj (hcur_end.symm.trans hlen_eq.2)
  have hprec : ∀ e₀ e₁, e₀ ∈ linOps.map Prod.fst → e₁ ∈ linOps.map Prod.fst →
      History.prec exec.history e₀ e₁ → linKeyLt (linKey e₀) (linKey e₁) := by
    intro e₀ e₁ h₀ h₁ hp
    have hmap : linOps.map Prod.fst = exec.linearization.map GenericExec.LinEntry.opId := by
      simp [linOps, List.map_map, Function.comp_def]
    rw [hmap] at h₀ h₁
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp h₀
    obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp h₁
    rw [hlinKey_eq x₀ hx₀, hlinKey_eq x₁ hx₁]
    exact exec.prec_implies_linKeyLt hx₀ hx₁ hp
  have hlegal : (linOps.map Prod.snd).flatMap OpCall.toEvents ∈
      (depqSeqSpec Key (P := P)).allowed := by
    have : linOps.map Prod.snd = exec.linearization.map GenericExec.LinEntry.toOpCall := by
      simp [linOps, List.map_map, Function.comp_def]
    rw [this]
    exact exec.lemma_right_responses
  exact isLinearizable_of_linPoints (exec.wellFormed_history ⟨exec.len, Nat.lt_succ_self _⟩)
    linOps linKey hproc hnodup hsort hmatch hprec hlegal

end Papers.arxiv_2508_13399
