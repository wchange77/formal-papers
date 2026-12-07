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

public import Papers.arxiv_2508_13399.GenericLinearizabilityProof
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Space Complexity Bounds & `MaxPQ` Counterexample (§3.2 of `arXiv:2508.13399`)

This module formalizes the space complexity analysis of Section 3.2 (`main.tex:643–658`) for
Algorithm 1 (`generic-alg`), including:

1. **Exact `MinPQ` space bound (`genericDEPQ_minPQ_size_bound`)**: under `withDelete = true` and
   `dualConsumer = true`, `|(exec.states t).pq .min| ≤ n + c` holds unconditionally at every
   configuration `t`, where `n = |seqItemsOf (prefixBefore (t, 0))|` and `c = |activeProcs|`.
2. **Counterexample to the `MaxPQ` space claim (`genericDEPQ_maxPQ_unbounded_counterexample`,
   `main.tex:657–658`)**: as written in Algorithm 1 (`main.tex:404–434`), if an `Insert(x)` is
   paused between `MinPQ.Insert(x)` and `MaxPQ.Insert(x)` while an `ExtractMin` extracts `x`,
   reserves it, and executes `MaxPQ.Delete(x)` (a no-op before `x` reaches `MaxPQ`), the delayed
   `MaxPQ.Insert(x)` leaks a permanently reserved tombstone into `MaxPQ`. Repeating this pattern
   `K` times yields a valid dual-consumer `withDelete = true` execution with `n ≤ 1`, `c ≤ 2`, and
   `|(finalState).pq .max| = K` for arbitrarily large `K : ℕ`.
3. **Sharp repair for `MaxPQ` (`genericDEPQ_maxPQ_size_bound_of_no_overtake`)**: whenever no item
   in `MaxPQ` was inserted into `MaxPQ` after an `ExtractMin` executed `MaxPQ.Delete` on it (as
   guaranteed, for example, when `Insert` checks `if i.reserved then MaxPQ.Delete(i)` after
   `MaxPQ.Insert(i)`), `|(exec.states t).pq .max| ≤ n + |activeExtractProcs .min| ≤ n + 1`.

## Main definitions

* `Papers.arxiv_2508_13399.activeProcs`, `Papers.arxiv_2508_13399.activeExtractProcs`:
  concurrent active processes and active `Extract(e)` processes at a configuration.
* `Papers.arxiv_2508_13399.maxPQLeakExec`: parametric 2-process counterexample execution
  (`withDelete = true`, `dualConsumer = true`) with `n ≤ 1`, `c ≤ 2`, and `|MaxPQ| = K`.
* `Papers.arxiv_2508_13399.NoLateMaxInsert`: sharp non-overtaking condition restoring
  `|MaxPQ| ≤ n + 1`.

## Main results

* `Papers.arxiv_2508_13399.genericDEPQ_minPQ_size_bound`: `|MinPQ| ≤ n + c` unconditionally.
* `Papers.arxiv_2508_13399.genericDEPQ_maxPQ_unbounded_counterexample`: disproof of
  `|MaxPQ| = O(n + c)` for Algorithm 1 as written (`main.tex:657–658`).
* `Papers.arxiv_2508_13399.genericDEPQ_maxPQ_size_bound_of_no_overtake`: sharp repaired bound
  `|MaxPQ| ≤ n + 1`.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### 1. Active Processes & Shared Step Helpers -/

private def phaseIsActive {Key : Type u} : GenericPhase Key → Bool
  | .idle => false
  | _ => true

private def phaseIsActiveExtract (e : End) {Key : Type u} : GenericPhase Key → Bool
  | .exLoop d => decide (d = e)
  | .exTAS d _ => decide (d = e)
  | .exDel d _ => decide (d = e)
  | .returning (.extract d) _ => decide (d = e)
  | _ => false

/-- Set of processes currently executing an active operation (`threads p ≠ .idle`) at state `s`. -/
def activeProcs {P Key : Type u} [Fintype P] (s : GenericState P Key) : Finset P :=
  Finset.univ.filter fun p => phaseIsActive (s.threads p)

theorem mem_activeProcs_iff {P Key : Type u} [Fintype P] {s : GenericState P Key} {p : P} :
    p ∈ activeProcs s ↔ s.threads p ≠ .idle := by
  unfold activeProcs
  rw [Finset.mem_filter]
  cases s.threads p <;> simp [phaseIsActive]

/-- Set of processes currently in an active `Extract(e)` at state `s`. -/
def activeExtractProcs {P Key : Type u} [Fintype P] (s : GenericState P Key) (e : End) : Finset P :=
  Finset.univ.filter fun p => phaseIsActiveExtract e (s.threads p)

theorem mem_activeExtractProcs_iff {P Key : Type u} [Fintype P] {s : GenericState P Key}
    {e : End} {p : P} :
    p ∈ activeExtractProcs s e ↔ (s.threads p).isActiveExtract e := by
  unfold activeExtractProcs
  rw [Finset.mem_filter]
  cases hph : s.threads p with
  | returning op _ => cases op <;> simp [phaseIsActiveExtract]
  | _ => simp [phaseIsActiveExtract]

private theorem step_pq_added_eq {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}
    {s s' : GenericState P Key} {a : GenericAction P Key} (h : GenericStep wd dc s a s')
    {e : End} {x : PQItem Key} (hns : x ∉ s.pq e) (hss : x ∈ s'.pq e) :
    ∃ r, a = .insPQ r e x := by
  cases h with
  | insMin r _ _ =>
    cases e
    · simp only [Function.update_self, Finset.mem_insert] at hss
      rcases hss with rfl | h1
      · exact ⟨r, rfl⟩
      · exact absurd h1 hns
    · exact absurd (by simpa [Function.update] using hss) hns
  | insMax r _ _ =>
    cases e
    · exact absurd (by simpa [Function.update] using hss) hns
    · simp only [Function.update_self, Finset.mem_insert] at hss
      rcases hss with rfl | h1
      · exact ⟨r, rfl⟩
      · exact absurd h1 hns
  | exPQSome _ d' _ _ _ _ =>
    by_cases hdd : e = d'
    · subst hdd; simp only [Function.update_self] at hss
      exact absurd (Finset.mem_of_mem_erase hss) hns
    · simp only [Function.update_of_ne hdd] at hss; exact absurd hss hns
  | exDelete _ d' _ _ =>
    by_cases hdd : e = d'.other
    · subst hdd; simp only [Function.update_self, Finset.mem_filter] at hss
      exact absurd hss.1 hns
    · simp only [Function.update_of_ne hdd] at hss; exact absurd hss hns
  | invokeInsert _ _ _ | invokeExtract _ _ _ _ | insAlloc _ _ _ | exPQEmpty _ _ _ _
  | exTASSucc _ _ _ _ _ | exTASFail _ _ _ _ _ | ret _ _ _ _ =>
    exact absurd hss hns

private theorem step_frame_other_proc {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} (hne : a.proc ≠ p) :
    s'.threads p = s.threads p ∧ s'.completed p = s.completed p := by
  cases h with
  | invokeInsert q _ _ | invokeExtract q _ _ _ | insAlloc q _ _ | insMin q _ _ | insMax q _ _
  | exPQEmpty q _ _ _ | exPQSome q _ _ _ _ _ | exTASSucc q _ _ _ _ | exTASFail q _ _ _ _
  | exDelete q _ _ _ | ret q _ _ _ =>
    change q ≠ p at hne
    exact ⟨Function.update_of_ne (Ne.symm hne) .., by
      first | rfl | exact Function.update_of_ne (Ne.symm hne) ..⟩

private theorem step_action_of_exTAS {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {e : End} {x : PQItem Key}
    (hp : a.proc = p) (hph : s.threads p = .exTAS e x) :
    a = .exTASSucc p e x ∨ a = .exTASFail p e x := by
  cases h with
  | exTASSucc q _ _ hph' _ =>
    change q = p at hp; subst hp
    rw [hph] at hph'; cases hph'; exact Or.inl rfl
  | exTASFail q _ _ hph' _ =>
    change q = p at hp; subst hp
    rw [hph] at hph'; cases hph'; exact Or.inr rfl
  | invokeInsert q _ hph' | invokeExtract q _ hph' _ | insAlloc q _ hph' | insMin q _ hph'
  | insMax q _ hph' | exPQEmpty q _ hph' _ | exPQSome q _ _ hph' _ _ | exDelete q _ _ hph'
  | ret q _ _ hph' =>
    change q = p at hp; subst hp
    rw [hph] at hph'; nomatch hph'

private theorem step_action_of_exDel {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {e : End} {x : PQItem Key}
    (hp : a.proc = p) (hph : s.threads p = .exDel e x) :
    a = .exDelete p e x ∧ x ∉ s'.pq e.other := by
  cases h with
  | exDelete q _ _ hph' =>
    change q = p at hp; subst hp
    rw [hph] at hph'; cases hph'
    exact ⟨rfl, by simp [Function.update_self]⟩
  | invokeInsert q _ hph' | invokeExtract q _ hph' _ | insAlloc q _ hph' | insMin q _ hph'
  | insMax q _ hph' | exPQEmpty q _ hph' _ | exPQSome q _ _ hph' _ _ | exTASSucc q _ _ hph' _
  | exTASFail q _ _ hph' _ | ret q _ _ hph' =>
    change q = p at hp; subst hp
    rw [hph] at hph'; nomatch hph'

private theorem step_left_insMax_action {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {q : P} {x : PQItem Key}
    (heq : s.threads q = .insMax x) (hne : s'.threads q ≠ .insMax x) :
    a = .insPQ q .max x := by
  cases h with
  | insMax q' _ hph =>
    by_cases hqq : q = q'
    · subst hqq; rw [heq] at hph; cases hph; rfl
    · simp [Function.update_of_ne hqq, heq] at hne
  | invokeInsert q' _ hph | invokeExtract q' _ hph _ | insAlloc q' _ hph | insMin q' _ hph
  | exPQEmpty q' _ hph _ | exPQSome q' _ _ hph _ _ | exTASSucc q' _ _ hph _ | exTASFail q' _ _ hph _
  | exDelete q' _ _ hph | ret q' _ _ hph =>
    have hqq : q ≠ q' := by rintro rfl; rw [heq] at hph; nomatch hph
    simp [Function.update_of_ne hqq, heq] at hne

/-! ### 2. `MinPQ` Space Bound (`|MinPQ| ≤ n + c`) & Repaired `MaxPQ` Bound (`|MaxPQ| ≤ n + 1`) -/

/-- Sharp non-overtaking condition for `MaxPQ` at configuration `t`: no item currently in `MaxPQ`
was inserted into `MaxPQ` after an `ExtractMin` already executed `MaxPQ.Delete` on it. -/
@[expose]
def NoLateMaxInsert {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : GenericExec P Key true true) (t : Fin (exec.len + 1)) : Prop :=
  ∀ (x : PQItem Key), x ∈ (exec.states t).pq .max →
    ∀ (t_del t_ins : Fin exec.len) (p q : P),
      t_del.1 < t.1 → t_ins.1 < t.1 →
      exec.actions t_del = .exDelete p .min x →
      exec.actions t_ins = .insPQ q .max x →
      t_ins.1 < t_del.1

/-- Shared charging lemma for `MinPQ` (unconditionally) and `MaxPQ` (under `NoLateMaxInsert`):
every item `x ∈ (states t).pq e` not in `seqItemsOf (prefixBefore (t, 0))` is charged to a
currently active process in phase `.insMax x` (only when `e = .min`), `.exTAS e.other x`, or
`.exDel e.other x`. -/
private theorem pq_extra_item_charge {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : GenericExec P Key true true) (t : Fin (exec.len + 1)) (e : End)
    (hno_late : e = .max → NoLateMaxInsert exec t)
    {x : PQItem Key} (hx_pq : x ∈ (exec.states t).pq e)
    (hx_notS : x ∉ GenericExec.seqItemsOf (exec.prefixBefore (t.1, 0))) :
    (e = .min ∧ ∃ p : P, (exec.states t).threads p = .insMax x) ∨
    (∃ p : P, (exec.states t).threads p = .exTAS e.other x ∨
              (exec.states t).threads p = .exDel e.other x) := by
  obtain ⟨t_ins, q, hlt_ins, hins⟩ := exec.exists_insPQ_of_mem_pq hx_pq
  by_cases h_ins_pref : ∃ e_ins ∈ exec.prefixBefore (t.1, 0),
      (∃ k, e_ins.op = .insert k) ∧ e_ins.item = some x
  · -- `x` was inserted AND extracted strictly before `(t.1, 0)`.
    have hex_pref : ∃ e_ex ∈ exec.prefixBefore (t.1, 0),
        (∃ d, e_ex.op = .extract d) ∧ e_ex.item = some x := by
      by_contra hno
      push Not at hno
      exact hx_notS ((exec.mem_seqItemsOf_prefixBefore_iff (t.1, 0) x).mpr ⟨h_ins_pref, hno⟩)
    obtain ⟨e_ex, he_pref, ⟨d, hop_ex⟩, hit_ex⟩ := hex_pref
    obtain ⟨he_lin, he_lt_b⟩ := List.mem_filter.mp he_pref
    have he_lt : linKeyLt e_ex.key (t.1, 0) := by
      exact (GenericExec.linKeyLtBool_eq_true _ _).mp he_lt_b
    obtain ⟨t_ex, ht_ex⟩ := exec.mem_linearization_iff.mp he_lin
    rcases exec.mem_emitAt_iff.mp ht_ex with
      ⟨_, _, _, rfl⟩ | ⟨p, d', x', hwin, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · nomatch hit_ex
    · cases hop_ex; cases hit_ex
      have ht_ex_lt : t_ex.1 < t.1 := by
        rcases he_lt with h1 | ⟨_, h2⟩
        · exact h1
        · omega
      -- `d ≠ e`: `t_ex < t` removed `x` from `pq d`, and `x` is never re-inserted into `pq d`.
      have hd_ne : d ≠ e := by
        rintro rfl
        have hspec := GenericExec.step_exPQSome_spec (hwin.1 ▸ exec.valid t_ex)
        have hnot_after : x ∉ (exec.states ⟨t_ex.1 + 1, Nat.succ_lt_succ t_ex.2⟩).pq d := by
          rw [hspec.2.2.2.1]; exact Finset.notMem_erase x _
        obtain ⟨s, hs1, _, hns, hss, _⟩ :=
          GenericExec.exists_first_true (fun u => x ∈ (exec.states u).pq d)
            (Nat.succ_le_of_lt ht_ex_lt) (Nat.le_of_lt_succ t.2) hnot_after hx_pq
        obtain ⟨r, hrs⟩ := step_pq_added_eq (exec.valid s) hns hss
        obtain ⟨t_ins', _, hlt_ins', hins'⟩ := exec.exists_insPQ_of_mem_pq hspec.2.1
        have heq := exec.insPQ_unique_id hrs hins' rfl
        have : s.1 = t_ins'.1 := congrArg Fin.val heq
        dsimp only at hlt_ins'
        omega
      have hd_eq : d = e.other := by cases e <;> cases d <;> simp_all
      subst hd_eq
      right; refine ⟨p, ?_⟩
      obtain ⟨t_tas, htas, hso_tas⟩ := hwin.2
      have hph_after := (GenericExec.step_exPQSome_spec (hwin.1 ▸ exec.valid t_ex)).2.2.2.2.1
      have h_stay : ∀ (k : ℕ) (hk : k ≤ t.1), t_ex.1 + 1 ≤ k →
          let st_k := exec.states ⟨k, Nat.lt_succ_of_le (le_trans hk (Nat.le_of_lt_succ t.2))⟩
          (st_k.threads p = .exTAS e.other x ∨ st_k.threads p = .exDel e.other x) ∧
          st_k.completed p = (exec.states ⟨t_ex.1, Nat.lt_succ_of_lt t_ex.2⟩).completed p := by
        intro k
        induction k with
        | zero => intro _ hge; omega
        | succ m ih =>
          intro hm hge
          rcases Nat.eq_or_lt_of_le hge with heq | hlt_m
          · have hfin : (⟨m + 1, Nat.lt_succ_of_le (le_trans hm (Nat.le_of_lt_succ t.2))⟩ :
                Fin (exec.len + 1)) = ⟨t_ex.1 + 1, Nat.succ_lt_succ t_ex.2⟩ := Fin.ext heq.symm
            rw [hfin]
            exact ⟨Or.inl hph_after,
              (GenericExec.step_exPQSome_spec (hwin.1 ▸ exec.valid t_ex)).2.2.2.2.2⟩
          · have hm_lt : m < exec.len := lt_of_lt_of_le hm (Nat.le_of_lt_succ t.2)
            obtain ⟨hph_m, hcomp_m⟩ := ih (Nat.le_of_succ_le hm) (Nat.le_of_lt_succ hlt_m)
            have hstep := exec.valid ⟨m, hm_lt⟩
            by_cases hp_act : (exec.actions ⟨m, hm_lt⟩).proc = p
            · rcases hph_m with htas_m | hdel_m
              · rcases step_action_of_exTAS hstep hp_act htas_m with hsucc_m | hfail_m
                · have hspec := GenericExec.step_exTASSucc_spec (hsucc_m ▸ hstep)
                  exact ⟨Or.inr (by simpa using hspec.2.2.2.1), hspec.2.2.2.2.trans hcomp_m⟩
                · exfalso
                  have hres_m := (GenericExec.step_exTASFail_spec (hfail_m ▸ hstep)).2.1
                  have hunres_tas := (GenericExec.step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.1
                  have hm_lt_tas : m < t_tas.1 := by
                    by_contra hge_tas
                    push Not at hge_tas
                    rcases Nat.eq_or_lt_of_le hge_tas with heq_t | hlt_t
                    · have : t_tas = ⟨m, hm_lt⟩ := Fin.ext heq_t
                      subst this; rw [htas] at hfail_m; nomatch hfail_m
                    · have hpl : GenericExec.isPostLoop
                          ((exec.states ⟨t_tas.1 + 1, Nat.succ_lt_succ t_tas.2⟩).threads p) := by
                        rw [(GenericExec.step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.2.2.1]
                        trivial
                      have hcomp_eq : (exec.states ⟨m, Nat.lt_succ_of_lt hm_lt⟩).completed p =
                          (exec.states ⟨t_tas.1 + 1, Nat.succ_lt_succ t_tas.2⟩).completed p := by
                        have hc1 :=
                          (GenericExec.step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.2.2.2
                        have hc2 : (exec.states ⟨t_tas.1, Nat.lt_succ_of_lt t_tas.2⟩).completed p =
                            (exec.states ⟨t_ex.1, Nat.lt_succ_of_lt t_ex.2⟩).completed p := by
                          simpa [htas, hwin.1] using congrArg OpId.idx hso_tas
                        exact hcomp_m.trans (hc2.symm.trans hc1.symm)
                      have hpl_m := exec.postLoop_persists (Nat.succ_le_of_lt hlt_t) hpl hcomp_eq
                      rw [htas_m] at hpl_m; exact hpl_m
                  have hres_tas := exec.reserved_mono (t₁ := ⟨m, Nat.lt_succ_of_lt hm_lt⟩)
                    (t₂ := ⟨t_tas.1, Nat.lt_succ_of_lt t_tas.2⟩) (Nat.le_of_lt hm_lt_tas) hres_m
                  rw [hunres_tas] at hres_tas; exact Bool.noConfusion hres_tas
              · exfalso
                obtain ⟨hdel_act, hnot_m1⟩ := step_action_of_exDel hstep hp_act hdel_m
                rw [End.other_other] at hnot_m1
                obtain ⟨s, hs1, hs2, hns, hss, _⟩ :=
                  GenericExec.exists_first_true (fun u => x ∈ (exec.states u).pq e)
                    hm (Nat.le_of_lt_succ t.2) hnot_m1 hx_pq
                obtain ⟨r, hrs⟩ := step_pq_added_eq (exec.valid s) hns hss
                -- Now `s ≥ m + 1` executed `insPQ r e x`:
                -- For `e = .min`, `x` was extracted from `pq .max` at `t_ex < m`, so `insMin x`
                -- already occurred strictly before `t_ex < s` (contradicting `insPQ_unique_id`)!
                -- For `e = .max`, `NoLateMaxInsert` forbids `insMax x` after `exDelete .min x`!
                cases e
                · have hmem_max := (GenericExec.step_exPQSome_spec (hwin.1 ▸ exec.valid t_ex)).2.1
                  obtain ⟨t_max, _, hlt_max, hmax⟩ := exec.exists_insPQ_of_mem_pq hmem_max
                  obtain ⟨t_min', hlt_min', hmin', _⟩ := exec.exists_insMin_before_insMax hmax
                  have heq := exec.insPQ_unique_id hrs hmin' rfl
                  have : s.1 = t_min'.1 := congrArg Fin.val heq
                  dsimp only at hlt_max; omega
                · have hlt_sm := hno_late rfl x hx_pq ⟨m, hm_lt⟩ s p r
                    (Nat.lt_of_succ_le hm) hs2 hdel_act hrs
                  dsimp only at hlt_sm; omega
            · obtain ⟨hfr1, hfr2⟩ := step_frame_other_proc hstep hp_act
              exact ⟨hfr1.symm ▸ hph_m, hfr2.trans hcomp_m⟩
      exact (h_stay t.1 (le_refl _) (Nat.succ_le_of_lt ht_ex_lt)).1
    · nomatch hop_ex
    · nomatch hop_ex
  · -- `x` was NOT inserted in `prefixBefore (t.1, 0)`.
    cases e
    · left; refine ⟨rfl, q, ?_⟩
      have hph_after := (GenericExec.step_insMin_spec (hins ▸ exec.valid t_ins)).2.1
      by_contra hne
      obtain ⟨u, _, hu2, hnu, huu, _⟩ :=
        GenericExec.exists_first_true (fun v => (exec.states v).threads q ≠ .insMax x)
          (Nat.succ_le_of_lt hlt_ins) (Nat.le_of_lt_succ t.2) (not_not.mpr hph_after) hne
      have hu_max := step_left_insMax_action (exec.valid u) (not_not.mp hnu) huu
      by_cases hwin : exec.HasWinningMinExtractBefore x u.1
      · obtain ⟨t_ex, p_ex, hlt_ex, hwin_ex⟩ := hwin
        have hnomax : ¬ exec.HasInsMaxBefore x t_ex.1 := by
          rintro ⟨tm', _, hlt', hm'⟩
          have := exec.insPQ_unique_id hm' hu_max rfl; subst this; omega
        have hmin_lt_ex : t_ins.1 < t_ex.1 := by
          have hmem := (GenericExec.step_exPQSome_spec (hwin_ex.1 ▸ exec.valid t_ex)).2.1
          obtain ⟨tm', _, hlt', hm'⟩ := exec.exists_insPQ_of_mem_pq hmem
          have := exec.insPQ_unique_id hins hm' rfl; exact this ▸ hlt'
        let e_ins : GenericExec.LinEntry P Key :=
          ⟨exec.stepOp t_ins, .insert x.key, .insertAck, t_ex.1, 0, some x⟩
        have hl : e_ins ∈ exec.linearization :=
          exec.mem_linearization_iff.mpr ⟨t_ex, exec.mem_emitAt_iff.mpr
            (Or.inr (Or.inr (Or.inl ⟨p_ex, x, t_ins, q, hwin_ex, hnomax, hmin_lt_ex, hins, rfl⟩)))⟩
        exact h_ins_pref ⟨e_ins, List.mem_filter.mpr ⟨hl,
          (GenericExec.linKeyLtBool_eq_true _ _).mpr
            (linKeyLt_of_fst_lt (lt_trans hlt_ex hu2))⟩,
          ⟨x.key, rfl⟩, rfl⟩
      · let e_ins : GenericExec.LinEntry P Key :=
          ⟨exec.stepOp u, .insert x.key, .insertAck, u.1, 1, some x⟩
        have hl : e_ins ∈ exec.linearization :=
          exec.mem_linearization_iff.mpr ⟨u, exec.mem_emitAt_iff.mpr
            (Or.inr (Or.inr (Or.inr ⟨q, x, hu_max, hwin, rfl⟩)))⟩
        exact h_ins_pref ⟨e_ins, List.mem_filter.mpr ⟨hl, by
          exact (GenericExec.linKeyLtBool_eq_true _ _).mpr (linKeyLt_of_fst_lt hu2)⟩,
          ⟨x.key, rfl⟩, rfl⟩
    · exfalso
      by_cases hwin : exec.HasWinningMinExtractBefore x t_ins.1
      · obtain ⟨t_ex, p_ex, hlt_ex, hwin_ex⟩ := hwin
        have hnomax : ¬ exec.HasInsMaxBefore x t_ex.1 := by
          rintro ⟨tm', _, hlt', hm'⟩
          have := exec.insPQ_unique_id hm' hins rfl; subst this; omega
        obtain ⟨t_min, _, hmin, _⟩ := exec.exists_insMin_before_insMax hins
        have hmin_lt_ex : t_min.1 < t_ex.1 := by
          have hmem := (GenericExec.step_exPQSome_spec (hwin_ex.1 ▸ exec.valid t_ex)).2.1
          obtain ⟨tm', _, hlt', hm'⟩ := exec.exists_insPQ_of_mem_pq hmem
          have := exec.insPQ_unique_id hmin hm' rfl; exact this ▸ hlt'
        let e_ins : GenericExec.LinEntry P Key :=
          ⟨exec.stepOp t_min, .insert x.key, .insertAck, t_ex.1, 0, some x⟩
        have hl : e_ins ∈ exec.linearization :=
          exec.mem_linearization_iff.mpr ⟨t_ex, exec.mem_emitAt_iff.mpr
            (Or.inr (Or.inr (Or.inl ⟨p_ex, x, t_min, q, hwin_ex, hnomax, hmin_lt_ex, hmin, rfl⟩)))⟩
        exact h_ins_pref ⟨e_ins, List.mem_filter.mpr ⟨hl,
          (GenericExec.linKeyLtBool_eq_true _ _).mpr
            (linKeyLt_of_fst_lt (lt_trans hlt_ex hlt_ins))⟩, ⟨x.key, rfl⟩, rfl⟩
      · let e_ins : GenericExec.LinEntry P Key :=
          ⟨exec.stepOp t_ins, .insert x.key, .insertAck, t_ins.1, 1, some x⟩
        have hl : e_ins ∈ exec.linearization :=
          exec.mem_linearization_iff.mpr ⟨t_ins, exec.mem_emitAt_iff.mpr
            (Or.inr (Or.inr (Or.inr ⟨q, x, hins, hwin, rfl⟩)))⟩
        exact h_ins_pref ⟨e_ins, List.mem_filter.mpr ⟨hl, by
          exact (GenericExec.linKeyLtBool_eq_true _ _).mpr (linKeyLt_of_fst_lt hlt_ins)⟩,
          ⟨x.key, rfl⟩, rfl⟩

/-- **Section 3.2 `MinPQ` Space Bound (`main.tex:657–658`)**: in Algorithm 1 with optional deletions
(`withDelete = true`) and dual consumers (`dualConsumer = true`), at every configuration `t`,
`|(exec.states t).pq .min| ≤ n + c`, where `n = |seqItemsOf (prefixBefore (t, 0))|` and
`c = |activeProcs (exec.states t)|`. -/
theorem genericDEPQ_minPQ_size_bound {P Key : Type u} [DecidableEq P] [LinearOrder Key] [Fintype P]
    (exec : GenericExec P Key true true) (t : Fin (exec.len + 1)) :
    ((exec.states t).pq .min).card ≤
      (GenericExec.seqItemsOf (exec.prefixBefore (t.1, 0))).card +
        (activeProcs (exec.states t)).card := by
  classical
  set S := GenericExec.seqItemsOf (exec.prefixBefore (t.1, 0))
  set extra := ((exec.states t).pq .min) \ S
  have hsplit : ((exec.states t).pq .min).card ≤ S.card + extra.card := by
    have hsub : (exec.states t).pq .min ⊆ S ∪ extra := fun x hx => by
      by_cases hS : x ∈ S
      · exact Finset.mem_union_left _ hS
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hS⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le S extra)
  have hextra : ∀ x ∈ extra, ∃ p ∈ activeProcs (exec.states t),
      (exec.states t).threads p = .insMax x ∨
      (exec.states t).threads p = .exTAS .max x ∨
      (exec.states t).threads p = .exDel .max x := by
    intro x hx
    obtain ⟨hx_pq, hx_notS⟩ := Finset.mem_sdiff.mp hx
    rcases pq_extra_item_charge exec t .min (fun h => nomatch h) hx_pq hx_notS with
      ⟨_, p, hph⟩ | ⟨p, hph | hph⟩
    · exact ⟨p, mem_activeProcs_iff.mpr (by rw [hph]; exact nofun), Or.inl hph⟩
    · exact ⟨p, mem_activeProcs_iff.mpr (by rw [hph]; exact nofun), Or.inr (Or.inl hph)⟩
    · exact ⟨p, mem_activeProcs_iff.mpr (by rw [hph]; exact nofun), Or.inr (Or.inr hph)⟩
  have hcard_extra : extra.card ≤ (activeProcs (exec.states t)).card := by
    by_cases hemp : extra = ∅
    · rw [hemp]; simp
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have p0 : P := (hextra x0 hx0).choose
      refine Finset.card_le_card_of_injOn
        (fun x => if h : x ∈ extra then (hextra x h).choose else p0) ?_ ?_
      · intro x hx
        have hx' : x ∈ extra := hx
        simp only [hx', ↓reduceDIte]
        exact (hextra x hx').choose_spec.1
      · intro x hx y hy heq
        have hx' : x ∈ extra := hx
        have hy' : y ∈ extra := hy
        simp only [hx', hy', ↓reduceDIte] at heq
        have hx_ph := (hextra x hx').choose_spec.2
        have hy_ph := (hextra y hy').choose_spec.2
        rw [heq] at hx_ph
        rcases hx_ph with h1 | h1 | h1 <;> rcases hy_ph with h2 | h2 | h2 <;>
          (rw [h1] at h2; first | cases h2; rfl | nomatch h2)
  omega

/-- **Sharp Repaired `MaxPQ` Space Bound (`main.tex:657–658`)**: under `NoLateMaxInsert exec t`,
`|(exec.states t).pq .max| ≤ n + |activeExtractProcs (exec.states t) .min| ≤ n + 1`. -/
theorem genericDEPQ_maxPQ_size_bound_of_no_overtake {P Key : Type u} [DecidableEq P]
    [LinearOrder Key] [Fintype P] (exec : GenericExec P Key true true) (t : Fin (exec.len + 1))
    (hno_late : NoLateMaxInsert exec t) :
    ((exec.states t).pq .max).card ≤
      (GenericExec.seqItemsOf (exec.prefixBefore (t.1, 0))).card +
        (activeExtractProcs (exec.states t) .min).card ∧
    (activeExtractProcs (exec.states t) .min).card ≤ 1 := by
  classical
  have hle1 : (activeExtractProcs (exec.states t) .min).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    exact (exec.dualConsumerInv t).proc_eq
      (mem_activeExtractProcs_iff.mp hp) (mem_activeExtractProcs_iff.mp hq)
  set S := GenericExec.seqItemsOf (exec.prefixBefore (t.1, 0))
  set extra := ((exec.states t).pq .max) \ S
  have hsplit : ((exec.states t).pq .max).card ≤ S.card + extra.card := by
    have hsub : (exec.states t).pq .max ⊆ S ∪ extra := fun x hx => by
      by_cases hS : x ∈ S
      · exact Finset.mem_union_left _ hS
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hS⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le S extra)
  have hextra : ∀ x ∈ extra, ∃ p ∈ activeExtractProcs (exec.states t) .min,
      (exec.states t).threads p = .exTAS .min x ∨
      (exec.states t).threads p = .exDel .min x := by
    intro x hx
    obtain ⟨hx_pq, hx_notS⟩ := Finset.mem_sdiff.mp hx
    rcases pq_extra_item_charge exec t .max (fun _ => hno_late) hx_pq hx_notS with
      ⟨hbad, _⟩ | ⟨p, hph | hph⟩
    · nomatch hbad
    · exact ⟨p, mem_activeExtractProcs_iff.mpr (by rw [hph]; simp),
        Or.inl hph⟩
    · exact ⟨p, mem_activeExtractProcs_iff.mpr (by rw [hph]; simp),
        Or.inr hph⟩
  have hcard_extra : extra.card ≤ (activeExtractProcs (exec.states t) .min).card := by
    by_cases hemp : extra = ∅
    · rw [hemp]; simp
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have p0 : P := (hextra x0 hx0).choose
      refine Finset.card_le_card_of_injOn
        (fun x => if h : x ∈ extra then (hextra x h).choose else p0) ?_ ?_
      · intro x hx
        have hx' : x ∈ extra := hx
        simp only [hx', ↓reduceDIte]
        exact (hextra x hx').choose_spec.1
      · intro x hx y hy heq
        have hx' : x ∈ extra := hx
        have hy' : y ∈ extra := hy
        simp only [hx', hy', ↓reduceDIte] at heq
        have hx_ph := (hextra x hx').choose_spec.2
        have hy_ph := (hextra y hy').choose_spec.2
        rw [heq] at hx_ph
        rcases hx_ph with h1 | h1 <;> rcases hy_ph with h2 | h2 <;>
          (rw [h1] at h2; first | cases h2; rfl | nomatch h2)
  exact ⟨by omega, hle1⟩

/-! ### 3. Case-1 Disproof of `|MaxPQ| = O(n + c)` for Algorithm 1 (`main.tex:657–658`) -/

private def leakRoundAct (j r : ℕ) : GenericAction (Fin 2) ℕ :=
  match r with
  | 0 => .invoke 0 (.insert j)
  | 1 => .insAlloc 0 j j
  | 2 => .insPQ 0 .min ⟨j, j⟩
  | 3 => .invoke 1 (.extract .min)
  | 4 => .exPQSome 1 .min ⟨j, j⟩
  | 5 => .exTASSucc 1 .min ⟨j, j⟩
  | 6 => .exDelete 1 .min ⟨j, j⟩
  | 7 => .ret 1 (.extractRet (some j))
  | 8 => .insPQ 0 .max ⟨j, j⟩
  | _ => .ret 0 .insertAck

private def leakMaxSet (k : ℕ) : Finset (PQItem ℕ) :=
  (Finset.range k).image fun j => ⟨j, j⟩

private theorem leakMaxSet_card (k : ℕ) : (leakMaxSet k).card = k := by
  unfold leakMaxSet
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg PQItem.id h), Finset.card_range]

private theorem leakMaxSet_succ (k : ℕ) :
    leakMaxSet (k + 1) = insert ⟨k, k⟩ (leakMaxSet k) := by
  simp [leakMaxSet, Finset.range_add_one]

private def leakStepFn (s : GenericState (Fin 2) ℕ) :
    GenericAction (Fin 2) ℕ → GenericState (Fin 2) ℕ
  | .invoke p (.insert k) =>
    { s with threads := Function.update s.threads p (.insAlloc k)
             history := s.history ++ [.inv p () (.insert k)] }
  | .invoke p (.extract e) =>
    { s with threads := Function.update s.threads p (.exLoop e)
             history := s.history ++ [.inv p () (.extract e)] }
  | .insAlloc p k id =>
    { s with nextId := id + 1
             threads := Function.update s.threads p (.insMin ⟨id, k⟩) }
  | .insPQ p .min it =>
    { s with pq := Function.update s.pq .min (insert it (s.pq .min))
             threads := Function.update s.threads p (.insMax it) }
  | .insPQ p .max it =>
    { s with pq := Function.update s.pq .max (insert it (s.pq .max))
             threads := Function.update s.threads p (.returning (.insert it.key) .insertAck) }
  | .exPQEmpty p e =>
    { s with threads := Function.update s.threads p (.returning (.extract e) (.extractRet none)) }
  | .exPQSome p e it =>
    { s with pq := Function.update s.pq e ((s.pq e).erase it)
             threads := Function.update s.threads p (.exTAS e it) }
  | .exTASSucc p e it =>
    { s with reserved := Function.update s.reserved it.id true
             threads := Function.update s.threads p (.exDel e it) }
  | .exTASFail p e _ =>
    { s with threads := Function.update s.threads p (.exLoop e) }
  | .exDelete p e it =>
    { s with pq := Function.update s.pq e.other ((s.pq e.other).filter fun y => y.id ≠ it.id)
             threads := Function.update s.threads p
               (.returning (.extract e) (.extractRet (some it.key))) }
  | .ret p resp =>
    { s with threads := Function.update s.threads p .idle
             completed := Function.update s.completed p (s.completed p + 1)
             history := s.history ++ [.resp p () resp] }

private def leakState : ℕ → GenericState (Fin 2) ℕ
  | 0 => genericInit (Fin 2) ℕ
  | n + 1 => leakStepFn (leakState n) (leakRoundAct (n / 10) (n % 10))

private theorem leakState_base (j : ℕ) :
    (leakState (10 * j)).pq .min = ∅ ∧
    (leakState (10 * j)).pq .max = leakMaxSet j ∧
    (∀ id, (leakState (10 * j)).reserved id = decide (id < j)) ∧
    (leakState (10 * j)).nextId = j ∧
    (leakState (10 * j)).threads 0 = .idle ∧
    (leakState (10 * j)).threads 1 = .idle := by
  induction j with
  | zero =>
    simp [leakState, leakMaxSet]
  | succ j ih =>
    obtain ⟨hmin, hmax, hres, hnid, h0, h1⟩ := ih
    have hstep_div : ∀ r < 10, (10 * j + r) / 10 = j ∧ (10 * j + r) % 10 = r := by
      intro r hr
      exact ⟨by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero],
             by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    -- Unroll the 10 steps of round `j` cleanly.
    have hs1 : leakState (10 * j + 1) =
        leakStepFn (leakState (10 * j)) (.invoke 0 (.insert j)) := by
      change leakStepFn (leakState (10 * j)) (leakRoundAct ((10 * j) / 10) ((10 * j) % 10)) = _
      have := hstep_div 0 (by decide); simp only [Nat.add_zero] at this
      rw [this.1, this.2]; rfl
    have hs2 : leakState (10 * j + 2) =
        leakStepFn (leakState (10 * j + 1)) (.insAlloc 0 j j) := by
      have := hstep_div 1 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 1) / 10) ((10 * j + 1) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs3 : leakState (10 * j + 3) =
        leakStepFn (leakState (10 * j + 2)) (.insPQ 0 .min ⟨j, j⟩) := by
      have := hstep_div 2 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 2) / 10) ((10 * j + 2) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs4 : leakState (10 * j + 4) =
        leakStepFn (leakState (10 * j + 3)) (.invoke 1 (.extract .min)) := by
      have := hstep_div 3 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 3) / 10) ((10 * j + 3) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs5 : leakState (10 * j + 5) =
        leakStepFn (leakState (10 * j + 4)) (.exPQSome 1 .min ⟨j, j⟩) := by
      have := hstep_div 4 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 4) / 10) ((10 * j + 4) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs6 : leakState (10 * j + 6) =
        leakStepFn (leakState (10 * j + 5)) (.exTASSucc 1 .min ⟨j, j⟩) := by
      have := hstep_div 5 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 5) / 10) ((10 * j + 5) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs7 : leakState (10 * j + 7) =
        leakStepFn (leakState (10 * j + 6)) (.exDelete 1 .min ⟨j, j⟩) := by
      have := hstep_div 6 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 6) / 10) ((10 * j + 6) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs8 : leakState (10 * j + 8) =
        leakStepFn (leakState (10 * j + 7)) (.ret 1 (.extractRet (some j))) := by
      have := hstep_div 7 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 7) / 10) ((10 * j + 7) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs9 : leakState (10 * j + 9) =
        leakStepFn (leakState (10 * j + 8)) (.insPQ 0 .max ⟨j, j⟩) := by
      have := hstep_div 8 (by decide)
      change leakStepFn _ (leakRoundAct ((10 * j + 8) / 10) ((10 * j + 8) % 10)) = _
      rw [this.1, this.2]; rfl
    have hs10 : leakState (10 * (j + 1)) =
        leakStepFn (leakState (10 * j + 9)) (.ret 0 .insertAck) := by
      have := hstep_div 9 (by decide)
      rw [show 10 * (j + 1) = (10 * j + 9) + 1 by omega]
      change leakStepFn _ (leakRoundAct ((10 * j + 9) / 10) ((10 * j + 9) % 10)) = _
      rw [this.1, this.2]; rfl
    have hfilt_id : (leakMaxSet j).filter (fun y => y.id ≠ j) = leakMaxSet j := by
      rw [Finset.filter_eq_self]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hi
      dsimp only; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
      simp [leakStepFn, hmin, Function.update]
    · rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
      simp [leakStepFn, hmax, hfilt_id, leakMaxSet_succ, Function.update]
    · intro id
      rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
      simp only [leakStepFn]
      by_cases hid : id = j
      · subst hid; simp [Function.update_self]
      · simp only [Function.update_of_ne hid, hres id]
        by_cases hlt : id < j
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ id < j + 1 := by omega
          simp [hlt, this]
    · rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
      simp [leakStepFn]
    · rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
      simp [leakStepFn, Function.update]
    · rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
      simp [leakStepFn, Function.update]

/-- Parametric 2-process dual-consumer execution of Algorithm 1 with optional deletions enabled
(`withDelete = true`, `dualConsumer = true`) that leaks `K` permanently reserved items into `MaxPQ`
while maintaining sequential DEPQ size `≤ 1` and contention `≤ 2`. -/
def maxPQLeakExec (K : ℕ) : GenericExec (Fin 2) ℕ true true where
  len := 10 * K
  states t := leakState t.1
  actions t := leakRoundAct (t.1 / 10) (t.1 % 10)
  init_eq := rfl
  valid t := by
    set j := t.1 / 10
    set r := t.1 % 10
    have hr : r < 10 := Nat.mod_lt t.1 (by decide)
    have ht_eq : t.1 = 10 * j + r := (Nat.div_add_mod t.1 10).symm
    obtain ⟨hmin, hmax, hres, hnid, h0, h1⟩ := leakState_base j
    have hstep_div : ∀ m < 10, (10 * j + m) / 10 = j ∧ (10 * j + m) % 10 = m := by
      intro m hm
      exact ⟨by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm, Nat.add_zero],
             by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]⟩
    have hunroll : ∀ m < 10,
        leakState (10 * j + m + 1) = leakStepFn (leakState (10 * j + m)) (leakRoundAct j m) := by
      intro m hm
      have hd := hstep_div m hm
      change leakStepFn (leakState (10 * j + m))
        (leakRoundAct ((10 * j + m) / 10) ((10 * j + m) % 10)) = _
      rw [hd.1, hd.2]
    change GenericStep true true (leakState t.1) (leakRoundAct j r)
      (leakStepFn (leakState t.1) (leakRoundAct j r))
    rw [ht_eq]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 := by omega
    rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    all_goals rw [hr]
    · exact GenericStep.invokeInsert _ 0 j (by simpa using h0)
    · have hst := hunroll 0 (by decide)
      simp only [Nat.add_zero, leakRoundAct] at hst
      rw [hst]
      simpa only [hnid, leakRoundAct, leakStepFn] using
        GenericStep.insAlloc (withDelete := true) (dualConsumer := true)
          (leakStepFn (leakState (10 * j)) (.invoke 0 (.insert j))) 0 j
          (by simp [leakStepFn, Function.update_self])
    · rw [hunroll 1 (by decide), hunroll 0 (by decide)]
      exact GenericStep.insMin _ 0 ⟨j, j⟩ (by simp [leakRoundAct, leakStepFn, Function.update_self])
    · rw [hunroll 2 (by decide), hunroll 1 (by decide), hunroll 0 (by decide)]
      refine GenericStep.invokeExtract _ 1 .min
        (by simp [leakRoundAct, leakStepFn, Function.update, h1]) (fun _ q => ?_)
      fin_cases q <;> simp [leakRoundAct, leakStepFn, Function.update, h1]
    · rw [hunroll 3 (by decide), hunroll 2 (by decide), hunroll 1 (by decide),
        hunroll 0 (by decide)]
      exact GenericStep.exPQSome _ 1 .min ⟨j, j⟩
        (by simp [leakRoundAct, leakStepFn, Function.update])
        (by simp [leakRoundAct, leakStepFn, Function.update])
        (by intro y hy
            have hy_eq : y = ⟨j, j⟩ := by
              simpa [leakRoundAct, leakStepFn, Function.update, hmin] using hy
            subst hy_eq; exact beforeLe_refl _ _)
    · rw [hunroll 4 (by decide), hunroll 3 (by decide), hunroll 2 (by decide),
        hunroll 1 (by decide), hunroll 0 (by decide)]
      exact GenericStep.exTASSucc _ 1 .min ⟨j, j⟩
        (by simp [leakRoundAct, leakStepFn, Function.update])
        (by simp [leakRoundAct, leakStepFn, hres j])
    · rw [hunroll 5 (by decide), hunroll 4 (by decide), hunroll 3 (by decide),
        hunroll 2 (by decide), hunroll 1 (by decide), hunroll 0 (by decide)]
      exact GenericStep.exDelete _ 1 .min ⟨j, j⟩
        (by simp [leakRoundAct, leakStepFn, Function.update])
    · rw [hunroll 6 (by decide), hunroll 5 (by decide), hunroll 4 (by decide),
        hunroll 3 (by decide), hunroll 2 (by decide), hunroll 1 (by decide), hunroll 0 (by decide)]
      exact GenericStep.ret _ 1 (.extract .min) (.extractRet (some j))
        (by simp [leakRoundAct, leakStepFn, Function.update])
    · rw [hunroll 7 (by decide), hunroll 6 (by decide), hunroll 5 (by decide),
        hunroll 4 (by decide), hunroll 3 (by decide), hunroll 2 (by decide),
        hunroll 1 (by decide), hunroll 0 (by decide)]
      exact GenericStep.insMax _ 0 ⟨j, j⟩
        (by simp [leakRoundAct, leakStepFn, Function.update])
    · rw [hunroll 8 (by decide), hunroll 7 (by decide), hunroll 6 (by decide),
        hunroll 5 (by decide), hunroll 4 (by decide), hunroll 3 (by decide),
        hunroll 2 (by decide), hunroll 1 (by decide), hunroll 0 (by decide)]
      exact GenericStep.ret _ 0 (.insert j) .insertAck
        (by simp [leakRoundAct, leakStepFn, Function.update])

/-- **Case-1 Disproof of `|MaxPQ| = O(n + c)` (`main.tex:657–658`)**: for every `K : ℕ`,
`maxPQLeakExec K` is a valid dual-consumer execution of Algorithm 1 with optional deletions enabled
(`withDelete = true`, `dualConsumer = true`) such that:
1. every prefix of its linearization has sequential DEPQ size `≤ 1` (`n ≤ 1`),
2. every configuration has point contention `≤ 2` (`c ≤ 2`), and
3. its final `MaxPQ` contains `K` elements.

Consequently, no bound `B(n, c)` (in particular no `O(n + c)` bound) can bound `|MaxPQ|` for
Algorithm 1 as written in `main.tex:404–434`. -/
theorem genericDEPQ_maxPQ_unbounded_counterexample :
    (∀ K : ℕ,
      (∀ k : ℕ × ℕ, (GenericExec.seqItemsOf ((maxPQLeakExec K).prefixBefore k)).card ≤ 1) ∧
      (∀ t : Fin ((maxPQLeakExec K).len + 1),
        (activeProcs ((maxPQLeakExec K).states t)).card ≤ 2) ∧
      ((maxPQLeakExec K).finalState.pq .max).card = K) ∧
    ¬ ∃ B : ℕ, ∀ (exec : GenericExec (Fin 2) ℕ true true),
      (∀ k : ℕ × ℕ, (GenericExec.seqItemsOf (exec.prefixBefore k)).card ≤ 1) →
      (∀ t : Fin (exec.len + 1), (activeProcs (exec.states t)).card ≤ 2) →
      ∀ t : Fin (exec.len + 1), ((exec.states t).pq .max).card ≤ B := by
  have hK : ∀ K : ℕ,
      (∀ k : ℕ × ℕ, (GenericExec.seqItemsOf ((maxPQLeakExec K).prefixBefore k)).card ≤ 1) ∧
      (∀ t : Fin ((maxPQLeakExec K).len + 1),
        (activeProcs ((maxPQLeakExec K).states t)).card ≤ 2) ∧
      ((maxPQLeakExec K).finalState.pq .max).card = K := by
    intro K
    refine ⟨?_, ?_, ?_⟩
    · -- At any timestamp `k`, `seqItemsOf (prefixBefore k)` has size `≤ 1` because every `Insert`
      -- in `maxPQLeakExec K` is linearized by Rule L2b at `(10*j + 4, 0)` immediately before its
      -- paired winning `ExtractMin` at `(10*j + 4, 1)`!
      intro k
      rw [Finset.card_le_one]
      intro x hx y hy
      obtain ⟨⟨ex, hex_pref, ⟨kx, hopx⟩, hitx⟩, hnoex_x⟩ :=
        ((maxPQLeakExec K).mem_seqItemsOf_prefixBefore_iff k x).mp hx
      obtain ⟨⟨ey, hey_pref, ⟨ky, hopy⟩, hity⟩, hnoex_y⟩ :=
        ((maxPQLeakExec K).mem_seqItemsOf_prefixBefore_iff k y).mp hy
      -- Rule L2a never fires in `maxPQLeakExec K`: at `t = 10*j + 8`, step `10*j + 4 < t`
      -- was already a winning `ExtractMin` on `⟨j, j⟩`.
      have hno_L2a : ∀ (t : Fin (maxPQLeakExec K).len) (p : Fin 2) (it' : PQItem ℕ),
          (maxPQLeakExec K).actions t = .insPQ p .max it' →
          ¬ (maxPQLeakExec K).HasWinningMinExtractBefore it' t.1 → False := by
        intro t p it' hmax hnowin
        have hr_eq : t.1 % 10 = 8 ∧ it' = ⟨t.1 / 10, t.1 / 10⟩ := by
          have hact := hmax
          dsimp only [maxPQLeakExec] at hact
          have hr : t.1 % 10 < 10 := Nat.mod_lt t.1 (by decide)
          set r := t.1 % 10
          have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
              r = 8 ∨ r = 9 := by omega
          rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
          all_goals (simp only [hr, leakRoundAct] at hact; cases hact)
          exact ⟨hr, rfl⟩
        set j := t.1 / 10
        have ht_eq : t.1 = 10 * j + 8 := by
          have := Nat.div_add_mod t.1 10; omega
        have h4_lt : 10 * j + 4 < 10 * K := by
          have := t.2; dsimp [maxPQLeakExec] at this; omega
        have h5_lt : 10 * j + 5 < 10 * K := by
          have := t.2; dsimp [maxPQLeakExec] at this; omega
        let t4 : Fin (maxPQLeakExec K).len := ⟨10 * j + 4, h4_lt⟩
        let t5 : Fin (maxPQLeakExec K).len := ⟨10 * j + 5, h5_lt⟩
        have hd4 : (10 * j + 4) / 10 = j ∧ (10 * j + 4) % 10 = 4 :=
          ⟨by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide), Nat.add_zero],
           by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]⟩
        have hd5 : (10 * j + 5) / 10 = j ∧ (10 * j + 5) % 10 = 5 :=
          ⟨by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide), Nat.add_zero],
           by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]⟩
        have ha4 : (maxPQLeakExec K).actions t4 = .exPQSome 1 .min ⟨j, j⟩ := by
          dsimp only [maxPQLeakExec, t4]; rw [hd4.1, hd4.2]; rfl
        have ha5 : (maxPQLeakExec K).actions t5 = .exTASSucc 1 .min ⟨j, j⟩ := by
          dsimp only [maxPQLeakExec, t5]; rw [hd5.1, hd5.2]; rfl
        have hso45 : (maxPQLeakExec K).stepOp t5 = (maxPQLeakExec K).stepOp t4 := by
          have hc :=
            (GenericExec.step_exPQSome_spec (ha4 ▸ (maxPQLeakExec K).valid t4)).2.2.2.2.2
          exact OpId.ext (by simp [ha4, ha5])
            (by simp only [GenericExec.stepOp_idx, ha4, ha5, GenericAction.proc_exTASSucc,
                  GenericAction.proc_exPQSome]; exact hc)
        exact hnowin ⟨t4, 1, by dsimp [t4]; omega, hr_eq.2 ▸ ha4, t5, hr_eq.2 ▸ ha5, hso45⟩
      -- Helper: every `Insert` entry in `maxPQLeakExec K` comes from Rule L2b at `(t, 0)`!
      have hL2b : ∀ {e : GenericExec.LinEntry (Fin 2) ℕ} {key : ℕ} {it : PQItem ℕ},
          e ∈ (maxPQLeakExec K).prefixBefore k → e.op = .insert key → e.item = some it →
          (∀ e' ∈ (maxPQLeakExec K).prefixBefore k, (∃ d, e'.op = .extract d) →
            e'.item ≠ some it) →
          ∃ t : Fin (maxPQLeakExec K).len, e.step = t.1 ∧ t.1 = k.1 ∧ k.2 = 1 := by
        intro e key it he_pref hop hit hnoex
        obtain ⟨he_lin, he_lt_b⟩ := List.mem_filter.mp he_pref
        have he_lt : linKeyLt e.key k := by
          exact (GenericExec.linKeyLtBool_eq_true _ _).mp he_lt_b
        obtain ⟨t, ht⟩ := (maxPQLeakExec K).mem_linearization_iff.mp he_lin
        rcases (maxPQLeakExec K).mem_emitAt_iff.mp ht with
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨p, it', tm, q, hwin, _, _, _, rfl⟩ | ⟨p, it', hmax, hnowin, rfl⟩
        · nomatch hop
        · nomatch hop
        · cases hit
          -- Paired winning `ExtractMin` is at `(t.1, 1)`. Since it is NOT in `prefixBefore k`,
          -- `¬ linKeyLt (t.1, 1) k`, while `linKeyLt (t.1, 0) k`! Hence `t.1 = k.1 ∧ k.2 = 1`!
          have hnot_ex : ¬ linKeyLt (t.1, 1) k := by
            intro hlt1
            let e_ex : GenericExec.LinEntry (Fin 2) ℕ :=
              ⟨(maxPQLeakExec K).stepOp t, .extract .min, .extractRet (some it.key), t.1, 1,
                some it⟩
            have hex_lin : e_ex ∈ (maxPQLeakExec K).linearization :=
              (maxPQLeakExec K).mem_linearization_iff.mpr ⟨t, (maxPQLeakExec K).mem_emitAt_iff.mpr
                (Or.inr (Or.inl ⟨p, .min, it, hwin, rfl⟩))⟩
            have hex_pref : e_ex ∈ (maxPQLeakExec K).prefixBefore k :=
              List.mem_filter.mpr ⟨hex_lin, by
                exact (GenericExec.linKeyLtBool_eq_true _ _).mpr hlt1⟩
            exact hnoex e_ex hex_pref ⟨.min, rfl⟩ rfl
          rcases he_lt with h1 | ⟨h1, h2⟩
          · exact absurd (Or.inl h1) hnot_ex
          · rw [GenericExec.LinEntry.key_fst] at h1; rw [GenericExec.LinEntry.key_snd] at h2
            refine ⟨t, rfl, h1, ?_⟩
            by_contra hne1
            apply hnot_ex
            right; exact ⟨h1, by omega⟩
        · exact (hno_L2a t p it' hmax hnowin).elim
      obtain ⟨tx, htx_step, htx_k, _⟩ := hL2b hex_pref hopx hitx hnoex_x
      obtain ⟨ty, hty_step, hty_k, _⟩ := hL2b hey_pref hopy hity hnoex_y
      -- Both `ex` and `ey` are L2b inserts at the SAME step `tx = ty = k.1`, hence equal!
      have hteq : tx = ty := Fin.ext (htx_k.trans hty_k.symm)
      subst hteq
      have hstep_eq : ex.step = ey.step := htx_step.trans hty_step.symm
      obtain ⟨ex_lin, _⟩ := List.mem_filter.mp hex_pref
      obtain ⟨ey_lin, _⟩ := List.mem_filter.mp hey_pref
      obtain ⟨tx', htx'⟩ := (maxPQLeakExec K).mem_linearization_iff.mp ex_lin
      obtain ⟨ty', hty'⟩ := (maxPQLeakExec K).mem_linearization_iff.mp ey_lin
      have htx'_eq : tx' = ty' := Fin.ext (by
        rw [← (maxPQLeakExec K).emitAt_step_eq htx', ← (maxPQLeakExec K).emitAt_step_eq hty']
        exact hstep_eq)
      subst htx'_eq
      rcases (maxPQLeakExec K).mem_emitAt_iff.mp htx' with
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨_, it₁, _, _, hwin₁, _, _, _, rfl⟩ | ⟨p₁, it₁, hmax₁, hnowin₁, rfl⟩
      · nomatch hopx
      · nomatch hopx
      · cases hitx
        rcases (maxPQLeakExec K).mem_emitAt_iff.mp hty' with
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, it₂, _, _, hwin₂, _, _, _, rfl⟩ | ⟨p₂, it₂, hmax₂, hnowin₂, rfl⟩
        · nomatch hopy
        · nomatch hopy
        · cases hity
          have := hwin₁.1.symm.trans hwin₂.1
          injection this
        · exact (hno_L2a tx' p₂ it₂ hmax₂ hnowin₂).elim
      · exact (hno_L2a tx' p₁ it₁ hmax₁ hnowin₁).elim
    · intro t
      calc (activeProcs ((maxPQLeakExec K).states t)).card
          ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
        _ = 2 := by decide
    · change ((leakState (10 * K)).pq .max).card = K
      rw [(leakState_base K).2.1, leakMaxSet_card]
  refine ⟨hK, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨hseq, hcont, hcard⟩ := hK (B + 1)
  have hle := hB (maxPQLeakExec (B + 1)) hseq hcont
    ⟨(maxPQLeakExec (B + 1)).len, Nat.lt_succ_self _⟩
  rw [GenericExec.finalState_eq_states_last] at hcard
  omega

end Papers.arxiv_2508_13399
