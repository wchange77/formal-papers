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

public import Papers.arxiv_2508_13399.GenericLinearizability
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Observations 1–2 & Uniqueness for Algorithm 1 (§3.1 of `arXiv:2508.13399`)

This module proves item/operation uniqueness and Observations 1 and 2 of `arXiv:2508.13399` (§3.1,
lines 481–505) for Algorithm 1 (`generic-alg`).

## Main results

* `Papers.arxiv_2508_13399.GenericExec.insert_entry_unique_item`,
  `Papers.arxiv_2508_13399.GenericExec.extract_entry_unique_item`,
  `Papers.arxiv_2508_13399.GenericExec.linearization_nodup_opId`: uniqueness of per-item and
  per-operation linearization points.
* `GenericExec.observation_assigned` (**Observation 1**): every completed operation in `exec` is
  assigned a linearization point.
* `GenericExec.observation_real_time` (**Observation 2**): every linearized operation's
  linearization point lies strictly inside its
  execution interval.
* `Papers.arxiv_2508_13399.GenericExec.prec_implies_linKeyLt`: real-time precedence strictly
  increases linearization timestamps.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

namespace GenericExec

variable {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}

/-! ### Item Identity & Current-Operation Consistency -/

/-- Every `insPQ` step on `it` is preceded by an `insAlloc` step allocating `(it.key, it.id)`
within the same operation. -/
theorem exists_insAlloc_of_insPQ (exec : GenericExec P Key wd dc)
    {t : Fin exec.len} {p : P} {e : End} {it : PQItem Key}
    (ha : exec.actions t = .insPQ p e it) :
    ∃ (t_alloc : Fin exec.len) (q : P), t_alloc.1 < t.1 ∧
      exec.actions t_alloc = .insAlloc q it.key it.id ∧
      exec.stepOp t_alloc = exec.stepOp t := by
  cases e
  · obtain ⟨ta, hlt, ha', hso⟩ := exec.exists_insAlloc_before_insMin ha
    exact ⟨ta, p, hlt, ha', hso⟩
  · obtain ⟨tm, hlt1, hmin, hso1⟩ := exec.exists_insMin_before_insMax ha
    obtain ⟨ta, hlt2, ha', hso2⟩ := exec.exists_insAlloc_before_insMin hmin
    exact ⟨ta, p, lt_trans hlt2 hlt1, ha', hso2.trans hso1⟩

/-- Every `exPQSome` step on `it` is preceded by an `insAlloc` step allocating `(it.key, it.id)`. -/
theorem exists_insAlloc_of_exPQSome (exec : GenericExec P Key wd dc)
    {t : Fin exec.len} {p : P} {e : End} {it : PQItem Key}
    (ha : exec.actions t = .exPQSome p e it) :
    ∃ (t_alloc : Fin exec.len) (q : P), t_alloc.1 < t.1 ∧
      exec.actions t_alloc = .insAlloc q it.key it.id := by
  have hmem := (step_exPQSome_spec (ha ▸ exec.valid t)).2.1
  obtain ⟨ts, ps, hslt, hs⟩ := exec.exists_insPQ_of_mem_pq hmem
  obtain ⟨ta, qa, halt, ha', _⟩ := exec.exists_insAlloc_of_insPQ hs
  exact ⟨ta, qa, lt_trans halt hslt, ha'⟩

/-- Every `exTASSucc` step on `it` is preceded by an `insAlloc` step allocating
`(it.key, it.id)`. -/
theorem exists_insAlloc_of_exTASSucc (exec : GenericExec P Key wd dc)
    {t : Fin exec.len} {p : P} {e : End} {it : PQItem Key}
    (ha : exec.actions t = .exTASSucc p e it) :
    ∃ (t_alloc : Fin exec.len) (q : P), t_alloc.1 < t.1 ∧
      exec.actions t_alloc = .insAlloc q it.key it.id := by
  obtain ⟨tex, hlt1, hex, _⟩ := exec.exists_exPQSome_before_exTASSucc ha
  obtain ⟨ta, qa, hlt2, ha'⟩ := exec.exists_insAlloc_of_exPQSome hex
  exact ⟨ta, qa, lt_trans hlt2 hlt1, ha'⟩

/-- Two items allocated with the same identifier `id` are equal. -/
theorem item_eq_of_insAlloc (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p₁ p₂ : P} {it₁ it₂ : PQItem Key}
    (h₁ : exec.actions t₁ = .insAlloc p₁ it₁.key it₁.id)
    (h₂ : exec.actions t₂ = .insAlloc p₂ it₂.key it₂.id)
    (hid : it₁.id = it₂.id) : it₁ = it₂ := by
  have ht := exec.insAlloc_unique h₁ (hid ▸ h₂)
  subst ht
  rw [h₁] at h₂
  injection h₂ with _ hkey _
  cases it₁; cases it₂
  simp only at hid hkey
  subst hid hkey; rfl

private theorem step_currentOp_stays {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {op : DEPQOp Key}
    (hcur : (s.threads p).currentOp = some op) (hcomp : s'.completed p = s.completed p) :
    (s'.threads p).currentOp = some op := by
  cases h with
  | ret q _ _ _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self] at hcomp
    · simpa only [Function.update_of_ne hpq] using hcur
  | invokeInsert q _ hph | invokeExtract q _ hph _ =>
    have hpq : p ≠ q := by rintro rfl; rw [hph] at hcur; simp at hcur
    simpa only [Function.update_of_ne hpq] using hcur
  | insAlloc q _ hph | insMin q _ hph | insMax q _ hph | exPQEmpty q _ hph _
  | exPQSome q _ _ hph _ _ | exTASFail q _ _ hph _ | exDelete q _ _ hph =>
    by_cases hpq : p = q
    · subst hpq; rw [hph] at hcur
      simpa [Function.update_self] using hcur
    · simpa only [Function.update_of_ne hpq] using hcur
  | exTASSucc q _ _ hph _ =>
    by_cases hpq : p = q
    · subst hpq; rw [hph] at hcur
      cases wd <;> simpa [Function.update_self] using hcur
    · simpa only [Function.update_of_ne hpq] using hcur

/-- While `completed p` does not change, `(threads p).currentOp` persists from `t₁` to `t₂`. -/
theorem currentOp_persists (exec : GenericExec P Key wd dc) {p : P} {op : DEPQOp Key}
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1)
    (hcur : ((exec.states t₁).threads p).currentOp = some op)
    (hcomp : (exec.states t₂).completed p = (exec.states t₁).completed p) :
    ((exec.states t₂).threads p).currentOp = some op := by
  rcases t₁ with ⟨i, hi⟩
  rcases t₂ with ⟨j, hj⟩
  dsimp only at hle hcur hcomp ⊢
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact hcur
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hcur
    · have hk : k < exec.len := Nat.lt_of_succ_lt_succ hj
      have h1 := exec.completed_mono p (t₁ := ⟨i, hi⟩) (t₂ := ⟨k, Nat.lt_succ_of_lt hk⟩)
        (Nat.le_of_lt_succ hlt)
      have h2 := exec.completed_mono p (t₁ := ⟨k, Nat.lt_succ_of_lt hk⟩) (t₂ := ⟨k + 1, hj⟩)
        (Nat.le_succ k)
      have hck : (exec.states ⟨k, Nat.lt_succ_of_lt hk⟩).completed p =
          (exec.states ⟨i, hi⟩).completed p := by omega
      have hck1 : (exec.states ⟨k + 1, hj⟩).completed p =
          (exec.states ⟨k, Nat.lt_succ_of_lt hk⟩).completed p := by omega
      exact step_currentOp_stays (exec.valid ⟨k, hk⟩)
        (ih (Nat.lt_succ_of_lt hk) (Nat.le_of_lt_succ hlt) hck) hck1

/-- Executing `.invoke p op` sets `(threads p).currentOp = some op`. -/
theorem step_invoke_currentOp {s s' : GenericState P Key} {p : P} {op : DEPQOp Key}
    (h : GenericStep wd dc s (.invoke p op) s') :
    (s'.threads p).currentOp = some op := by
  cases h <;> simp [Function.update_self]

private theorem step_left_insMin_is_insMax {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {it : PQItem Key}
    (heq : s.threads p = .insMin it) (hne : s'.threads p ≠ .insMin it) :
    s'.threads p = .insMax it := by
  cases h with
  | insMin q _ hph =>
    by_cases hpq : p = q
    · subst hpq; rw [heq] at hph; cases hph; simp [Function.update_self]
    · simp [Function.update_of_ne hpq, heq] at hne
  | invokeInsert q _ hph | invokeExtract q _ hph _ | insAlloc q _ hph | insMax q _ hph
  | exPQEmpty q _ hph _ | exPQSome q _ _ hph _ _ | exTASSucc q _ _ hph _ | exTASFail q _ _ hph _
  | exDelete q _ _ hph | ret q _ _ hph =>
    have hpq : p ≠ q := by rintro rfl; rw [heq] at hph; nomatch hph
    simp [Function.update_of_ne hpq, heq] at hne

private theorem step_left_insMax_postLoop {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {it : PQItem Key}
    (heq : s.threads p = .insMax it) (hne : s'.threads p ≠ .insMax it) :
    isPostLoop (s'.threads p) := by
  cases h with
  | insMax q _ _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self]
    · simp [Function.update_of_ne hpq, heq] at hne
  | invokeInsert q _ hph | invokeExtract q _ hph _ | insAlloc q _ hph | insMin q _ hph
  | exPQEmpty q _ hph _ | exPQSome q _ _ hph _ _ | exTASSucc q _ _ hph _ | exTASFail q _ _ hph _
  | exDelete q _ _ hph | ret q _ _ hph =>
    have hpq : p ≠ q := by rintro rfl; rw [heq] at hph; nomatch hph
    simp [Function.update_of_ne hpq, heq] at hne

private theorem insAlloc_unique_opId (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p₁ p₂ : P} {k₁ k₂ : Key} {id₁ id₂ : ℕ}
    (h₁ : exec.actions t₁ = .insAlloc p₁ k₁ id₁)
    (h₂ : exec.actions t₂ = .insAlloc p₂ k₂ id₂)
    (hso : exec.stepOp t₁ = exec.stepOp t₂) : t₁ = t₂ := by
  have hp : p₁ = p₂ := by
    have := congrArg OpId.proc hso
    simpa [h₁, h₂] using this
  subst hp
  have hc : (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).completed p₁ =
      (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).completed p₁ := by
    have := congrArg OpId.idx hso
    simpa [h₁, h₂] using this
  have haux : ∀ {a b : Fin exec.len} {ka kb : Key} {ida idb : ℕ},
      exec.actions a = .insAlloc p₁ ka ida → exec.actions b = .insAlloc p₁ kb idb →
      (exec.states ⟨a.1, Nat.lt_succ_of_lt a.2⟩).completed p₁ =
        (exec.states ⟨b.1, Nat.lt_succ_of_lt b.2⟩).completed p₁ → a.1 < b.1 → False := by
    intro a b ka kb ida idb ha hb hcab hlt
    have hspec_a := step_insAlloc_spec (ha ▸ exec.valid a)
    have hph_b := (step_insAlloc_spec (hb ▸ exec.valid b)).1
    obtain ⟨u, _, hu2, hnu, huu, _⟩ :=
      exists_first_true (fun v => (exec.states v).threads p₁ ≠ .insMin ⟨ida, ka⟩)
        (Nat.succ_le_of_lt hlt) (Nat.le_of_lt b.2) (not_not.mpr hspec_a.2.2.2.1)
        (by rw [hph_b]; exact nofun)
    have hleft_min := step_left_insMin_is_insMax (exec.valid u) (not_not.mp hnu) huu
    obtain ⟨v, _, hv2, hnv, hvv, _⟩ :=
      exists_first_true (fun w => (exec.states w).threads p₁ ≠ .insMax ⟨ida, ka⟩)
        (Nat.succ_le_of_lt hu2) (Nat.le_of_lt b.2) (not_not.mpr hleft_min)
        (by rw [hph_b]; exact nofun)
    have hpl_v1 := step_left_insMax_postLoop (exec.valid v) (not_not.mp hnv) hvv
    have hcomp_vb : (exec.states ⟨b.1, Nat.lt_succ_of_lt b.2⟩).completed p₁ =
        (exec.states ⟨v.1 + 1, Nat.succ_lt_succ v.2⟩).completed p₁ := by
      have h1 := exec.completed_mono p₁ (t₁ := ⟨a.1, Nat.lt_succ_of_lt a.2⟩)
        (t₂ := ⟨v.1 + 1, Nat.succ_lt_succ v.2⟩) (by dsimp only; omega)
      have h2 := exec.completed_mono p₁ (t₁ := ⟨v.1 + 1, Nat.succ_lt_succ v.2⟩)
        (t₂ := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hv2)
      omega
    have hpl_b := exec.postLoop_persists (t₁ := ⟨v.1 + 1, Nat.succ_lt_succ v.2⟩)
      (t₂ := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hv2) hpl_v1 hcomp_vb
    rw [hph_b] at hpl_b; exact hpl_b
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux h₁ h₂ hc hlt
  · exact haux h₂ h₁ hc.symm hgt

private theorem stepOp_invoke_unique (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p₁ p₂ : P} {op₁ op₂ : DEPQOp Key}
    (h₁ : exec.actions t₁ = .invoke p₁ op₁)
    (h₂ : exec.actions t₂ = .invoke p₂ op₂)
    (hso : exec.stepOp t₁ = exec.stepOp t₂) : t₁ = t₂ ∧ p₁ = p₂ ∧ op₁ = op₂ := by
  have hp : p₁ = p₂ := by
    have := congrArg OpId.proc hso
    simpa [h₁, h₂] using this
  subst hp
  have hpos₁ := (exec.step_event_pos t₁).1 p₁ op₁ h₁
  have hpos₂ := (exec.step_event_pos t₂).1 p₁ op₂ h₂
  rw [hso] at hpos₁
  have hlen : (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).history.length =
      (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).history.length :=
    Option.some.inj (hpos₁.symm.trans hpos₂)
  have ht : t₁ = t₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : (exec.states ⟨t₁.1 + 1, Nat.succ_lt_succ t₁.2⟩).history.length =
          (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).history.length + 1 := by
        rw [(step_invoke_spec (h₁ ▸ exec.valid t₁)).2.1, List.length_append, List.length_singleton]
      have h2 := exec.history_len_mono (t₁ := ⟨t₁.1 + 1, Nat.succ_lt_succ t₁.2⟩)
        (t₂ := ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩) (Nat.succ_le_of_lt hlt)
      omega
    · have h1 : (exec.states ⟨t₂.1 + 1, Nat.succ_lt_succ t₂.2⟩).history.length =
          (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).history.length + 1 := by
        rw [(step_invoke_spec (h₂ ▸ exec.valid t₂)).2.1, List.length_append, List.length_singleton]
      have h2 := exec.history_len_mono (t₁ := ⟨t₂.1 + 1, Nat.succ_lt_succ t₂.2⟩)
        (t₂ := ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩) (Nat.succ_le_of_lt hgt)
      omega
  subst ht
  rw [h₁] at h₂
  injection h₂ with _ hop
  exact ⟨rfl, rfl, hop⟩

private theorem invoke_before_noninvoke (exec : GenericExec P Key wd dc) {t : Fin exec.len}
    (op : DEPQOp Key)
    (hni : ∀ p o, exec.actions t ≠ .invoke p o)
    (hcur : ((exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).threads
      (exec.actions t).proc).currentOp = some op) :
    ∃ t_inv : Fin exec.len, t_inv.1 < t.1 ∧
      exec.stepOp t_inv = exec.stepOp t ∧
      exec.actions t_inv = .invoke (exec.stepOp t).proc op := by
  obtain ⟨t_inv, op', hle, hso, hact_inv, _⟩ := exec.exists_invoke_le t
  have hlt : t_inv.1 < t.1 := Nat.lt_of_le_of_ne hle fun heq => by
    have hfin : t_inv = t := Fin.ext heq
    subst hfin; exact hni _ _ hact_inv
  have hcur_inv := step_invoke_currentOp (hact_inv ▸ exec.valid t_inv)
  have hcomp_inv : (exec.states ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩).completed
      (exec.stepOp t).proc = (exec.stepOp t).idx := by
    have hc := (step_invoke_spec (hact_inv ▸ exec.valid t_inv)).2.2
    have hidx : (exec.states ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩).completed
        (exec.stepOp t).proc = (exec.stepOp t).idx := by
      have := congrArg OpId.idx hso
      simpa [hact_inv] using this
    exact hc.trans hidx
  have hcomp_t : (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).completed (exec.stepOp t).proc =
      (exec.states ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩).completed (exec.stepOp t).proc := by
    rw [hcomp_inv]; rfl
  have hcur_t := exec.currentOp_persists (t₁ := ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩)
    (t₂ := ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (Nat.succ_le_of_lt hlt) hcur_inv hcomp_t
  have hop : op' = op := Option.some.inj (hcur_t.symm.trans hcur)
  subst hop
  exact ⟨t_inv, hlt, hso, hact_inv⟩

/-- Every `LinEntry` in `exec.linearization` has a matching `invoke` step strictly before
`entry.step`. -/
theorem exists_invoke_lt_entry (exec : GenericExec P Key wd dc) {entry : LinEntry P Key}
    (hmem : entry ∈ exec.linearization) :
    ∃ t_inv : Fin exec.len, t_inv.1 < entry.step ∧
      exec.stepOp t_inv = entry.opId ∧
      exec.actions t_inv = .invoke entry.opId.proc entry.op := by
  obtain ⟨t, ht⟩ := exec.mem_linearization_iff.mp hmem
  rcases exec.mem_emitAt_iff.mp ht with
    ⟨p, e, hact, rfl⟩ | ⟨p, e, it, ⟨hact, _⟩, rfl⟩ |
    ⟨p, it, t_min, q, ⟨_, _⟩, _, hlt_min, hmin, rfl⟩ | ⟨p, it, hact, _, rfl⟩
  · have hph := (step_exPQEmpty_spec (hact ▸ exec.valid t)).1
    exact exec.invoke_before_noninvoke (.extract e) (fun _ _ h => by rw [hact] at h; nomatch h)
      (by simp [hact, hph])
  · have hph := (step_exPQSome_spec (hact ▸ exec.valid t)).1
    exact exec.invoke_before_noninvoke (.extract e) (fun _ _ h => by rw [hact] at h; nomatch h)
      (by simp [hact, hph])
  · have hph := (step_insMin_spec (hmin ▸ exec.valid t_min)).1
    obtain ⟨t_inv, hlt_inv, hso, hact_inv⟩ :=
      exec.invoke_before_noninvoke (t := t_min) (.insert it.key)
        (fun _ _ h => by rw [hmin] at h; nomatch h)
        (by simp [hmin, hph])
    exact ⟨t_inv, lt_trans hlt_inv hlt_min, hso, hact_inv⟩
  · have hph := (step_insMax_spec (hact ▸ exec.valid t)).1
    exact exec.invoke_before_noninvoke (.insert it.key) (fun _ _ h => by rw [hact] at h; nomatch h)
      (by simp [hact, hph])

/-- Every `LinEntry` in `exec.linearization` satisfies `entry.step < t_ret.1` for any matching
return step `t_ret` of `entry.opId`, and `entry.res = resp`. -/
theorem entry_step_lt_ret (exec : GenericExec P Key wd dc) {entry : LinEntry P Key}
    (hmem : entry ∈ exec.linearization)
    {t_ret : Fin exec.len} {p : P} {resp : DEPQResp Key}
    (hret : exec.actions t_ret = .ret p resp)
    (hso : exec.stepOp t_ret = entry.opId) :
    entry.step < t_ret.1 ∧ entry.res = resp := by
  obtain ⟨t, ht⟩ := exec.mem_linearization_iff.mp hmem
  have hcomp_ret : (exec.states ⟨t_ret.1, Nat.lt_succ_of_lt t_ret.2⟩).completed p =
      entry.opId.idx := by
    have := congrArg OpId.idx hso
    simpa [hret] using this
  have hlt_of_comp : ∀ s : Fin exec.len, (exec.actions s).proc = p →
      (exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).completed p = entry.opId.idx →
      exec.actions s ≠ .ret p resp → s.1 < t_ret.1 := by
    intro s hsp hsc hne
    by_contra hge
    push Not at hge
    rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · have hs : t_ret = s := Fin.ext heq
      subst hs; exact hne hret
    · obtain ⟨_, _, _, hc_ret, _⟩ := step_ret_spec (hret ▸ exec.valid t_ret)
      have hmono := exec.completed_mono p (t₁ := ⟨t_ret.1 + 1, Nat.succ_lt_succ t_ret.2⟩)
        (t₂ := ⟨s.1, Nat.lt_succ_of_lt s.2⟩) (Nat.succ_le_of_lt hgt)
      omega
  obtain ⟨t_inv_e, _, hso_e, hact_e⟩ := exec.exists_invoke_lt_entry hmem
  rcases exec.mem_emitAt_iff.mp ht with
    ⟨p', e, hact, rfl⟩ | ⟨p', e, it, ⟨hact, t_tas, htas, hso_tas⟩, rfl⟩ |
    ⟨p', it, t_min, q, ⟨_, _, _, _⟩, hno_max, _, hmin, rfl⟩ | ⟨p', it, hact, _, rfl⟩
  · -- L1 empty
    dsimp only at hcomp_ret ⊢
    have hp' : p' = p := by
      have := congrArg OpId.proc hso
      simpa [hret, hact] using this.symm
    subst p'
    have hlt : t.1 < t_ret.1 := hlt_of_comp t (by simp [hact])
      (by simp [hact]) (by rw [hact]; exact nofun)
    refine ⟨hlt, ?_⟩
    obtain ⟨_, s, _, hso_c, hcause⟩ := exec.exists_returning_cause hret
    have hpl : isPostLoop ((exec.states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩).threads p) := by
      rw [(step_exPQEmpty_spec (hact ▸ exec.valid t)).2.2.1]; trivial
    rcases hcause with ⟨it', _, _, hs⟩ | ⟨_, _, hresp', _⟩ | ⟨e', it', _, _, hs⟩
    · exfalso
      obtain ⟨_, _, hso_s, hact_s⟩ := exec.invoke_before_noninvoke (t := s) (.insert it'.key)
        (fun _ _ h => by rw [hs] at h; nomatch h)
        (by simp [hs, (step_insMax_spec (hs ▸ exec.valid s)).1])
      have h_eq := (exec.stepOp_invoke_unique hact_s hact_e
        (hso_s.trans (hso_c.trans (hso.trans hso_e.symm)))).2.2
      nomatch h_eq
    · exact hresp'.symm
    · exfalso
      have htas_c : ∃ t_tas', exec.actions t_tas' = .exTASSucc p e' it' ∧
          exec.stepOp t_tas' = exec.stepOp t := by
        rcases hs with hs' | hs'
        · exact ⟨s, hs', hso_c.trans hso⟩
        · obtain ⟨tt, _, htt, hsot⟩ := exec.exists_exTASSucc_before_exDelete hs'
          exact ⟨tt, htt, hsot.trans (hso_c.trans hso)⟩
      obtain ⟨tt, htt, hsott⟩ := htas_c
      rcases Nat.lt_trichotomy t.1 tt.1 with h1 | h2 | h3
      · have hcomp_eq : (exec.states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩).completed p =
            (exec.states ⟨tt.1, Nat.lt_succ_of_lt tt.2⟩).completed p := by
          have hc1 := (step_exPQEmpty_spec (hact ▸ exec.valid t)).2.2.2
          exact hc1.trans (by simpa [htt, hact] using (congrArg OpId.idx hsott).symm)
        exact (exec.no_extract_step_after_postLoop hpl hcomp_eq h1).2.2 e' it' htt
      · have : t = tt := Fin.ext h2
        subst this; rw [hact] at htt; nomatch htt
      · have hpl_tt : isPostLoop ((exec.states ⟨tt.1 + 1, Nat.succ_lt_succ tt.2⟩).threads p) := by
          rw [(step_exTASSucc_spec (htt ▸ exec.valid tt)).2.2.2.1]; cases wd <;> trivial
        have hcomp_eq : (exec.states ⟨tt.1 + 1, Nat.succ_lt_succ tt.2⟩).completed p =
            (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).completed p := by
          have hc1 := (step_exTASSucc_spec (htt ▸ exec.valid tt)).2.2.2.2
          exact hc1.trans (by simpa [htt, hact] using congrArg OpId.idx hsott)
        exact (exec.no_extract_step_after_postLoop hpl_tt hcomp_eq h3).1 e hact
  · -- L1 non-empty
    dsimp only at hcomp_ret ⊢
    have hp' : p' = p := by
      have := congrArg OpId.proc hso
      simpa [hret, hact] using this.symm
    subst p'
    have hlt : t.1 < t_ret.1 := hlt_of_comp t (by simp [hact])
      (by simp [hact]) (by rw [hact]; exact nofun)
    refine ⟨hlt, ?_⟩
    obtain ⟨_, s, _, hso_c, hcause⟩ := exec.exists_returning_cause hret
    have hpl_tas :
        isPostLoop ((exec.states ⟨t_tas.1 + 1, Nat.succ_lt_succ t_tas.2⟩).threads p) := by
      rw [(step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.2.2.1]; cases wd <;> trivial
    rcases hcause with ⟨it', _, _, hs⟩ | ⟨e', _, _, hs⟩ | ⟨e', it', _, hresp', hs⟩
    · exfalso
      obtain ⟨_, _, hso_s, hact_s⟩ := exec.invoke_before_noninvoke (t := s) (.insert it'.key)
        (fun _ _ h => by rw [hs] at h; nomatch h)
        (by simp [hs, (step_insMax_spec (hs ▸ exec.valid s)).1])
      have h_eq := (exec.stepOp_invoke_unique hact_s hact_e
        (hso_s.trans (hso_c.trans (hso.trans hso_e.symm)))).2.2
      nomatch h_eq
    · exfalso
      rcases Nat.lt_trichotomy t_tas.1 s.1 with h1 | h2 | h3
      · have hcomp_eq : (exec.states ⟨t_tas.1 + 1, Nat.succ_lt_succ t_tas.2⟩).completed p =
            (exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).completed p := by
          have hc1 := (step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.2.2.2
          exact hc1.trans (by
            simpa [htas, hs] using
              congrArg OpId.idx (hso_tas.trans (hso.symm.trans hso_c.symm)))
        exact (exec.no_extract_step_after_postLoop hpl_tas hcomp_eq h1).1 e' hs
      · have : t_tas = s := Fin.ext h2; subst this; rw [htas] at hs; nomatch hs
      · have hpl_s : isPostLoop ((exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).threads p) := by
          rw [(step_exPQEmpty_spec (hs ▸ exec.valid s)).2.2.1]; trivial
        have hcomp_eq : (exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).completed p =
            (exec.states ⟨t_tas.1, Nat.lt_succ_of_lt t_tas.2⟩).completed p := by
          have hc1 := (step_exPQEmpty_spec (hs ▸ exec.valid s)).2.2.2
          exact hc1.trans (by
            simpa [htas, hs] using
              congrArg OpId.idx (hso_c.trans (hso.trans hso_tas.symm)))
        exact (exec.no_extract_step_after_postLoop hpl_s hcomp_eq h3).2.2 e it htas
    · have htas' : ∃ t_tas', exec.actions t_tas' = .exTASSucc p e' it' ∧
          exec.stepOp t_tas' = exec.stepOp t_tas := by
        rcases hs with hs' | hs'
        · exact ⟨s, hs', hso_c.trans (hso.trans hso_tas.symm)⟩
        · obtain ⟨tt, _, htt, hsot⟩ := exec.exists_exTASSucc_before_exDelete hs'
          exact ⟨tt, htt, hsot.trans (hso_c.trans (hso.trans hso_tas.symm))⟩
      obtain ⟨tt, htt, hsott⟩ := htas'
      have hteq : t_tas = tt := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
        · have hcomp_eq : (exec.states ⟨t_tas.1 + 1, Nat.succ_lt_succ t_tas.2⟩).completed p =
              (exec.states ⟨tt.1, Nat.lt_succ_of_lt tt.2⟩).completed p := by
            have hc1 := (step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.2.2.2
            exact hc1.trans (by simpa [htas, htt] using congrArg OpId.idx hsott.symm)
          exact (exec.no_extract_step_after_postLoop hpl_tas hcomp_eq h1).2.2 e' it' htt
        · have hpl_tt : isPostLoop ((exec.states ⟨tt.1 + 1, Nat.succ_lt_succ tt.2⟩).threads p) := by
            rw [(step_exTASSucc_spec (htt ▸ exec.valid tt)).2.2.2.1]; cases wd <;> trivial
          have hcomp_eq : (exec.states ⟨tt.1 + 1, Nat.succ_lt_succ tt.2⟩).completed p =
              (exec.states ⟨t_tas.1, Nat.lt_succ_of_lt t_tas.2⟩).completed p := by
            have hc1 := (step_exTASSucc_spec (htt ▸ exec.valid tt)).2.2.2.2
            exact hc1.trans (by simpa [htas, htt] using congrArg OpId.idx hsott)
          exact (exec.no_extract_step_after_postLoop hpl_tt hcomp_eq h2).2.2 e it htas
      subst hteq
      rw [htas] at htt
      injection htt with _ _ hit_eq
      subst hit_eq
      exact hresp'.symm
  · -- L2b: Insert paired with winning ExtractMin at step `t`.
    dsimp only at hcomp_ret ⊢
    obtain ⟨_, s, hs_lt, hso_c, hcause⟩ := exec.exists_returning_cause hret
    rcases hcause with ⟨it', _, hresp', hs⟩ | ⟨e', _, _, hs⟩ | ⟨e', it', _, _, hs⟩
    · obtain ⟨ta1, _, ha1, hso1⟩ := exec.exists_insAlloc_before_insMin hmin
      obtain ⟨ta2, _, _, ha2, hso2⟩ := exec.exists_insAlloc_of_insPQ hs
      have hta_eq : ta1 = ta2 :=
        exec.insAlloc_unique_opId ha1 ha2 (hso1.trans (hso.symm.trans (hso_c.symm.trans hso2.symm)))
      subst hta_eq
      rw [ha1] at ha2
      injection ha2 with _ hkey hid
      have hit_eq : it = it' := by cases it; cases it'; simp only at hkey hid; subst hkey hid; rfl
      subst hit_eq
      refine ⟨?_, hresp'.symm⟩
      by_contra hge
      push Not at hge
      exact hno_max ⟨s, p, lt_of_lt_of_le hs_lt hge, hs⟩
    · exfalso
      obtain ⟨_, _, hso_s, hact_s⟩ := exec.invoke_before_noninvoke (t := s) (.extract e')
        (fun _ _ h => by rw [hs] at h; nomatch h)
        (by simp [hs, (step_exPQEmpty_spec (hs ▸ exec.valid s)).1])
      have h_eq := (exec.stepOp_invoke_unique hact_s hact_e
        (hso_s.trans (hso_c.trans (hso.trans hso_e.symm)))).2.2
      nomatch h_eq
    · exfalso
      have hcur_s : ((exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).threads
          (exec.actions s).proc).currentOp = some (.extract e') := by
        rcases hs with hs' | hs'
        · simp [hs', (step_exTASSucc_spec (hs' ▸ exec.valid s)).1]
        · simp [hs', (step_exDelete_spec (hs' ▸ exec.valid s)).1]
      obtain ⟨_, _, hso_s, hact_s⟩ := exec.invoke_before_noninvoke (t := s) (.extract e')
        (fun _ _ h => by rcases hs with hs' | hs' <;> (rw [hs'] at h; nomatch h)) hcur_s
      have h_eq := (exec.stepOp_invoke_unique hact_s hact_e
        (hso_s.trans (hso_c.trans (hso.trans hso_e.symm)))).2.2
      nomatch h_eq
  · -- L2a: Insert at `MaxPQ.Insert`.
    dsimp only at hcomp_ret ⊢
    have hp' : p' = p := by
      have := congrArg OpId.proc hso
      simpa [hret, hact] using this.symm
    subst p'
    have hlt : t.1 < t_ret.1 := hlt_of_comp t (by simp [hact])
      (by simp [hact]) (by rw [hact]; exact nofun)
    refine ⟨hlt, ?_⟩
    obtain ⟨_, s, _, hso_c, hcause⟩ := exec.exists_returning_cause hret
    rcases hcause with ⟨_, _, hresp', _⟩ | ⟨e', _, _, hs⟩ | ⟨e', it', _, _, hs⟩
    · exact hresp'.symm
    · exfalso
      obtain ⟨_, _, hso_s, hact_s⟩ := exec.invoke_before_noninvoke (t := s) (.extract e')
        (fun _ _ h => by rw [hs] at h; nomatch h)
        (by simp [hs, (step_exPQEmpty_spec (hs ▸ exec.valid s)).1])
      have h_eq := (exec.stepOp_invoke_unique hact_s hact_e
        (hso_s.trans (hso_c.trans (hso.trans hso_e.symm)))).2.2
      nomatch h_eq
    · exfalso
      have hcur_s : ((exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).threads
          (exec.actions s).proc).currentOp = some (.extract e') := by
        rcases hs with hs' | hs'
        · simp [hs', (step_exTASSucc_spec (hs' ▸ exec.valid s)).1]
        · simp [hs', (step_exDelete_spec (hs' ▸ exec.valid s)).1]
      obtain ⟨_, _, hso_s, hact_s⟩ := exec.invoke_before_noninvoke (t := s) (.extract e')
        (fun _ _ h => by rcases hs with hs' | hs' <;> (rw [hs'] at h; nomatch h)) hcur_s
      have h_eq := (exec.stepOp_invoke_unique hact_s hact_e
        (hso_s.trans (hso_c.trans (hso.trans hso_e.symm)))).2.2
      nomatch h_eq

/-! ### Uniqueness of Linearized Operations & Items -/

/-- Each item `it` is inserted by at most one `Insert` entry in `exec.linearization`. -/
theorem insert_entry_unique_item (exec : GenericExec P Key wd dc)
    {e₁ e₂ : LinEntry P Key} (h₁ : e₁ ∈ exec.linearization) (h₂ : e₂ ∈ exec.linearization)
    {k₁ k₂ : Key} (hop₁ : e₁.op = .insert k₁) (hop₂ : e₂.op = .insert k₂)
    {it₁ it₂ : PQItem Key} (hi₁ : e₁.item = some it₁) (hi₂ : e₂.item = some it₂)
    (hid : it₁.id = it₂.id) : e₁ = e₂ := by
  obtain ⟨t₁, ht₁⟩ := exec.mem_linearization_iff.mp h₁
  obtain ⟨t₂, ht₂⟩ := exec.mem_linearization_iff.mp h₂
  rcases exec.mem_emitAt_iff.mp ht₁ with
    ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨p₁, x₁, tm₁, q₁, hwin₁, hnomax₁, _, hmin₁, rfl⟩ | ⟨p₁, x₁, hmax₁, hnowin₁, rfl⟩
  · nomatch hop₁
  · nomatch hop₁
  · cases hi₁
    rcases exec.mem_emitAt_iff.mp ht₂ with
      ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨p₂, x₂, tm₂, q₂, hwin₂, _, _, hmin₂, rfl⟩ | ⟨p₂, x₂, hmax₂, hnowin₂, rfl⟩
    · nomatch hop₂
    · nomatch hop₂
    · cases hi₂
      have ht : t₁ = t₂ := exec.exPQSome_unique_id hwin₁.1 hwin₂.1 hid
      subst ht
      have hact_eq := hwin₁.1.symm.trans hwin₂.1
      injection hact_eq with _ _ hx
      subst hx
      have htm : tm₁ = tm₂ := exec.insPQ_unique_id hmin₁ hmin₂ rfl
      subst htm; rfl
    · cases hi₂
      obtain ⟨ta₁, qa₁, _, ha₁, _⟩ := exec.exists_insAlloc_of_insPQ hmin₁
      obtain ⟨ta₂, qa₂, _, ha₂, _⟩ := exec.exists_insAlloc_of_insPQ hmax₂
      have hx : it₁ = it₂ := exec.item_eq_of_insAlloc ha₁ ha₂ hid
      subst hx
      rcases Nat.lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
      · exact absurd ⟨t₁, p₁, hlt, hwin₁⟩ hnowin₂
      · have : t₁ = t₂ := Fin.ext heq
        subst this; rw [hwin₁.1] at hmax₂; nomatch hmax₂
      · exact absurd ⟨t₂, p₂, hgt, hmax₂⟩ hnomax₁
  · cases hi₁
    rcases exec.mem_emitAt_iff.mp ht₂ with
      ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨p₂, x₂, tm₂, q₂, hwin₂, hnomax₂, _, hmin₂, rfl⟩ | ⟨p₂, x₂, hmax₂, _, rfl⟩
    · nomatch hop₂
    · nomatch hop₂
    · cases hi₂
      obtain ⟨ta₁, qa₁, _, ha₁, _⟩ := exec.exists_insAlloc_of_insPQ hmax₁
      obtain ⟨ta₂, qa₂, _, ha₂, _⟩ := exec.exists_insAlloc_of_insPQ hmin₂
      have hx : it₁ = it₂ := exec.item_eq_of_insAlloc ha₁ ha₂ hid
      subst hx
      rcases Nat.lt_trichotomy t₂.1 t₁.1 with hlt | heq | hgt
      · exact absurd ⟨t₂, p₂, hlt, hwin₂⟩ hnowin₁
      · have : t₂ = t₁ := Fin.ext heq
        subst this; rw [hwin₂.1] at hmax₁; nomatch hmax₁
      · exact absurd ⟨t₁, p₁, hgt, hmax₁⟩ hnomax₂
    · cases hi₂
      have ht : t₁ = t₂ := exec.insPQ_unique_id hmax₁ hmax₂ hid
      subst ht
      rw [hmax₁] at hmax₂
      injection hmax₂ with _ _ hx
      subst hx; rfl

/-- Each item `it` is extracted by at most one `Extract` entry in `exec.linearization`. -/
theorem extract_entry_unique_item (exec : GenericExec P Key wd dc)
    {e₁ e₂ : LinEntry P Key} (h₁ : e₁ ∈ exec.linearization) (h₂ : e₂ ∈ exec.linearization)
    {d₁ d₂ : End} (hop₁ : e₁.op = .extract d₁) (hop₂ : e₂.op = .extract d₂)
    {it₁ it₂ : PQItem Key} (hi₁ : e₁.item = some it₁) (hi₂ : e₂.item = some it₂)
    (hid : it₁.id = it₂.id) : e₁ = e₂ := by
  obtain ⟨t₁, ht₁⟩ := exec.mem_linearization_iff.mp h₁
  obtain ⟨t₂, ht₂⟩ := exec.mem_linearization_iff.mp h₂
  rcases exec.mem_emitAt_iff.mp ht₁ with
    ⟨_, _, _, rfl⟩ | ⟨p₁, d₁', x₁, ⟨hact₁, tt₁, htt₁, _⟩, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · nomatch hi₁
  · cases hi₁
    rcases exec.mem_emitAt_iff.mp ht₂ with
      ⟨_, _, _, rfl⟩ | ⟨p₂, d₂', x₂, ⟨hact₂, tt₂, htt₂, _⟩, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · nomatch hi₂
    · cases hi₂
      have htt : tt₁ = tt₂ := exec.exTASSucc_unique htt₁ htt₂ hid
      subst htt
      rw [htt₁] at htt₂
      injection htt₂ with hp hd hx
      subst hp hd hx
      have ht : t₁ = t₂ := exec.exPQSome_unique_id hact₁ hact₂ rfl
      subst ht; rfl
    · nomatch hop₂
    · nomatch hop₂
  · nomatch hop₁
  · nomatch hop₁

/-- Every operation identifier `OpId P` appears at most once in `exec.linearization`. -/
theorem linearization_nodup_opId (exec : GenericExec P Key wd dc) :
    (exec.linearization.map LinEntry.opId).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  set e₁ := exec.linearization[i]'hi
  set e₂ := exec.linearization[j]'hj
  have hmem₁ : e₁ ∈ exec.linearization := List.getElem_mem hi
  have hmem₂ : e₂ ∈ exec.linearization := List.getElem_mem hj
  have hentry_eq : e₁ = e₂ := by
    obtain ⟨ti₁, _, hso₁, hact_i₁⟩ := exec.exists_invoke_lt_entry hmem₁
    obtain ⟨ti₂, _, hso₂, hact_i₂⟩ := exec.exists_invoke_lt_entry hmem₂
    have hop_eq : e₁.op = e₂.op :=
      (exec.stepOp_invoke_unique hact_i₁ hact_i₂ (hso₁.trans (heq.trans hso₂.symm))).2.2
    obtain ⟨t₁, ht₁⟩ := exec.mem_linearization_iff.mp hmem₁
    obtain ⟨t₂, ht₂⟩ := exec.mem_linearization_iff.mp hmem₂
    rcases exec.mem_emitAt_iff.mp ht₁ with
      ⟨p₁, d₁, hact₁, he₁⟩ | ⟨p₁, d₁, it₁, ⟨hact₁, tt₁, htt₁, hsot₁⟩, he₁⟩ |
      ⟨p₁, it₁, tm₁, q₁, _, _, _, hmin₁, he₁⟩ | ⟨p₁, it₁, hmax₁, _, he₁⟩
    · have hpl₁ : isPostLoop ((exec.states ⟨t₁.1 + 1, Nat.succ_lt_succ t₁.2⟩).threads p₁) := by
        rw [(step_exPQEmpty_spec (hact₁ ▸ exec.valid t₁)).2.2.1]; trivial
      rcases exec.mem_emitAt_iff.mp ht₂ with
        ⟨p₂, d₂, hact₂, he₂⟩ | ⟨p₂, d₂, it₂, ⟨_, tt₂, htt₂, hsot₂⟩, he₂⟩ |
        ⟨_, _, _, _, _, _, _, _, he₂⟩ | ⟨_, _, _, _, he₂⟩
      · have hso_t : exec.stepOp t₁ = exec.stepOp t₂ := by rw [he₁, he₂] at heq; exact heq
        have hp : p₁ = p₂ := by
          have := congrArg OpId.proc hso_t
          simpa [hact₁, hact₂] using this
        subst hp
        have hc : (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).completed p₁ =
            (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).completed p₁ := by
          have := congrArg OpId.idx hso_t
          simpa [hact₁, hact₂] using this
        have ht : t₁ = t₂ := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact (exec.no_extract_step_after_postLoop hpl₁
              ((step_exPQEmpty_spec (hact₁ ▸ exec.valid t₁)).2.2.2.trans hc) hlt).1 d₂ hact₂
          · have hpl₂ : isPostLoop
                ((exec.states ⟨t₂.1 + 1, Nat.succ_lt_succ t₂.2⟩).threads p₁) := by
              rw [(step_exPQEmpty_spec (hact₂ ▸ exec.valid t₂)).2.2.1]; trivial
            exact (exec.no_extract_step_after_postLoop hpl₂
              ((step_exPQEmpty_spec (hact₂ ▸ exec.valid t₂)).2.2.2.trans hc.symm) hgt).1 d₁ hact₁
        subst ht; rw [hact₁] at hact₂; injection hact₂ with _ hd; subst hd; rw [he₁, he₂]
      · exfalso
        have hso_t : exec.stepOp t₁ = exec.stepOp tt₂ := by
          rw [he₁, he₂] at heq; exact heq.trans hsot₂.symm
        have hp : p₁ = p₂ := by
          have := congrArg OpId.proc hso_t
          simpa [hact₁, htt₂] using this
        subst hp
        have hc : (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).completed p₁ =
            (exec.states ⟨tt₂.1, Nat.lt_succ_of_lt tt₂.2⟩).completed p₁ := by
          have := congrArg OpId.idx hso_t
          simpa [hact₁, htt₂] using this
        rcases Nat.lt_trichotomy t₁.1 tt₂.1 with hlt | heqt | hgt
        · exact (exec.no_extract_step_after_postLoop hpl₁
            ((step_exPQEmpty_spec (hact₁ ▸ exec.valid t₁)).2.2.2.trans hc) hlt).2.2 d₂ it₂ htt₂
        · have : t₁ = tt₂ := Fin.ext heqt; subst this; rw [hact₁] at htt₂; nomatch htt₂
        · have hpl₂ : isPostLoop
              ((exec.states ⟨tt₂.1 + 1, Nat.succ_lt_succ tt₂.2⟩).threads p₁) := by
            rw [(step_exTASSucc_spec (htt₂ ▸ exec.valid tt₂)).2.2.2.1]; cases wd <;> trivial
          exact (exec.no_extract_step_after_postLoop hpl₂
            ((step_exTASSucc_spec (htt₂ ▸ exec.valid tt₂)).2.2.2.2.trans hc.symm) hgt).1 d₁ hact₁
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
    · have hpl₁ : isPostLoop ((exec.states ⟨tt₁.1 + 1, Nat.succ_lt_succ tt₁.2⟩).threads p₁) := by
        rw [(step_exTASSucc_spec (htt₁ ▸ exec.valid tt₁)).2.2.2.1]; cases wd <;> trivial
      rcases exec.mem_emitAt_iff.mp ht₂ with
        ⟨p₂, d₂, hact₂, he₂⟩ | ⟨p₂, d₂, it₂, ⟨hact₂, tt₂, htt₂, hsot₂⟩, he₂⟩ |
        ⟨_, _, _, _, _, _, _, _, he₂⟩ | ⟨_, _, _, _, he₂⟩
      · exfalso
        have hso_t : exec.stepOp tt₁ = exec.stepOp t₂ := by
          rw [he₁, he₂] at heq; exact hsot₁.trans heq
        have hp : p₁ = p₂ := by
          have := congrArg OpId.proc hso_t
          simpa [htt₁, hact₂] using this
        subst hp
        have hc : (exec.states ⟨tt₁.1, Nat.lt_succ_of_lt tt₁.2⟩).completed p₁ =
            (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).completed p₁ := by
          have := congrArg OpId.idx hso_t
          simpa [htt₁, hact₂] using this
        rcases Nat.lt_trichotomy tt₁.1 t₂.1 with hlt | heqt | hgt
        · exact (exec.no_extract_step_after_postLoop hpl₁
            ((step_exTASSucc_spec (htt₁ ▸ exec.valid tt₁)).2.2.2.2.trans hc) hlt).1 d₂ hact₂
        · have : tt₁ = t₂ := Fin.ext heqt; subst this; rw [htt₁] at hact₂; nomatch hact₂
        · have hpl₂ : isPostLoop
              ((exec.states ⟨t₂.1 + 1, Nat.succ_lt_succ t₂.2⟩).threads p₁) := by
            rw [(step_exPQEmpty_spec (hact₂ ▸ exec.valid t₂)).2.2.1]; trivial
          exact (exec.no_extract_step_after_postLoop hpl₂
            ((step_exPQEmpty_spec (hact₂ ▸ exec.valid t₂)).2.2.2.trans hc.symm) hgt).2.2 d₁ it₁ htt₁
      · have hso_t : exec.stepOp tt₁ = exec.stepOp tt₂ := by
          rw [he₁, he₂] at heq; exact hsot₁.trans (heq.trans hsot₂.symm)
        have hp : p₁ = p₂ := by
          have := congrArg OpId.proc hso_t
          simpa [htt₁, htt₂] using this
        subst hp
        have hc : (exec.states ⟨tt₁.1, Nat.lt_succ_of_lt tt₁.2⟩).completed p₁ =
            (exec.states ⟨tt₂.1, Nat.lt_succ_of_lt tt₂.2⟩).completed p₁ := by
          have := congrArg OpId.idx hso_t
          simpa [htt₁, htt₂] using this
        have htt : tt₁ = tt₂ := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact (exec.no_extract_step_after_postLoop hpl₁
              ((step_exTASSucc_spec (htt₁ ▸ exec.valid tt₁)).2.2.2.2.trans hc) hlt).2.2 d₂ it₂ htt₂
          · have hpl₂ : isPostLoop
                ((exec.states ⟨tt₂.1 + 1, Nat.succ_lt_succ tt₂.2⟩).threads p₁) := by
              rw [(step_exTASSucc_spec (htt₂ ▸ exec.valid tt₂)).2.2.2.1]; cases wd <;> trivial
            exact (exec.no_extract_step_after_postLoop hpl₂
              ((step_exTASSucc_spec (htt₂ ▸ exec.valid tt₂)).2.2.2.2.trans hc.symm) hgt).2.2
                d₁ it₁ htt₁
        subst htt
        rw [htt₁] at htt₂
        injection htt₂ with _ hd hit
        subst hd hit
        have ht : t₁ = t₂ := exec.exPQSome_unique_id hact₁ hact₂ rfl
        subst ht; rw [he₁, he₂]
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
    · obtain ⟨ta₁, qa₁, _, ha₁, hso_a₁⟩ := exec.exists_insAlloc_of_insPQ hmin₁
      rcases exec.mem_emitAt_iff.mp ht₂ with
        ⟨_, _, _, he₂⟩ | ⟨_, _, _, _, he₂⟩ |
        ⟨p₂, it₂, tm₂, q₂, _, _, _, hmin₂, he₂⟩ | ⟨p₂, it₂, hmax₂, _, he₂⟩
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
      · obtain ⟨ta₂, qa₂, _, ha₂, hso_a₂⟩ := exec.exists_insAlloc_of_insPQ hmin₂
        have hso_m : exec.stepOp tm₁ = exec.stepOp tm₂ := by rw [he₁, he₂] at heq; exact heq
        have hta : ta₁ = ta₂ :=
          exec.insAlloc_unique_opId ha₁ ha₂ (hso_a₁.trans (hso_m.trans hso_a₂.symm))
        subst hta; rw [ha₁] at ha₂; injection ha₂ with _ _ hid
        exact exec.insert_entry_unique_item hmem₁ hmem₂ (by rw [he₁]) (by rw [he₂])
          (by rw [he₁]) (by rw [he₂]) hid
      · obtain ⟨ta₂, qa₂, _, ha₂, hso_a₂⟩ := exec.exists_insAlloc_of_insPQ hmax₂
        have hso_m : exec.stepOp tm₁ = exec.stepOp t₂ := by rw [he₁, he₂] at heq; exact heq
        have hta : ta₁ = ta₂ :=
          exec.insAlloc_unique_opId ha₁ ha₂ (hso_a₁.trans (hso_m.trans hso_a₂.symm))
        subst hta; rw [ha₁] at ha₂; injection ha₂ with _ _ hid
        exact exec.insert_entry_unique_item hmem₁ hmem₂ (by rw [he₁]) (by rw [he₂])
          (by rw [he₁]) (by rw [he₂]) hid
    · obtain ⟨ta₁, qa₁, _, ha₁, hso_a₁⟩ := exec.exists_insAlloc_of_insPQ hmax₁
      rcases exec.mem_emitAt_iff.mp ht₂ with
        ⟨_, _, _, he₂⟩ | ⟨_, _, _, _, he₂⟩ |
        ⟨p₂, it₂, tm₂, q₂, _, _, _, hmin₂, he₂⟩ | ⟨p₂, it₂, hmax₂, _, he₂⟩
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
      · rw [he₁, he₂] at hop_eq; nomatch hop_eq
      · obtain ⟨ta₂, qa₂, _, ha₂, hso_a₂⟩ := exec.exists_insAlloc_of_insPQ hmin₂
        have hso_m : exec.stepOp t₁ = exec.stepOp tm₂ := by rw [he₁, he₂] at heq; exact heq
        have hta : ta₁ = ta₂ :=
          exec.insAlloc_unique_opId ha₁ ha₂ (hso_a₁.trans (hso_m.trans hso_a₂.symm))
        subst hta; rw [ha₁] at ha₂; injection ha₂ with _ _ hid
        exact exec.insert_entry_unique_item hmem₁ hmem₂ (by rw [he₁]) (by rw [he₂])
          (by rw [he₁]) (by rw [he₂]) hid
      · obtain ⟨ta₂, qa₂, _, ha₂, hso_a₂⟩ := exec.exists_insAlloc_of_insPQ hmax₂
        have hso_m : exec.stepOp t₁ = exec.stepOp t₂ := by rw [he₁, he₂] at heq; exact heq
        have hta : ta₁ = ta₂ :=
          exec.insAlloc_unique_opId ha₁ ha₂ (hso_a₁.trans (hso_m.trans hso_a₂.symm))
        subst hta; rw [ha₁] at ha₂; injection ha₂ with _ _ hid
        exact exec.insert_entry_unique_item hmem₁ hmem₂ (by rw [he₁]) (by rw [he₂])
          (by rw [he₁]) (by rw [he₂]) hid
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hkl : linKeyLt e₁.key e₂.key :=
      (List.pairwise_iff_getElem.mp exec.linearization_pairwise_lt) i j hi hj hlt
    exact linKeyLt_irrefl _ (hentry_eq ▸ hkl)
  · have hkl : linKeyLt e₂.key e₁.key :=
      (List.pairwise_iff_getElem.mp exec.linearization_pairwise_lt) j i hj hi hgt
    exact linKeyLt_irrefl _ (hentry_eq ▸ hkl)

/-! ### Observation 1 & Observation 2 -/

/-- **Observation 1 (`\label{assigned}`, `main.tex:481`)**: every operation terminating in `exec`
(at step `t_ret` returning `resp` for operation `op`) is assigned a linearization point in
`exec.linearization` with matching `opId`, `op`, and `res`. -/
theorem observation_assigned (exec : GenericExec P Key wd dc)
    {t_ret : Fin exec.len} {p : P} {resp : DEPQResp Key}
    (hret : exec.actions t_ret = .ret p resp) :
    ∃ entry ∈ exec.linearization,
      entry.opId = exec.stepOp t_ret ∧
      entry.res = resp ∧
      (∀ op, (exec.states ⟨t_ret.1, Nat.lt_succ_of_lt t_ret.2⟩).threads p = .returning op resp →
        entry.op = op) := by
  obtain ⟨op, s, _, hso_s, hcause⟩ := exec.exists_returning_cause hret
  have hop_uniq : ∀ op', (exec.states ⟨t_ret.1, Nat.lt_succ_of_lt t_ret.2⟩).threads p =
      .returning op' resp → op' = op := by
    intro op' hph'
    have hcur_s : ((exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).threads
        (exec.actions s).proc).currentOp = some op := by
      rcases hcause with ⟨it, rfl, _, hs⟩ | ⟨e, rfl, _, hs⟩ | ⟨e, it, rfl, _, hs | hs⟩
      · simp [hs, (step_insMax_spec (hs ▸ exec.valid s)).1]
      · simp [hs, (step_exPQEmpty_spec (hs ▸ exec.valid s)).1]
      · simp [hs, (step_exTASSucc_spec (hs ▸ exec.valid s)).1]
      · simp [hs, (step_exDelete_spec (hs ▸ exec.valid s)).1]
    obtain ⟨ti1, _, hso1, hi1⟩ := exec.invoke_before_noninvoke (t := s) op
      (fun _ _ h => by
        rcases hcause with ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs | hs⟩ <;>
          (rw [hs] at h; nomatch h)) hcur_s
    obtain ⟨ti2, _, hso2, hi2⟩ := exec.invoke_before_noninvoke (t := t_ret) op'
      (fun _ _ h => by rw [hret] at h; nomatch h)
      (by simp [hret, hph'])
    exact (exec.stepOp_invoke_unique hi2 hi1 (hso2.trans (hso_s.symm.trans hso1.symm))).2.2
  rcases hcause with ⟨it, rfl, rfl, hs⟩ | ⟨e, rfl, rfl, hs⟩ | ⟨e, it, rfl, rfl, hs⟩
  · by_cases hwin : exec.HasWinningMinExtractBefore it s.1
    · obtain ⟨t_ex, q, _, hwin_ex⟩ := hwin
      have hnomax : ¬ exec.HasInsMaxBefore it t_ex.1 := by
        rintro ⟨t_max', _, hlt', hmax'⟩
        have heq : t_max' = s := exec.insPQ_unique_id hmax' hs rfl
        subst heq; omega
      obtain ⟨t_min, _, hmin, hso_min⟩ := exec.exists_insMin_before_insMax hs
      have hmin_lt_ex : t_min.1 < t_ex.1 := by
        have hmem_ex := (step_exPQSome_spec (hwin_ex.1 ▸ exec.valid t_ex)).2.1
        obtain ⟨tm', _, hlt_tm', hmin'⟩ := exec.exists_insPQ_of_mem_pq hmem_ex
        have htm_eq : t_min = tm' := exec.insPQ_unique_id hmin hmin' rfl
        exact htm_eq ▸ hlt_tm'
      refine ⟨⟨exec.stepOp t_min, .insert it.key, .insertAck, t_ex.1, 0, some it⟩,
        exec.mem_linearization_iff.mpr ⟨t_ex, exec.mem_emitAt_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨q, it, t_min, p, hwin_ex, hnomax, hmin_lt_ex, hmin, rfl⟩)))⟩,
        hso_min.trans hso_s, rfl, fun op' hph' => (hop_uniq op' hph').symm⟩
    · refine ⟨⟨exec.stepOp s, .insert it.key, .insertAck, s.1, 1, some it⟩,
        exec.mem_linearization_iff.mpr ⟨s, exec.mem_emitAt_iff.mpr
          (Or.inr (Or.inr (Or.inr ⟨p, it, hs, hwin, rfl⟩)))⟩,
        hso_s, rfl, fun op' hph' => (hop_uniq op' hph').symm⟩
  · refine ⟨⟨exec.stepOp s, .extract e, .extractRet none, s.1, 1, none⟩,
      exec.mem_linearization_iff.mpr ⟨s, exec.mem_emitAt_iff.mpr (Or.inl ⟨p, e, hs, rfl⟩)⟩,
      hso_s, rfl, fun op' hph' => (hop_uniq op' hph').symm⟩
  · have htas : ∃ t_tas : Fin exec.len, exec.actions t_tas = .exTASSucc p e it ∧
        exec.stepOp t_tas = exec.stepOp t_ret := by
      rcases hs with hs' | hs'
      · exact ⟨s, hs', hso_s⟩
      · obtain ⟨t_tas, _, htt, hsot⟩ := exec.exists_exTASSucc_before_exDelete hs'
        exact ⟨t_tas, htt, hsot.trans hso_s⟩
    obtain ⟨t_tas, htt, hsot⟩ := htas
    obtain ⟨t_ex, _, hex, hso_ex⟩ := exec.exists_exPQSome_before_exTASSucc htt
    have hwin : exec.IsWinningExtract t_ex p e it := ⟨hex, t_tas, htt, hso_ex.symm⟩
    refine ⟨⟨exec.stepOp t_ex, .extract e, .extractRet (some it.key), t_ex.1, 1, some it⟩,
      exec.mem_linearization_iff.mpr ⟨t_ex, exec.mem_emitAt_iff.mpr
        (Or.inr (Or.inl ⟨p, e, it, hwin, rfl⟩))⟩,
      hso_ex.trans hsot, rfl, fun op' hph' => (hop_uniq op' hph').symm⟩

/-- **Observation 2 (`\label{real-time}`, `main.tex:487`)**: every linearized operation `entry` in
`exec.linearization` has its linearization point strictly after its invocation step and strictly
before its response step (if it terminates). -/
theorem observation_real_time (exec : GenericExec P Key wd dc) {entry : LinEntry P Key}
    (hmem : entry ∈ exec.linearization) :
    (∃ t_inv : Fin exec.len, t_inv.1 < entry.step ∧
      exec.stepOp t_inv = entry.opId ∧
      exec.actions t_inv = .invoke entry.opId.proc entry.op) ∧
    (∀ (t_ret : Fin exec.len) (p : P) (resp : DEPQResp Key),
      exec.actions t_ret = .ret p resp → exec.stepOp t_ret = entry.opId →
      entry.step < t_ret.1) :=
  ⟨exec.exists_invoke_lt_entry hmem, fun _ _ _ hret hso =>
    (exec.entry_step_lt_ret hmem hret hso).1⟩

/-- Real-time precedence `History.prec exec.history e₀ e₁` strictly increases the linearization
timestamp `(step, sub)`. -/
theorem prec_implies_linKeyLt (exec : GenericExec P Key wd dc)
    {e₀ e₁ : LinEntry P Key} (h₀ : e₀ ∈ exec.linearization) (h₁ : e₁ ∈ exec.linearization)
    (hprec : History.prec exec.history e₀.opId e₁.opId) :
    linKeyLt e₀.key e₁.key := by
  obtain ⟨rpos, ipos, hrpos, hipos, hlt_pos⟩ := hprec
  obtain ⟨t_inv₁, hlt_inv₁, hso_inv₁, hact_inv₁⟩ := exec.exists_invoke_lt_entry h₁
  have hc₀ : e₀.opId.idx < (exec.finalState).completed e₀.opId.proc := by
    obtain ⟨cs, hlen, hmatch⟩ :=
      (exec.procHistInv ⟨exec.len, Nat.lt_succ_self _⟩).of_proc e₀.opId.proc
    have hcomp_op : History.IsCompletedOp exec.history e₀.opId := by
      simp [History.IsCompletedOp, hrpos]
    have hlen_lt := (History.isCompletedOp_iff_lt_length exec.history e₀.opId).mp hcomp_op
    rw [history_eq_states_last] at hlen_lt
    rw [finalState_eq_states_last]
    cases hcur : ((exec.states ⟨exec.len, Nat.lt_succ_self _⟩).threads e₀.opId.proc).currentOp <;>
      rw [hcur] at hmatch <;>
      dsimp only at hmatch <;>
      rw [hmatch] at hlen_lt <;>
      simp only [List.length_append, History.length_flatMap_toEvents, List.length_singleton,
        hlen] at hlen_lt <;>
      omega
  have h0_comp : ¬ e₀.opId.idx < (exec.states ⟨0, Nat.zero_lt_succ _⟩).completed e₀.opId.proc := by
    rw [exec.init_eq]; simp
  obtain ⟨t_ret₀, _, _, hns, hss, _⟩ :=
    exists_first_true (fun u => e₀.opId.idx < (exec.states u).completed e₀.opId.proc)
      (Nat.zero_le exec.len) (le_refl exec.len) h0_comp hc₀
  have hchg : (exec.states ⟨t_ret₀.1 + 1, Nat.succ_lt_succ t_ret₀.2⟩).completed e₀.opId.proc ≠
      (exec.states ⟨t_ret₀.1, Nat.lt_succ_of_lt t_ret₀.2⟩).completed e₀.opId.proc := by omega
  obtain ⟨resp₀, hret₀, _⟩ := step_completed_eq_of_ne_ret (exec.valid t_ret₀) hchg
  have hso_ret₀ : exec.stepOp t_ret₀ = e₀.opId := by
    apply OpId.ext
    · simp [hret₀]
    · simp only [stepOp_idx, hret₀, GenericAction.proc_ret]; omega
  have hpos_ret₀ := (exec.step_event_pos t_ret₀).2 e₀.opId.proc resp₀ hret₀
  rw [hso_ret₀] at hpos_ret₀
  have hpos_inv₁ := (exec.step_event_pos t_inv₁).1 e₁.opId.proc e₁.op hact_inv₁
  rw [hso_inv₁] at hpos_inv₁
  have hrpos_eq : rpos = (exec.states ⟨t_ret₀.1, Nat.lt_succ_of_lt t_ret₀.2⟩).history.length :=
    Option.some.inj (hrpos.symm.trans hpos_ret₀)
  have hipos_eq : ipos = (exec.states ⟨t_inv₁.1, Nat.lt_succ_of_lt t_inv₁.2⟩).history.length :=
    Option.some.inj (hipos.symm.trans hpos_inv₁)
  have ht_ret_lt_inv : t_ret₀.1 < t_inv₁.1 := by
    by_contra hge
    push Not at hge
    have hmono := exec.history_len_mono (t₁ := ⟨t_inv₁.1, Nat.lt_succ_of_lt t_inv₁.2⟩)
      (t₂ := ⟨t_ret₀.1, Nat.lt_succ_of_lt t_ret₀.2⟩) hge
    omega
  have he₀_lt := (exec.entry_step_lt_ret h₀ hret₀ hso_ret₀).1
  left
  change e₀.step < e₁.step
  omega

end GenericExec

end Papers.arxiv_2508_13399
