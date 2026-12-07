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
import Mathlib.Data.Fintype.Fin

/-!
# Amortized `TestAndSet` & PQ Operation Bounds (§3.2 of `arXiv:2508.13399`)

This module formalizes the amortized complexity analysis of Section 3.2 (`main.tex:659–666`) for
Algorithm 1 (`generic-alg`):

1. **Failed-`TestAndSet` charging (`genericDEPQ_failed_tas_le_succ_tas`)**: every failed
   `TestAndSet` step (`exTASFail`) injectively charges to the unique successful `TestAndSet`
   (`exTASSucc`) on the same item at the opposite end (`e.other`), giving
   `failedTASCount exec ≤ succTASCount exec`.
2. **Per-extract `TestAndSet` bound (`genericDEPQ_succ_tas_le_extracts`)**: each invoked `Extract`
   executes at most one successful `TestAndSet`, yielding `succTASCount exec ≤ extractCount exec`
   and hence `failedTASCount exec ≤ extractCount exec` (`genericDEPQ_failed_tas_le_extracts`).
3. **Amortized underlying-PQ operation bound (`genericDEPQ_amortized_pq_ops`)**: across any
   execution of Algorithm 1, the total number of calls to the underlying priority queues
   (`MinPQ.Insert`, `MaxPQ.Insert`, `MinPQ.ExtractMin`, `MaxPQ.ExtractMax`, `MinPQ.Delete`,
   `MaxPQ.Delete`) is at most `2 * insertCount exec + 3 * extractCount exec` (`O(1)` amortized
   underlying priority-queue operations per DEPQ operation).

## Main definitions

* `Papers.arxiv_2508_13399.failedTASCount`, `Papers.arxiv_2508_13399.succTASCount`,
  `Papers.arxiv_2508_13399.insertCount`, `Papers.arxiv_2508_13399.extractCount`,
  `Papers.arxiv_2508_13399.pqOpCount`: exact trace operation counters.

## Main results

* `Papers.arxiv_2508_13399.genericDEPQ_failed_tas_le_succ_tas`:
  `failedTASCount exec ≤ succTASCount exec`.
* `Papers.arxiv_2508_13399.genericDEPQ_succ_tas_le_extracts`:
  `succTASCount exec ≤ extractCount exec`.
* `Papers.arxiv_2508_13399.genericDEPQ_failed_tas_le_extracts`:
  `failedTASCount exec ≤ extractCount exec`.
* `Papers.arxiv_2508_13399.genericDEPQ_amortized_pq_ops`:
  `pqOpCount exec ≤ 2 * insertCount exec + 3 * extractCount exec`.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### 1. Exact Trace Operation Counters -/

/-- Number of failed `TestAndSet` steps (`exTASFail`) in `exec`. -/
@[expose]
def failedTASCount {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}
    (exec : GenericExec P Key wd dc) : ℕ :=
  ((List.finRange exec.len).filter fun t =>
    match exec.actions t with | .exTASFail _ _ _ => true | _ => false).length

/-- Number of successful `TestAndSet` steps (`exTASSucc`) in `exec`. -/
@[expose]
def succTASCount {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}
    (exec : GenericExec P Key wd dc) : ℕ :=
  ((List.finRange exec.len).filter fun t =>
    match exec.actions t with | .exTASSucc _ _ _ => true | _ => false).length

/-- Number of invoked `Insert` operations (`m_i`) in `exec`. -/
@[expose]
def insertCount {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}
    (exec : GenericExec P Key wd dc) : ℕ :=
  ((List.finRange exec.len).filter fun t =>
    match exec.actions t with | .invoke _ (.insert _) => true | _ => false).length

/-- Number of invoked `Extract` operations (`m_e`) in `exec`. -/
@[expose]
def extractCount {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}
    (exec : GenericExec P Key wd dc) : ℕ :=
  ((List.finRange exec.len).filter fun t =>
    match exec.actions t with | .invoke _ (.extract _) => true | _ => false).length

/-- Total number of underlying priority-queue operations (`insPQ`, `exPQEmpty`, `exPQSome`,
`exDelete`) executed across `exec`. -/
@[expose]
def pqOpCount {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}
    (exec : GenericExec P Key wd dc) : ℕ :=
  ((List.finRange exec.len).filter fun t =>
    match exec.actions t with
    | .insPQ _ _ _ | .exPQEmpty _ _ | .exPQSome _ _ _ | .exDelete _ _ _ => true
    | _ => false).length

/-! ### 2. Private Step & Rank Helpers -/

private theorem finRange_filter_length_eq_card {n : ℕ} (f : Fin n → Bool)
    [DecidablePred fun t : Fin n => f t = true] :
    ((List.finRange n).filter f).length =
      (Finset.univ.filter fun t : Fin n => f t = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter f)]
  congr 1; ext t; simp

private theorem step_frame_other_proc_am {P Key : Type u} [DecidableEq P] [LinearOrder Key]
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

private theorem step_action_of_exTAS_am {P Key : Type u} [DecidableEq P] [LinearOrder Key]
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

private theorem step_invoke_spec_am {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} {s s' : GenericState P Key} {p : P} {op : DEPQOp Key}
    (h : GenericStep wd dc s (.invoke p op) s') :
    s.threads p = .idle ∧ s'.completed p = s.completed p := by
  cases h with
  | invokeInsert _ _ hph => exact ⟨hph, rfl⟩
  | invokeExtract _ _ hph _ => exact ⟨hph, rfl⟩

private theorem step_exDelete_spec_am {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} {s s' : GenericState P Key} {p : P} {e : End} {it : PQItem Key}
    (h : GenericStep wd dc s (.exDelete p e it) s') :
    s.threads p = .exDel e it ∧
    s'.threads p = .returning (.extract e) (.extractRet (some it.key)) ∧
    s'.completed p = s.completed p := by
  cases h with
  | exDelete _ _ _ hph => exact ⟨hph, by simp [Function.update_self], rfl⟩

private def stepRank {Key : Type u} : GenericPhase Key → ℕ
  | .idle => 0
  | .insAlloc _ => 1
  | .insMin _ => 2
  | .insMax _ => 3
  | .exLoop _ => 1
  | .exTAS _ _ => 1
  | .exDel _ _ => 2
  | .returning _ _ => 4

private theorem step_stepRank_mono {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} (hcomp : s'.completed p = s.completed p) :
    stepRank (s.threads p) ≤ stepRank (s'.threads p) := by
  cases h with
  | invokeInsert q _ hph | invokeExtract q _ hph _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self, hph, stepRank]
    · simp [Function.update_of_ne hpq]
  | insAlloc q _ hph | insMin q _ hph | insMax q _ hph | exPQEmpty q _ hph _
  | exPQSome q _ _ hph _ _ | exTASFail q _ _ hph _ | exDelete q _ _ hph =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self, hph, stepRank]
    · simp [Function.update_of_ne hpq]
  | exTASSucc q _ _ hph _ =>
    by_cases hpq : p = q
    · subst hpq; cases wd <;> simp [Function.update_self, hph, stepRank]
    · simp [Function.update_of_ne hpq]
  | ret q _ _ _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self] at hcomp
    · simp [Function.update_of_ne hpq]

private theorem stepRank_mono_same_op {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : GenericExec P Key wd dc) {p : P}
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1)
    (hcomp : (exec.states t₂).completed p = (exec.states t₁).completed p) :
    stepRank ((exec.states t₁).threads p) ≤ stepRank ((exec.states t₂).threads p) := by
  rcases t₁ with ⟨i, hi⟩
  rcases t₂ with ⟨j, hj⟩
  dsimp only at hle hcomp ⊢
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · have hk : k < exec.len := Nat.lt_of_succ_lt_succ hj
      have h1 := exec.completed_mono p (t₁ := ⟨i, hi⟩) (t₂ := ⟨k, Nat.lt_succ_of_lt hk⟩)
        (Nat.le_of_lt_succ hlt)
      have h2 := exec.completed_mono p (t₁ := ⟨k, Nat.lt_succ_of_lt hk⟩) (t₂ := ⟨k + 1, hj⟩)
        (Nat.le_succ k)
      have hck : (exec.states ⟨k, Nat.lt_succ_of_lt hk⟩).completed p =
          (exec.states ⟨i, hi⟩).completed p := by omega
      have hck1 : (exec.states ⟨k + 1, hj⟩).completed p =
          (exec.states ⟨k, Nat.lt_succ_of_lt hk⟩).completed p := by omega
      exact le_trans (ih (Nat.lt_succ_of_lt hk) (Nat.le_of_lt_succ hlt) hck)
        (step_stepRank_mono (exec.valid ⟨k, hk⟩) hck1)

private theorem invoke_op_of_step {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : GenericExec P Key wd dc) (t : Fin exec.len) {op : DEPQOp Key}
    (hcur : ((exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).threads (exec.actions t).proc).currentOp =
      some op) :
    ∃ t_inv : Fin exec.len,
      exec.actions t_inv = .invoke (exec.actions t).proc op ∧
      exec.stepOp t_inv = exec.stepOp t := by
  obtain ⟨t_inv, op', hle, hso, hact_inv, _⟩ := exec.exists_invoke_le t
  have hinv_spec := step_invoke_spec_am (hact_inv ▸ exec.valid t_inv)
  have hcur_inv : ((exec.states ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩).threads
      (exec.actions t).proc).currentOp = some op' :=
    GenericExec.step_invoke_currentOp (hact_inv ▸ exec.valid t_inv)
  have hlt : t_inv.1 < t.1 := by
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have : t_inv = t := Fin.ext heq
      subst this
      have hidle : (exec.states ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩).threads
          (exec.actions t_inv).proc = .idle := hinv_spec.1
      rw [hidle] at hcur; nomatch hcur
    · exact hlt
  have hcomp_eq : (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).completed (exec.actions t).proc =
      (exec.states ⟨t_inv.1 + 1, Nat.succ_lt_succ t_inv.2⟩).completed (exec.actions t).proc := by
    have hc2 : (exec.states ⟨t_inv.1, Nat.lt_succ_of_lt t_inv.2⟩).completed (exec.actions t).proc =
        (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).completed (exec.actions t).proc := by
      simpa [hact_inv] using congrArg OpId.idx hso
    exact hc2.symm.trans hinv_spec.2.symm
  have hcur' := exec.currentOp_persists (Nat.succ_le_of_lt hlt) hcur_inv hcomp_eq
  rw [hcur] at hcur'
  injection hcur' with hop_eq
  subst hop_eq
  exact ⟨t_inv, hact_inv, hso⟩

private theorem card_le_by_stepOp {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : GenericExec P Key wd dc)
    {S T : Finset (Fin exec.len)}
    (hmap : ∀ t ∈ S, ∃ t_inv ∈ T, exec.stepOp t_inv = exec.stepOp t)
    (hno_lt : ∀ {u₁ u₂ : Fin exec.len}, u₁ ∈ S → u₂ ∈ S →
      exec.stepOp u₁ = exec.stepOp u₂ → u₁.1 < u₂.1 → False) :
    S.card ≤ T.card := by
  classical
  by_cases hemp : S = ∅
  · rw [hemp]; simp
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    refine Finset.card_le_card_of_injOn
      (fun t => if h : t ∈ S then (hmap t h).choose else (hmap t0 ht0).choose) ?_ ?_
    · intro t ht
      have ht' : t ∈ S := ht
      simp only [ht', ↓reduceDIte]; exact (hmap t ht').choose_spec.1
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ S := ht₁
      have ht₂' : t₂ ∈ S := ht₂
      simp only [ht₁', ht₂', ↓reduceDIte] at heq
      have hso : exec.stepOp t₁ = exec.stepOp t₂ := by
        have ha := (hmap t₁ ht₁').choose_spec.2
        have hb := (hmap t₂ ht₂').choose_spec.2
        rw [heq] at ha; exact ha.symm.trans hb
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hno_lt ht₁' ht₂' hso hlt
      · exact hno_lt ht₂' ht₁' hso.symm hgt

/-! ### 3. Failed-`TestAndSet` Charging & Amortized PQ Operation Bounds -/

/-- **Failed-`TestAndSet` Charging (`main.tex:661–665`)**: every failed `TestAndSet` step in `exec`
injectively charges to the unique successful `TestAndSet` on the same item; hence
`failedTASCount exec ≤ succTASCount exec`. -/
theorem genericDEPQ_failed_tas_le_succ_tas {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : GenericExec P Key wd dc) :
    failedTASCount exec ≤ succTASCount exec := by
  classical
  let pFail : Fin exec.len → Bool := fun t =>
    match exec.actions t with | .exTASFail _ _ _ => true | _ => false
  let pSucc : Fin exec.len → Bool := fun t =>
    match exec.actions t with | .exTASSucc _ _ _ => true | _ => false
  let failSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pFail t = true
  let succSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pSucc t = true
  have hfail_eq : failedTASCount exec = failSet.card := finRange_filter_length_eq_card pFail
  have hsucc_eq : succTASCount exec = succSet.card := finRange_filter_length_eq_card pSucc
  rw [hfail_eq, hsucc_eq]
  have hmap : ∀ t ∈ failSet, ∃ (t_tas : Fin exec.len) (p q : P) (e e' : End) (it it' : PQItem Key),
      t_tas ∈ succSet ∧ exec.actions t = .exTASFail p e it ∧
      exec.actions t_tas = .exTASSucc q e' it' ∧ it'.id = it.id ∧ e' = e.other := by
    intro t ht
    have htf := (Finset.mem_filter.mp ht).2
    dsimp only [pFail] at htf
    cases hact : exec.actions t with
    | exTASFail p e it =>
      have hspec := GenericExec.step_exTASFail_spec (hact ▸ exec.valid t)
      obtain ⟨t_tas, q, e', it', _, hid', htas⟩ := exec.exists_exTASSucc_of_reserved hspec.2.1
      have hne_end : e' ≠ e := by
        rintro rfl
        obtain ⟨t_ex1, _, hex1, _⟩ := exec.exists_exPQSome_of_phase_exTAS hspec.1
        obtain ⟨t_ex2, _, hex2, _⟩ := exec.exists_exPQSome_before_exTASSucc htas
        have heq_ex := exec.exPQSome_unique_id hex1 hex2 hid'.symm
        subst heq_ex
        have hact_eq := hex1.symm.trans hex2
        injection hact_eq with hpq _ hit_eq
        subst hpq hit_eq
        obtain ⟨s, _, hs_ex, _, hall⟩ := exec.exists_exPQSome_of_phase_exTAS hspec.1
        have hs_eq := exec.exPQSome_unique_id hs_ex hex1 rfl
        subst hs_eq
        have hlt_t_tas : t_tas.1 < t.1 := by
          by_contra hge
          push Not at hge
          rcases Nat.eq_or_lt_of_le hge with heq | hgt
          · have : t = t_tas := Fin.ext heq; subst this; rw [hact] at htas; nomatch htas
          · have hres_tas := exec.reserved_mono (t₁ := ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
              (t₂ := ⟨t_tas.1, Nat.lt_succ_of_lt t_tas.2⟩) (Nat.le_of_lt hgt) hspec.2.1
            rw [(GenericExec.step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.1] at hres_tas
            exact Bool.noConfusion hres_tas
        have hlt_s_tas : s.1 < t_tas.1 := by
          obtain ⟨s2, hlt2, hs2, _⟩ := exec.exists_exPQSome_before_exTASSucc htas
          have := exec.exPQSome_unique_id hs2 hs_ex rfl
          exact this ▸ hlt2
        have hph_after_tas := hall (t_tas.1 + 1) (Nat.succ_le_of_lt hlt_t_tas) (by omega)
        have hph_tas' := (GenericExec.step_exTASSucc_spec (htas ▸ exec.valid t_tas)).2.2.2.1
        rw [hph_after_tas] at hph_tas'
        cases wd <;> simp at hph_tas'
      have he' : e' = e.other := by cases e <;> cases e' <;> simp_all
      exact ⟨t_tas, p, q, e, e', it, it',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pSucc, htas]⟩, rfl, htas, hid', he'⟩
    | invoke _ _ | insAlloc _ _ _ | insPQ _ _ _ | exPQEmpty _ _ | exPQSome _ _ _
    | exTASSucc _ _ _ | exDelete _ _ _ | ret _ _ => simp [hact] at htf
  by_cases hemp : failSet = ∅
  · rw [hemp]; simp
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    let target0 : Fin exec.len := (hmap t0 ht0).choose
    refine Finset.card_le_card_of_injOn
      (fun t => if h : t ∈ failSet then (hmap t h).choose else target0) ?_ ?_
    · intro t ht
      have ht' : t ∈ failSet := ht
      simp only [ht', ↓reduceDIte]
      rcases (hmap t ht').choose_spec with ⟨_, _, _, _, _, _, hmem, _⟩
      exact hmem
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ failSet := ht₁
      have ht₂' : t₂ ∈ failSet := ht₂
      simp only [ht₁', ht₂', ↓reduceDIte] at heq
      obtain ⟨p₁, q₁, e₁, e₁', it₁, it₁', _, hact₁, htas₁, hid₁, he₁'⟩ := (hmap t₁ ht₁').choose_spec
      obtain ⟨p₂, q₂, e₂, e₂', it₂, it₂', _, hact₂, htas₂, hid₂, he₂'⟩ := (hmap t₂ ht₂').choose_spec
      rw [heq] at htas₁
      have htas_eq := htas₁.symm.trans htas₂
      injection htas_eq with _ he'_eq hit'_eq
      have he_eq : e₁ = e₂ := by
        have := congrArg End.other (he₁'.symm.trans (he'_eq.trans he₂'))
        simpa [End.other_other] using this
      subst he_eq
      have hid_eq : it₁.id = it₂.id := hid₁.symm.trans ((congrArg PQItem.id hit'_eq).trans hid₂)
      obtain ⟨s₁, hs₁_lt, hs₁_ex, _, hall₁⟩ :=
        exec.exists_exPQSome_of_phase_exTAS
          (GenericExec.step_exTASFail_spec (hact₁ ▸ exec.valid t₁)).1
      obtain ⟨s₂, hs₂_lt, hs₂_ex, _, hall₂⟩ :=
        exec.exists_exPQSome_of_phase_exTAS
          (GenericExec.step_exTASFail_spec (hact₂ ▸ exec.valid t₂)).1
      have hs_eq := exec.exPQSome_unique_id hs₁_ex hs₂_ex hid_eq
      subst hs_eq
      have hs_act := hs₁_ex.symm.trans hs₂_ex
      injection hs_act with hp_eq _ hit_eq
      subst hp_eq hit_eq
      dsimp only at hs₁_lt hs₂_lt
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hph_at := hall₂ (t₁.1 + 1) (Nat.succ_le_of_lt hlt) (by omega)
        have hph_after := (GenericExec.step_exTASFail_spec (hact₁ ▸ exec.valid t₁)).2.2.1
        rw [hph_at] at hph_after; nomatch hph_after
      · have hph_at := hall₁ (t₂.1 + 1) (Nat.succ_le_of_lt hgt) (by omega)
        have hph_after := (GenericExec.step_exTASFail_spec (hact₂ ▸ exec.valid t₂)).2.2.1
        rw [hph_at] at hph_after; nomatch hph_after

/-- Each invoked `Extract` executes at most one successful `TestAndSet`:
`succTASCount exec ≤ extractCount exec`. -/
theorem genericDEPQ_succ_tas_le_extracts {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : GenericExec P Key wd dc) :
    succTASCount exec ≤ extractCount exec := by
  classical
  let pSucc : Fin exec.len → Bool := fun t =>
    match exec.actions t with | .exTASSucc _ _ _ => true | _ => false
  let pExInv : Fin exec.len → Bool := fun t =>
    match exec.actions t with | .invoke _ (.extract _) => true | _ => false
  let succSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pSucc t = true
  let exInvSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pExInv t = true
  have hsucc_eq : succTASCount exec = succSet.card := finRange_filter_length_eq_card pSucc
  have hex_eq : extractCount exec = exInvSet.card := finRange_filter_length_eq_card pExInv
  rw [hsucc_eq, hex_eq]
  refine card_le_by_stepOp exec ?_ ?_
  · intro t ht
    have htf := (Finset.mem_filter.mp ht).2
    dsimp only [pSucc] at htf
    cases hact : exec.actions t with
    | exTASSucc p e it =>
      have hph := (GenericExec.step_exTASSucc_spec (hact ▸ exec.valid t)).1
      obtain ⟨t_inv, hinv, hso⟩ := invoke_op_of_step exec t (op := .extract e)
        (by simp [hact, hph])
      exact ⟨t_inv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pExInv, hinv]⟩, hso⟩
    | _ => simp [hact] at htf
  · intro u₁ u₂ hu₁ hu₂ hso hlt
    have htf₁ := (Finset.mem_filter.mp hu₁).2
    have htf₂ := (Finset.mem_filter.mp hu₂).2
    dsimp only [pSucc] at htf₁ htf₂
    cases ha₁ : exec.actions u₁ with
    | exTASSucc p₁ e₁ it₁ =>
      cases ha₂ : exec.actions u₂ with
      | exTASSucc p₂ e₂ it₂ =>
        have hp : p₁ = p₂ := by
          simpa [ha₁, ha₂] using congrArg OpId.proc hso
        subst hp
        have hc : (exec.states ⟨u₁.1, Nat.lt_succ_of_lt u₁.2⟩).completed p₁ =
            (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).completed p₁ := by
          simpa [ha₁, ha₂] using congrArg OpId.idx hso
        have hs1 := GenericExec.step_exTASSucc_spec (ha₁ ▸ exec.valid u₁)
        have hpl : GenericExec.isPostLoop
            ((exec.states ⟨u₁.1 + 1, Nat.succ_lt_succ u₁.2⟩).threads p₁) := by
          rw [hs1.2.2.2.1]; cases wd <;> trivial
        exact (exec.no_extract_step_after_postLoop hpl (hs1.2.2.2.2.trans hc) hlt).2.2 e₂ it₂ ha₂
      | _ => simp [ha₂] at htf₂
    | _ => simp [ha₁] at htf₁

/-- **Amortized Failed-`TestAndSet` Bound (`main.tex:661–665`)**: across any execution of
Algorithm 1, the total number of failed `TestAndSet` retries is at most `m_e` (the number of
invoked `Extract` operations). -/
theorem genericDEPQ_failed_tas_le_extracts {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : GenericExec P Key wd dc) :
    failedTASCount exec ≤ extractCount exec :=
  le_trans (genericDEPQ_failed_tas_le_succ_tas exec) (genericDEPQ_succ_tas_le_extracts exec)

/-- **Amortized Underlying-PQ Operation Bound (`main.tex:659–666`)**: across any execution of
Algorithm 1, the total number of calls to the underlying priority queues (`MinPQ.Insert`,
`MaxPQ.Insert`, `MinPQ.ExtractMin`, `MaxPQ.ExtractMax`, `MinPQ.Delete`, `MaxPQ.Delete`) is at most
`2 * m_i + 3 * m_e`, where `m_i = insertCount exec` and `m_e = extractCount exec`. -/
theorem genericDEPQ_amortized_pq_ops {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : GenericExec P Key wd dc) :
    pqOpCount exec ≤ 2 * insertCount exec + 3 * extractCount exec := by
  classical
  let pInsInv : Fin exec.len → Bool := fun t =>
    match exec.actions t with | .invoke _ (.insert _) => true | _ => false
  let pExInv : Fin exec.len → Bool := fun t =>
    match exec.actions t with | .invoke _ (.extract _) => true | _ => false
  let pFail : Fin exec.len → Bool := fun t =>
    match exec.actions t with | .exTASFail _ _ _ => true | _ => false
  let pPQ : Fin exec.len → Bool := fun t =>
    match exec.actions t with
    | .insPQ _ _ _ | .exPQEmpty _ _ | .exPQSome _ _ _ | .exDelete _ _ _ => true
    | _ => false
  let insInvSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pInsInv t = true
  let exInvSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pExInv t = true
  let failSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pFail t = true
  let pqSet : Finset (Fin exec.len) := Finset.univ.filter fun t => pPQ t = true
  let insMinSet : Finset (Fin exec.len) :=
    Finset.univ.filter fun t => match exec.actions t with | .insPQ _ .min _ => true | _ => false
  let insMaxSet : Finset (Fin exec.len) :=
    Finset.univ.filter fun t => match exec.actions t with | .insPQ _ .max _ => true | _ => false
  let exDelSet : Finset (Fin exec.len) :=
    Finset.univ.filter fun t => match exec.actions t with | .exDelete _ _ _ => true | _ => false
  let exFailSomeSet : Finset (Fin exec.len) :=
    Finset.univ.filter fun t =>
      ∃ (p : P) (e : End) (it : PQItem Key) (t_fail : Fin exec.len),
        t.1 < t_fail.1 ∧ exec.actions t = .exPQSome p e it ∧
        exec.actions t_fail = .exTASFail p e it
  let exFinalSet : Finset (Fin exec.len) :=
    Finset.univ.filter fun t =>
      (∃ p e, exec.actions t = .exPQEmpty p e) ∨
      (∃ p e it, exec.actions t = .exPQSome p e it ∧
        ¬ ∃ t_fail : Fin exec.len, t.1 < t_fail.1 ∧ exec.actions t_fail = .exTASFail p e it)
  have hcover : pqSet ⊆ insMinSet ∪ (insMaxSet ∪ (exDelSet ∪ (exFailSomeSet ∪ exFinalSet))) := by
    intro t ht
    have htf := (Finset.mem_filter.mp ht).2
    dsimp only [pPQ] at htf
    cases hact : exec.actions t with
    | insPQ p e it =>
      cases e
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hact]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hact]⟩))
    | exDelete p e it =>
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hact]⟩)))
    | exPQEmpty p e =>
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl ⟨p, e, hact⟩⟩))))
    | exPQSome p e it =>
      by_cases hf : ∃ t_fail : Fin exec.len,
          t.1 < t_fail.1 ∧ exec.actions t_fail = .exTASFail p e it
      · obtain ⟨t_fail, hlt, hfa⟩ := hf
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, p, e, it, t_fail, hlt, hact, hfa⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr ⟨p, e, it, hact, hf⟩⟩))))
    | invoke _ _ | insAlloc _ _ _ | exTASSucc _ _ _ | exTASFail _ _ _ | ret _ _ =>
      simp [hact] at htf
  have h1 : insMinSet.card ≤ insInvSet.card := by
    refine card_le_by_stepOp exec ?_ ?_
    · intro t ht
      have htf := (Finset.mem_filter.mp ht).2
      cases hact : exec.actions t with
      | insPQ p e it =>
        cases e with
        | min =>
          have hph := (GenericExec.step_insMin_spec (hact ▸ exec.valid t)).1
          obtain ⟨t_inv, hinv, hso⟩ := invoke_op_of_step exec t (op := .insert it.key)
            (by simp [hact, hph])
          exact ⟨t_inv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pInsInv, hinv]⟩, hso⟩
        | max => simp [hact] at htf
      | _ => simp [hact] at htf
    · intro u₁ u₂ hu₁ hu₂ hso hlt
      have htf₁ := (Finset.mem_filter.mp hu₁).2
      have htf₂ := (Finset.mem_filter.mp hu₂).2
      cases ha₁ : exec.actions u₁ with
      | insPQ p₁ e₁ it₁ =>
        cases e₁ with
        | max => simp [ha₁] at htf₁
        | min =>
          cases ha₂ : exec.actions u₂ with
          | insPQ p₂ e₂ it₂ =>
            cases e₂ with
            | max => simp [ha₂] at htf₂
            | min =>
              have hp : p₁ = p₂ := by
                simpa [ha₁, ha₂] using
                  congrArg OpId.proc hso
              subst hp
              have hc : (exec.states ⟨u₁.1, Nat.lt_succ_of_lt u₁.2⟩).completed p₁ =
                  (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).completed p₁ := by
                simpa [ha₁, ha₂] using congrArg OpId.idx hso
              have hs1 := GenericExec.step_insMin_spec (ha₁ ▸ exec.valid u₁)
              have hr := stepRank_mono_same_op exec (p := p₁) (Nat.succ_le_of_lt hlt)
                (hc.symm.trans hs1.2.2.2.symm)
              rw [hs1.2.1, (GenericExec.step_insMin_spec (ha₂ ▸ exec.valid u₂)).1] at hr
              simp [stepRank] at hr
          | _ => simp [ha₂] at htf₂
      | _ => simp [ha₁] at htf₁
  have h2 : insMaxSet.card ≤ insInvSet.card := by
    refine card_le_by_stepOp exec ?_ ?_
    · intro t ht
      have htf := (Finset.mem_filter.mp ht).2
      cases hact : exec.actions t with
      | insPQ p e it =>
        cases e with
        | max =>
          have hph := (GenericExec.step_insMax_spec (hact ▸ exec.valid t)).1
          obtain ⟨t_inv, hinv, hso⟩ := invoke_op_of_step exec t (op := .insert it.key)
            (by simp [hact, hph])
          exact ⟨t_inv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pInsInv, hinv]⟩, hso⟩
        | min => simp [hact] at htf
      | _ => simp [hact] at htf
    · intro u₁ u₂ hu₁ hu₂ hso hlt
      have htf₁ := (Finset.mem_filter.mp hu₁).2
      have htf₂ := (Finset.mem_filter.mp hu₂).2
      cases ha₁ : exec.actions u₁ with
      | insPQ p₁ e₁ it₁ =>
        cases e₁ with
        | min => simp [ha₁] at htf₁
        | max =>
          cases ha₂ : exec.actions u₂ with
          | insPQ p₂ e₂ it₂ =>
            cases e₂ with
            | min => simp [ha₂] at htf₂
            | max =>
              have hp : p₁ = p₂ := by
                simpa [ha₁, ha₂] using
                  congrArg OpId.proc hso
              subst hp
              have hc : (exec.states ⟨u₁.1, Nat.lt_succ_of_lt u₁.2⟩).completed p₁ =
                  (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).completed p₁ := by
                simpa [ha₁, ha₂] using congrArg OpId.idx hso
              have hs1 := GenericExec.step_insMax_spec (ha₁ ▸ exec.valid u₁)
              have hr := stepRank_mono_same_op exec (p := p₁) (Nat.succ_le_of_lt hlt)
                (hc.symm.trans hs1.2.2.2.symm)
              rw [hs1.2.1, (GenericExec.step_insMax_spec (ha₂ ▸ exec.valid u₂)).1] at hr
              simp [stepRank] at hr
          | _ => simp [ha₂] at htf₂
      | _ => simp [ha₁] at htf₁
  have h3 : exDelSet.card ≤ exInvSet.card := by
    refine card_le_by_stepOp exec ?_ ?_
    · intro t ht
      have htf := (Finset.mem_filter.mp ht).2
      cases hact : exec.actions t with
      | exDelete p e it =>
        have hph := (step_exDelete_spec_am (hact ▸ exec.valid t)).1
        obtain ⟨t_inv, hinv, hso⟩ := invoke_op_of_step exec t (op := .extract e)
          (by simp [hact, hph])
        exact ⟨t_inv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pExInv, hinv]⟩, hso⟩
      | _ => simp [hact] at htf
    · intro u₁ u₂ hu₁ hu₂ hso hlt
      have htf₁ := (Finset.mem_filter.mp hu₁).2
      have htf₂ := (Finset.mem_filter.mp hu₂).2
      cases ha₁ : exec.actions u₁ with
      | exDelete p₁ e₁ it₁ =>
        cases ha₂ : exec.actions u₂ with
        | exDelete p₂ e₂ it₂ =>
          have hp : p₁ = p₂ := by
            simpa [ha₁, ha₂] using congrArg OpId.proc hso
          subst hp
          have hc : (exec.states ⟨u₁.1, Nat.lt_succ_of_lt u₁.2⟩).completed p₁ =
              (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).completed p₁ := by
            simpa [ha₁, ha₂] using congrArg OpId.idx hso
          have h1s := step_exDelete_spec_am (ha₁ ▸ exec.valid u₁)
          have h2s := step_exDelete_spec_am (ha₂ ▸ exec.valid u₂)
          have hr := stepRank_mono_same_op exec (p := p₁) (Nat.succ_le_of_lt hlt)
            (hc.symm.trans h1s.2.2.symm)
          rw [h1s.2.1, h2s.1] at hr; simp [stepRank] at hr
        | _ => simp [ha₂] at htf₂
      | _ => simp [ha₁] at htf₁
  have h4 : exFailSomeSet.card ≤ failSet.card := by
    have hmap : ∀ t ∈ exFailSomeSet, ∃ (t_fail : Fin exec.len) (p : P) (e : End) (it : PQItem Key),
        t_fail ∈ failSet ∧ exec.actions t = .exPQSome p e it ∧
        exec.actions t_fail = .exTASFail p e it := by
      intro t ht
      obtain ⟨p, e, it, t_fail, _, hact, hfa⟩ := (Finset.mem_filter.mp ht).2
      exact ⟨t_fail, p, e, it, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pFail, hfa]⟩,
        hact, hfa⟩
    by_cases hemp : exFailSomeSet = ∅
    · rw [hemp]; simp
    · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      refine Finset.card_le_card_of_injOn
        (fun t => if h : t ∈ exFailSomeSet then (hmap t h).choose else (hmap t0 ht0).choose) ?_ ?_
      · intro t ht
        have ht' : t ∈ exFailSomeSet := ht
        simp only [ht', ↓reduceDIte]
        rcases (hmap t ht').choose_spec with ⟨_, _, _, hmem, _⟩; exact hmem
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' : t₁ ∈ exFailSomeSet := ht₁
        have ht₂' : t₂ ∈ exFailSomeSet := ht₂
        simp only [ht₁', ht₂', ↓reduceDIte] at heq
        obtain ⟨p₁, e₁, it₁, _, hact₁, hfa₁⟩ := (hmap t₁ ht₁').choose_spec
        obtain ⟨p₂, e₂, it₂, _, hact₂, hfa₂⟩ := (hmap t₂ ht₂').choose_spec
        rw [heq] at hfa₁
        have hfeq := hfa₁.symm.trans hfa₂
        injection hfeq with _ he_eq hit_eq
        subst he_eq hit_eq
        exact exec.exPQSome_unique_id hact₁ hact₂ rfl
  have h5 : exFinalSet.card ≤ exInvSet.card := by
    refine card_le_by_stepOp exec ?_ ?_
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨p, e, hact⟩ | ⟨p, e, it, hact, _⟩
      · have hph := (GenericExec.step_exPQEmpty_spec (hact ▸ exec.valid t)).1
        obtain ⟨t_inv, hinv, hso⟩ := invoke_op_of_step exec t (op := .extract e)
          (by simp [hact, hph])
        exact ⟨t_inv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pExInv, hinv]⟩, hso⟩
      · have hph := (GenericExec.step_exPQSome_spec (hact ▸ exec.valid t)).1
        obtain ⟨t_inv, hinv, hso⟩ := invoke_op_of_step exec t (op := .extract e)
          (by simp [hact, hph])
        exact ⟨t_inv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pExInv, hinv]⟩, hso⟩
    · intro u₁ u₂ hu₁ hu₂ hsu hlt
      have hu₂_act : ∃ p₂ e₂, (exec.actions u₂).proc = p₂ ∧
          (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).threads p₂ = .exLoop e₂ ∧
          (exec.actions u₂ = .exPQEmpty p₂ e₂ ∨ ∃ it₂, exec.actions u₂ = .exPQSome p₂ e₂ it₂) := by
        rcases (Finset.mem_filter.mp hu₂).2 with ⟨p₂, e₂, ha₂⟩ | ⟨p₂, e₂, it₂, ha₂, _⟩
        · exact ⟨p₂, e₂, by simp [ha₂],
            (GenericExec.step_exPQEmpty_spec (ha₂ ▸ exec.valid u₂)).1, Or.inl ha₂⟩
        · exact ⟨p₂, e₂, by simp [ha₂],
            (GenericExec.step_exPQSome_spec (ha₂ ▸ exec.valid u₂)).1, Or.inr ⟨it₂, ha₂⟩⟩
      obtain ⟨p₂, e₂, hp₂, hph₂, ha₂_disj⟩ := hu₂_act
      rcases (Finset.mem_filter.mp hu₁).2 with ⟨p₁, e₁, ha₁⟩ | ⟨p₁, e₁, it₁, ha₁, hnofail⟩
      · have hp : p₁ = p₂ := by
          simpa [ha₁, hp₂] using congrArg OpId.proc hsu
        subst hp
        have hc : (exec.states ⟨u₁.1, Nat.lt_succ_of_lt u₁.2⟩).completed p₁ =
            (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).completed p₁ := by
          simpa [ha₁, hp₂] using congrArg OpId.idx hsu
        have hs1 := GenericExec.step_exPQEmpty_spec (ha₁ ▸ exec.valid u₁)
        have hpl : GenericExec.isPostLoop
            ((exec.states ⟨u₁.1 + 1, Nat.succ_lt_succ u₁.2⟩).threads p₁) := by
          rw [hs1.2.2.1]; trivial
        have hno := exec.no_extract_step_after_postLoop hpl (hs1.2.2.2.trans hc) hlt
        rcases ha₂_disj with ha₂ | ⟨it₂, ha₂⟩
        · exact hno.1 e₂ ha₂
        · exact hno.2.1 e₂ it₂ ha₂
      · have hp : p₁ = p₂ := by
          simpa [ha₁, hp₂] using congrArg OpId.proc hsu
        subst hp
        have hc : (exec.states ⟨u₁.1, Nat.lt_succ_of_lt u₁.2⟩).completed p₁ =
            (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).completed p₁ := by
          simpa [ha₁, hp₂] using congrArg OpId.idx hsu
        have hs1 := GenericExec.step_exPQSome_spec (ha₁ ▸ exec.valid u₁)
        have hne₂ : (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).threads p₁ ≠ .exTAS e₁ it₁ := by
          rw [hph₂]; exact nofun
        obtain ⟨s, hs1_ge, hs2_lt, hns, hss, _⟩ :=
          GenericExec.exists_first_true
            (fun v => (exec.states v).threads p₁ ≠ .exTAS e₁ it₁)
            (Nat.succ_le_of_lt hlt) (Nat.le_of_lt u₂.2) (not_not.mpr hs1.2.2.2.2.1) hne₂
        have hps : (exec.actions s).proc = p₁ := by
          by_contra hne_p
          have hfr := (step_frame_other_proc_am (exec.valid s) hne_p).1
          exact hss (hfr.symm ▸ not_not.mp hns)
        rcases step_action_of_exTAS_am (exec.valid s) hps (not_not.mp hns) with hsucc | hfail
        · have hpl : GenericExec.isPostLoop
              ((exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).threads p₁) := by
            rw [(GenericExec.step_exTASSucc_spec (hsucc ▸ exec.valid s)).2.2.2.1]
            cases wd <;> trivial
          have hcs : (exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).completed p₁ =
              (exec.states ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩).completed p₁ := by
            have hle1 := exec.completed_mono p₁
              (t₁ := ⟨u₁.1, Nat.lt_succ_of_lt u₁.2⟩) (t₂ := ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩)
              (by change u₁.1 ≤ s.1 + 1; omega)
            have hle2 := exec.completed_mono p₁
              (t₁ := ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩) (t₂ := ⟨u₂.1, Nat.lt_succ_of_lt u₂.2⟩)
              (Nat.succ_le_of_lt hs2_lt)
            omega
          have hno := exec.no_extract_step_after_postLoop hpl hcs hs2_lt
          rcases ha₂_disj with ha₂ | ⟨it₂, ha₂⟩
          · exact hno.1 e₂ ha₂
          · exact hno.2.1 e₂ it₂ ha₂
        · exact hnofail ⟨s, by omega, hfail⟩
  have hfail_le : failSet.card ≤ exInvSet.card := by
    have hft := genericDEPQ_failed_tas_le_extracts exec
    have h1' : failedTASCount exec = failSet.card := finRange_filter_length_eq_card pFail
    have h2' : extractCount exec = exInvSet.card := finRange_filter_length_eq_card pExInv
    omega
  have hpq_eq : pqOpCount exec = pqSet.card := finRange_filter_length_eq_card pPQ
  have hins_eq : insertCount exec = insInvSet.card := finRange_filter_length_eq_card pInsInv
  have hex_eq : extractCount exec = exInvSet.card := finRange_filter_length_eq_card pExInv
  rw [hpq_eq, hins_eq, hex_eq]
  have htot := le_trans (Finset.card_le_card hcover)
    (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left
        (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left
            (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
  omega

end Papers.arxiv_2508_13399
