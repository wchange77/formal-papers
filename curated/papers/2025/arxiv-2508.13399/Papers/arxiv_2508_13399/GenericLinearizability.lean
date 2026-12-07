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

public import Papers.arxiv_2508_13399.GenericDefs
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Trace Lifecycle & Linearization Definition for Algorithm 1 (§3.1 of `arXiv:2508.13399`)

This module establishes the trace-level lifecycle invariants for Algorithm 1 (`generic-alg`) from
`arXiv:2508.13399` (§3.1, lines 440–603) and defines the linearization function assigning timestamps
`(step, sub) : ℕ × ℕ` according to Rules L1 (`ex-lin1`) and L2 (`ins-lin1`, `ins-lin2`).
Observations 1–2, Claims 1–2, Lemma 1, and Theorem 1 are proved in
`Papers.arxiv_2508_13399.GenericLinearizabilityProof`.

## Main definitions

* `Papers.arxiv_2508_13399.GenericExec.LinEntry`: a linearized operation together with its
  timestamp `(step, sub) : ℕ × ℕ` assigned by Rules L1 (`ex-lin1`) and L2 (`ins-lin1`, `ins-lin2`).
* `Papers.arxiv_2508_13399.GenericExec.IsWinningExtract`: winning `exPQSome` step of a non-empty
  `Extract` whose subsequent `TestAndSet` succeeds (Rule L1).
* `Papers.arxiv_2508_13399.GenericExec.emitAt`: entries emitted at trace step `t`.
* `Papers.arxiv_2508_13399.GenericExec.linearization`: the sorted list of all linearized
  operations in a dual-consumer execution `exec`.

## Main results

* `Papers.arxiv_2508_13399.GenericExec.insPQ_unique_id`,
  `Papers.arxiv_2508_13399.GenericExec.exPQSome_unique_id`,
  `Papers.arxiv_2508_13399.GenericExec.exTASSucc_unique`: per-item uniqueness of insertion,
  extraction, and winning `TestAndSet`.
* `Papers.arxiv_2508_13399.GenericExec.dualConsumer_prev_ret_before`: under
  `dualConsumer = true`, distinct `Extract` operations on the same end do not overlap.
* `Papers.arxiv_2508_13399.GenericExec.linearization_pairwise_lt`: `linearization` is strictly
  ordered by `linKeyLt` on `(step, sub)`.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

namespace GenericExec

variable {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}

/-! ### Discrete Transition-Finding Helpers -/

/-- If `Q` is false at `i` and true at `j` (`i ≤ j ≤ n`), there is a first index `i ≤ s < j`
where `¬ Q s` and `Q (s + 1)`, with `¬ Q` on `[i, s]`. -/
theorem exists_first_true {n : ℕ} (Q : Fin (n + 1) → Prop)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n)
    (hi : ¬ Q ⟨i, Nat.lt_succ_of_le (le_trans hij hj)⟩)
    (hjQ : Q ⟨j, Nat.lt_succ_of_le hj⟩) :
    ∃ s : Fin n, i ≤ s.1 ∧ s.1 < j ∧
      ¬ Q ⟨s.1, Nat.lt_succ_of_lt s.2⟩ ∧ Q ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ ∧
      ∀ k : ℕ, (hk : k ≤ s.1) → i ≤ k → ¬ Q ⟨k, Nat.lt_succ_of_lt (lt_of_le_of_lt hk s.2)⟩ := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m ≤ j, i ≤ m ∧ Q ⟨m, Nat.lt_succ_of_le (le_trans hm hj)⟩ :=
    ⟨j, le_refl j, hij, hjQ⟩
  set m := Nat.find hex
  obtain ⟨hmj, him, hmQ⟩ := Nat.find_spec hex
  have hmi : i < m := Nat.lt_of_le_of_ne him fun heq =>
    hi ((Fin.ext heq : (⟨i, _⟩ : Fin (n + 1)) = ⟨m, _⟩) ▸ hmQ)
  have hs_lt : m - 1 < n := by omega
  have hmin : ∀ k < m, ∀ hk : k ≤ j, i ≤ k → ¬ Q ⟨k, Nat.lt_succ_of_le (le_trans hk hj)⟩ :=
    fun k hkm hk hki hQ => Nat.find_min hex hkm ⟨hk, hki, hQ⟩
  refine ⟨⟨m - 1, hs_lt⟩, by dsimp only; omega, by dsimp only; omega,
    hmin (m - 1) (by omega) (by omega) (by omega), ?_, fun k hks hki =>
      hmin k (by dsimp only at hks; omega) (by dsimp only at hks; omega) hki⟩
  have hm_eq : (⟨m - 1, hs_lt⟩ : Fin n).1 + 1 = m := by dsimp only; omega
  exact (Fin.ext hm_eq : (⟨(⟨m - 1, hs_lt⟩ : Fin n).1 + 1, _⟩ : Fin (n + 1)) = ⟨m, _⟩) ▸ hmQ

/-- If `Q` is false at `i` and true at `j` (`i ≤ j ≤ n`), there is a last index `i ≤ s < j`
where `¬ Q s` and `Q (s + 1)`, with `Q` holding on `[s + 1, j]`. -/
theorem exists_last_true {n : ℕ} (Q : Fin (n + 1) → Prop)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n)
    (hi : ¬ Q ⟨i, Nat.lt_succ_of_le (le_trans hij hj)⟩)
    (hjQ : Q ⟨j, Nat.lt_succ_of_le hj⟩) :
    ∃ s : Fin n, i ≤ s.1 ∧ s.1 < j ∧
      ¬ Q ⟨s.1, Nat.lt_succ_of_lt s.2⟩ ∧ Q ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ ∧
      ∀ k : ℕ, (hk : k ≤ j) → s.1 + 1 ≤ k → Q ⟨k, Nat.lt_succ_of_le (le_trans hk hj)⟩ := by
  classical
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact absurd hjQ hi
  | succ k ih =>
    by_cases hki : i ≤ k
    · by_cases hkQ : Q ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩
      · obtain ⟨s, hs1, hs2, hns, hss, hall⟩ := ih hki (Nat.le_of_succ_le hj) hi hkQ
        refine ⟨s, hs1, Nat.lt_succ_of_lt hs2, hns, hss, fun m hm hms => ?_⟩
        rcases Nat.eq_or_lt_of_le hm with rfl | hmk
        · exact hjQ
        · exact hall m (Nat.le_of_lt_succ hmk) hms
      · refine ⟨⟨k, Nat.lt_of_succ_le hj⟩, hki, Nat.lt_succ_self k, hkQ, hjQ, fun m hm hms => ?_⟩
        have : m = k + 1 := by dsimp only at hms; omega
        subst this; exact hjQ
    · have : i = k + 1 := by omega
      subst this; exact absurd hjQ hi

/-! ### Step-Effect Characterization Lemmas -/

private theorem step_mem_pq_added {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {e : End} {it : PQItem Key}
    (hnot : it ∉ s.pq e) (hmem : it ∈ s'.pq e) :
    ∃ p, a = .insPQ p e it := by
  cases h with
  | insMin p it' _ =>
    cases e
    · simp only [Function.update_self, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem'
      · exact ⟨p, rfl⟩
      · exact absurd hmem' hnot
    · simp only [Function.update_of_ne (by decide : End.max ≠ End.min)] at hmem
      exact absurd hmem hnot
  | insMax p it' _ =>
    cases e
    · simp only [Function.update_of_ne (by decide : End.min ≠ End.max)] at hmem
      exact absurd hmem hnot
    · simp only [Function.update_self, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem'
      · exact ⟨p, rfl⟩
      · exact absurd hmem' hnot
  | exPQSome _ e' _ _ _ _ =>
    by_cases hee : e = e'
    · subst hee; simp only [Function.update_self] at hmem
      exact absurd (Finset.mem_of_mem_erase hmem) hnot
    · simp only [Function.update_of_ne hee] at hmem; exact absurd hmem hnot
  | exDelete _ e' _ _ =>
    by_cases hee : e = e'.other
    · subst hee; simp only [Function.update_self, Finset.mem_filter] at hmem
      exact absurd hmem.1 hnot
    · simp only [Function.update_of_ne hee] at hmem; exact absurd hmem hnot
  | _ => exact absurd hmem hnot

private theorem step_mem_pq_removed {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {e : End} {it : PQItem Key}
    (hmem : it ∈ s.pq e) (hnot : it ∉ s'.pq e) :
    (∃ p, a = .exPQSome p e it) ∨ (∃ p it', it'.id = it.id ∧ a = .exDelete p e.other it') := by
  cases h with
  | insMin _ it' _ =>
    cases e
    · exact absurd (by simp [Function.update_self, hmem]) hnot
    · exact absurd (by simp [hmem]) hnot
  | insMax _ it' _ =>
    cases e
    · exact absurd (by simp [hmem]) hnot
    · exact absurd (by simp [Function.update_self, hmem]) hnot
  | exPQSome p e' it' _ _ _ =>
    by_cases hee : e = e'
    · subst hee
      simp only [Function.update_self, Finset.mem_erase, not_and] at hnot
      have heq : it = it' := by by_contra hne; exact hnot hne hmem
      subst heq; exact Or.inl ⟨p, rfl⟩
    · exact absurd (by simp [Function.update_of_ne hee, hmem]) hnot
  | exDelete p e' it' _ =>
    by_cases hee : e = e'.other
    · subst hee
      simp only [Function.update_self, Finset.mem_filter, not_and, not_not] at hnot
      have hid := hnot hmem
      exact Or.inr ⟨p, it', hid.symm, by simp [End.other_other]⟩
    · exact absurd (by simp [Function.update_of_ne hee, hmem]) hnot
  | _ => exact absurd hmem hnot

private theorem step_reserved_became_true {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {id : ℕ}
    (hf : s.reserved id = false) (ht : s'.reserved id = true) :
    ∃ p e it, it.id = id ∧ a = .exTASSucc p e it := by
  cases h with
  | exTASSucc p e it _ _ =>
    by_cases hid : id = it.id
    · exact ⟨p, e, it, hid.symm, rfl⟩
    · simp only [Function.update_of_ne hid] at ht
      rw [hf] at ht; exact Bool.noConfusion ht
  | _ => rw [hf] at ht; exact Bool.noConfusion ht

theorem step_completed_eq_of_ne_ret {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} (hchg : s'.completed p ≠ s.completed p) :
    ∃ resp, a = .ret p resp ∧ s'.completed p = s.completed p + 1 := by
  cases h with
  | ret q _ resp _ =>
    by_cases hpq : p = q
    · subst hpq; exact ⟨resp, rfl, by simp [Function.update_self]⟩
    · simp [Function.update_of_ne hpq] at hchg
  | _ => exact absurd rfl hchg

private theorem step_entered_exTAS {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {e : End} {it : PQItem Key}
    (hne : s.threads p ≠ .exTAS e it) (heq : s'.threads p = .exTAS e it) :
    a = .exPQSome p e it ∧ s'.completed p = s.completed p := by
  cases h with
  | exPQSome q e' it' _ _ _ =>
    by_cases hpq : p = q
    · subst hpq
      simp only [Function.update_self, GenericPhase.exTAS.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | exTASSucc q _ _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; cases wd <;> simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | invokeInsert q _ _ | invokeExtract q _ _ _ | insAlloc q _ _ | insMin q _ _ | insMax q _ _
  | exPQEmpty q _ _ _ | exTASFail q _ _ _ _ | exDelete q _ _ _ | ret q _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne

private theorem step_left_exTAS {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {e : End} {it : PQItem Key}
    (heq : s.threads p = .exTAS e it) (hne : s'.threads p ≠ .exTAS e it) :
    (a = .exTASSucc p e it ∨ a = .exTASFail p e it) ∧ s'.completed p = s.completed p := by
  cases h with
  | exTASSucc q e' it' hph _ =>
    by_cases hpq : p = q
    · subst hpq; rw [heq] at hph; cases hph; exact ⟨Or.inl rfl, rfl⟩
    · simp only [Function.update_of_ne hpq] at hne; exact absurd heq hne
  | exTASFail q e' it' hph _ =>
    by_cases hpq : p = q
    · subst hpq; rw [heq] at hph; cases hph; exact ⟨Or.inr rfl, rfl⟩
    · simp only [Function.update_of_ne hpq] at hne; exact absurd heq hne
  | invokeInsert q _ hph | invokeExtract q _ hph _ | insAlloc q _ hph | insMin q _ hph
  | insMax q _ hph | exPQEmpty q _ hph _ | exPQSome q _ _ hph _ _ | exDelete q _ _ hph
  | ret q _ _ hph =>
    have hpq : p ≠ q := by rintro rfl; rw [heq] at hph; nomatch hph
    simp only [Function.update_of_ne hpq] at hne; exact absurd heq hne

private theorem step_entered_exDel {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {e : End} {it : PQItem Key}
    (hne : s.threads p ≠ .exDel e it) (heq : s'.threads p = .exDel e it) :
    a = .exTASSucc p e it ∧ wd = true ∧ s'.completed p = s.completed p := by
  cases h with
  | exTASSucc q e' it' _ _ =>
    by_cases hpq : p = q
    · subst hpq
      cases wd
      · simp [Function.update_self] at heq
      · simp only [Function.update_self, ↓reduceIte, GenericPhase.exDel.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | invokeInsert q _ _ | invokeExtract q _ _ _ | insAlloc q _ _ | insMin q _ _ | insMax q _ _
  | exPQEmpty q _ _ _ | exPQSome q _ _ _ _ _ | exTASFail q _ _ _ _ | exDelete q _ _ _
  | ret q _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne

private theorem step_entered_insMax {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {it : PQItem Key}
    (hne : s.threads p ≠ .insMax it) (heq : s'.threads p = .insMax it) :
    a = .insPQ p .min it ∧ s'.completed p = s.completed p := by
  cases h with
  | insMin q it' _ =>
    by_cases hpq : p = q
    · subst hpq
      simp only [Function.update_self, GenericPhase.insMax.injEq] at heq
      subst heq; exact ⟨rfl, rfl⟩
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | exTASSucc q _ _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; cases wd <;> simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | invokeInsert q _ _ | invokeExtract q _ _ _ | insAlloc q _ _ | insMax q _ _
  | exPQEmpty q _ _ _ | exPQSome q _ _ _ _ _ | exTASFail q _ _ _ _ | exDelete q _ _ _
  | ret q _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne

private theorem step_entered_insMin {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {it : PQItem Key}
    (hne : s.threads p ≠ .insMin it) (heq : s'.threads p = .insMin it) :
    a = .insAlloc p it.key it.id ∧ s'.completed p = s.completed p := by
  cases h with
  | insAlloc q k _ =>
    by_cases hpq : p = q
    · subst hpq
      simp only [Function.update_self, GenericPhase.insMin.injEq] at heq
      cases heq; exact ⟨rfl, rfl⟩
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | exTASSucc q _ _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; cases wd <;> simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | invokeInsert q _ _ | invokeExtract q _ _ _ | insMin q _ _ | insMax q _ _
  | exPQEmpty q _ _ _ | exPQSome q _ _ _ _ _ | exTASFail q _ _ _ _ | exDelete q _ _ _
  | ret q _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne

theorem step_entered_returning {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {op : DEPQOp Key} {resp : DEPQResp Key}
    (hne : s.threads p ≠ .returning op resp) (heq : s'.threads p = .returning op resp) :
    s'.completed p = s.completed p ∧
    ((∃ it, op = .insert it.key ∧ resp = .insertAck ∧ a = .insPQ p .max it) ∨
     (∃ e, op = .extract e ∧ resp = .extractRet none ∧ a = .exPQEmpty p e) ∨
     (∃ e it, op = .extract e ∧ resp = .extractRet (some it.key) ∧
       (a = .exTASSucc p e it ∨ a = .exDelete p e it))) := by
  cases h with
  | insMax q it _ =>
    by_cases hpq : p = q
    · subst hpq
      simp only [Function.update_self, GenericPhase.returning.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inl ⟨it, rfl, rfl, rfl⟩⟩
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | exPQEmpty q e _ _ =>
    by_cases hpq : p = q
    · subst hpq
      simp only [Function.update_self, GenericPhase.returning.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inr (Or.inl ⟨e, rfl, rfl, rfl⟩)⟩
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | exTASSucc q e it _ _ =>
    by_cases hpq : p = q
    · subst hpq
      cases wd
      · simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte,
          GenericPhase.returning.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, Or.inr (Or.inr ⟨e, it, rfl, rfl, Or.inl rfl⟩)⟩
      · simp [Function.update_self] at heq
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | exDelete q e it _ =>
    by_cases hpq : p = q
    · subst hpq
      simp only [Function.update_self, GenericPhase.returning.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inr (Or.inr ⟨e, it, rfl, rfl, Or.inr rfl⟩)⟩
    · simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne
  | invokeInsert q _ _ | invokeExtract q _ _ _ | insAlloc q _ _ | insMin q _ _
  | exPQSome q _ _ _ _ _ | exTASFail q _ _ _ _ | ret q _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; simp [Function.update_self] at heq
    simp only [Function.update_of_ne hpq] at heq; exact absurd heq hne

/-- Phases `.exDel` and `.returning` are post-loop: once a thread enters them, it cannot leave
until executing `.ret` (which increments `completed p`). -/
@[expose]
def isPostLoop : GenericPhase Key → Prop
  | .exDel _ _ => True
  | .returning _ _ => True
  | _ => False

omit [LinearOrder Key] in
@[simp] theorem isPostLoop_exDel (e : End) (it : PQItem Key) :
    isPostLoop (GenericPhase.exDel e it) := trivial

omit [LinearOrder Key] in
@[simp] theorem isPostLoop_returning (op : DEPQOp Key) (r : DEPQResp Key) :
    isPostLoop (GenericPhase.returning op r) := trivial

private theorem step_postLoop_stays {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P}
    (hpl : isPostLoop (s.threads p)) (hcomp : s'.completed p = s.completed p) :
    isPostLoop (s'.threads p) := by
  cases h with
  | ret q _ _ hph =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self] at hcomp
    · simpa only [Function.update_of_ne hpq] using hpl
  | exDelete q _ _ _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self, isPostLoop]
    · simpa only [Function.update_of_ne hpq] using hpl
  | invokeInsert q _ hph | invokeExtract q _ hph _ | insAlloc q _ hph | insMin q _ hph
  | insMax q _ hph | exPQEmpty q _ hph _ | exPQSome q _ _ hph _ _ | exTASSucc q _ _ hph _
  | exTASFail q _ _ hph _ =>
    have hpq : p ≠ q := by rintro rfl; rw [hph] at hpl; exact hpl
    simpa only [Function.update_of_ne hpq] using hpl

/-! ### Trace-Level Lifecycle Theorems -/

/-- If `it ∈ (exec.states t).pq e`, then some step `s < t` executed `insPQ _ e it`. -/
theorem exists_insPQ_of_mem_pq (exec : GenericExec P Key wd dc)
    {t : Fin (exec.len + 1)} {e : End} {it : PQItem Key}
    (hmem : it ∈ (exec.states t).pq e) :
    ∃ (s : Fin exec.len) (p : P), s.1 < t.1 ∧ exec.actions s = .insPQ p e it := by
  have h0 : it ∉ (exec.states ⟨0, Nat.zero_lt_succ _⟩).pq e := by
    rw [exec.init_eq]; exact Finset.notMem_empty _
  obtain ⟨s, _, hslt, hns, hss, _⟩ :=
    exists_last_true (fun u => it ∈ (exec.states u).pq e) (Nat.zero_le t.1) (Nat.le_of_lt_succ t.2)
      h0 hmem
  obtain ⟨p, hp⟩ := step_mem_pq_added (exec.valid s) hns hss
  exact ⟨s, p, hslt, hp⟩

/-- If `it ∈ (exec.states t₁).pq e` and `it ∉ (exec.states t₂).pq e` (`t₁ ≤ t₂`), then some step
`t₁ ≤ s < t₂` removed `it` from `pq e` (via `exPQSome` or `exDelete`). -/
theorem exists_remove_pq (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin (exec.len + 1)} {e : End} {it : PQItem Key}
    (hle : t₁.1 ≤ t₂.1) (hmem : it ∈ (exec.states t₁).pq e)
    (hnot : it ∉ (exec.states t₂).pq e) :
    ∃ s : Fin exec.len, t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧
      ((∃ p, exec.actions s = .exPQSome p e it) ∨
       (∃ p it', it'.id = it.id ∧ exec.actions s = .exDelete p e.other it')) := by
  obtain ⟨s, hs1, hs2, hns, hss, _⟩ :=
    exists_first_true (fun u => it ∉ (exec.states u).pq e) hle (Nat.le_of_lt_succ t₂.2)
      (not_not.mpr hmem) hnot
  have hmem_s : it ∈ (exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).pq e := not_not.mp hns
  exact ⟨s, hs1, hs2, step_mem_pq_removed (exec.valid s) hmem_s hss⟩

/-- If `(exec.states t).reserved id = true`, then some step `s < t` executed `exTASSucc` on `id`. -/
theorem exists_exTASSucc_of_reserved (exec : GenericExec P Key wd dc)
    {t : Fin (exec.len + 1)} {id : ℕ} (hres : (exec.states t).reserved id = true) :
    ∃ (s : Fin exec.len) (p : P) (e : End) (it : PQItem Key),
      s.1 < t.1 ∧ it.id = id ∧ exec.actions s = .exTASSucc p e it := by
  have h0 : (exec.states ⟨0, Nat.zero_lt_succ _⟩).reserved id ≠ true := by
    rw [exec.init_eq]; simp
  obtain ⟨s, _, hslt, hns, hss, _⟩ :=
    exists_first_true (fun u => (exec.states u).reserved id = true) (Nat.zero_le t.1)
      (Nat.le_of_lt_succ t.2) h0 hres
  have hf : (exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).reserved id = false :=
    Bool.eq_false_iff.mpr hns
  obtain ⟨p, e, it, hid, ha⟩ := step_reserved_became_true (exec.valid s) hf hss
  exact ⟨s, p, e, it, hslt, hid, ha⟩

/-- At most one step in `exec` executes a successful `TestAndSet` on a given item identifier
`id`. -/
theorem exTASSucc_unique (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p₁ p₂ : P} {e₁ e₂ : End} {it₁ it₂ : PQItem Key}
    (h₁ : exec.actions t₁ = .exTASSucc p₁ e₁ it₁)
    (h₂ : exec.actions t₂ = .exTASSucc p₂ e₂ it₂)
    (hid : it₁.id = it₂.id) : t₁ = t₂ := by
  have haux : ∀ {a b : Fin exec.len} {pa pb : P} {ea eb : End} {ia ib : PQItem Key},
      exec.actions a = .exTASSucc pa ea ia → exec.actions b = .exTASSucc pb eb ib →
      ia.id = ib.id → a.1 < b.1 → False := by
    intro a b pa pb ea eb ia ib ha hb hid' hlt
    have hres_after := (step_exTASSucc_spec (ha ▸ exec.valid a)).2.2.1
    have hres_b := exec.reserved_mono (t₁ := ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩)
      (t₂ := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hlt) hres_after
    have hunres_b := (step_exTASSucc_spec (hb ▸ exec.valid b)).2.1
    rw [hid', hunres_b] at hres_b
    exact Bool.noConfusion hres_b
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux h₁ h₂ hid hlt
  · exact haux h₂ h₁ hid.symm hgt

/-- `insAlloc` allocates strictly increasing `nextId`s, so at most one step allocates `id`. -/
theorem insAlloc_unique (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p₁ p₂ : P} {k₁ k₂ : Key} {id : ℕ}
    (h₁ : exec.actions t₁ = .insAlloc p₁ k₁ id)
    (h₂ : exec.actions t₂ = .insAlloc p₂ k₂ id) : t₁ = t₂ := by
  have haux : ∀ {a b : Fin exec.len} {pa pb : P} {ka kb : Key},
      exec.actions a = .insAlloc pa ka id → exec.actions b = .insAlloc pb kb id →
      a.1 < b.1 → False := by
    intro a b pa pb ka kb ha hb hlt
    have hna := (step_insAlloc_spec (ha ▸ exec.valid a)).2.2.1
    have hnb := (step_insAlloc_spec (hb ▸ exec.valid b)).2.1
    have hmono := exec.nextId_mono (t₁ := ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩)
      (t₂ := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hlt)
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux h₁ h₂ hlt
  · exact haux h₂ h₁ hgt

private theorem completed_eq_of_const_nonret_phase (exec : GenericExec P Key wd dc)
    {p : P} {ph : GenericPhase Key} {s : Fin exec.len} {t : Fin (exec.len + 1)}
    (hslt : s.1 < t.1)
    (hall : ∀ k : ℕ, (hk : k ≤ t.1) → s.1 + 1 ≤ k →
      (exec.states ⟨k, Nat.lt_succ_of_le (le_trans hk (Nat.le_of_lt_succ t.2))⟩).threads p = ph)
    (hnonret : ∀ op r, ph ≠ .returning op r) :
    (exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).completed p = (exec.states t).completed p := by
  by_contra hne
  obtain ⟨u, hu1, hu2, hnu, huu, _⟩ :=
    exists_first_true (fun v => (exec.states v).completed p ≠
      (exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).completed p)
      (Nat.succ_le_of_lt hslt) (Nat.le_of_lt_succ t.2) (not_not.mpr rfl) (Ne.symm hne)
  obtain ⟨resp, ha_ret, _⟩ := step_completed_eq_of_ne_ret (exec.valid u) (not_not.mp hnu ▸ huu)
  have hret_ph := hall u.1 (Nat.le_of_lt hu2) hu1
  obtain ⟨op, hph_u, _⟩ := step_ret_spec (ha_ret ▸ exec.valid u)
  rw [hret_ph] at hph_u
  exact hnonret op resp hph_u

/-- Whenever a process `p` has `threads p = .exTAS e it` at configuration `t`, the last step
entering `.exTAS e it` is an `exPQSome p e it` step `s < t` with the same `completed p`. -/
theorem exists_exPQSome_of_phase_exTAS (exec : GenericExec P Key wd dc)
    {t : Fin (exec.len + 1)} {p : P} {e : End} {it : PQItem Key}
    (hph : (exec.states t).threads p = .exTAS e it) :
    ∃ s : Fin exec.len, s.1 < t.1 ∧ exec.actions s = .exPQSome p e it ∧
      (exec.states ⟨s.1, Nat.lt_succ_of_lt s.2⟩).completed p = (exec.states t).completed p ∧
      ∀ k : ℕ, (hk : k ≤ t.1) → s.1 + 1 ≤ k →
        (exec.states ⟨k, Nat.lt_succ_of_le (le_trans hk (Nat.le_of_lt_succ t.2))⟩).threads p =
          .exTAS e it := by
  have h0 : (exec.states ⟨0, Nat.zero_lt_succ _⟩).threads p ≠ .exTAS e it := by
    rw [exec.init_eq]; exact nofun
  obtain ⟨s, _, hslt, hns, hss, hall⟩ :=
    exists_last_true (fun u => (exec.states u).threads p = .exTAS e it)
      (Nat.zero_le t.1) (Nat.le_of_lt_succ t.2) h0 hph
  obtain ⟨ha, hcomp_s⟩ := step_entered_exTAS (exec.valid s) hns hss
  have hcomp_eq := exec.completed_eq_of_const_nonret_phase hslt hall (fun _ _ => nofun)
  exact ⟨s, hslt, ha, hcomp_s.symm.trans hcomp_eq, hall⟩

/-- Every `exTASSucc p e it` step at `t_tas` is preceded by an `exPQSome p e it` step `t_ex < t_tas`
of the same operation `stepOp t_ex = stepOp t_tas`. -/
theorem exists_exPQSome_before_exTASSucc (exec : GenericExec P Key wd dc)
    {t_tas : Fin exec.len} {p : P} {e : End} {it : PQItem Key}
    (htas : exec.actions t_tas = .exTASSucc p e it) :
    ∃ t_ex : Fin exec.len, t_ex.1 < t_tas.1 ∧ exec.actions t_ex = .exPQSome p e it ∧
      exec.stepOp t_ex = exec.stepOp t_tas := by
  have hph := (step_exTASSucc_spec (htas ▸ exec.valid t_tas)).1
  obtain ⟨s, hslt, ha, hcomp, _⟩ := exec.exists_exPQSome_of_phase_exTAS hph
  refine ⟨s, hslt, ha, ?_⟩
  rw [stepOp_eq_mk, stepOp_eq_mk]
  simp only [ha, htas, GenericAction.proc_exPQSome, GenericAction.proc_exTASSucc, hcomp]

/-- Every `exDelete p e it` step at `t_del` is preceded by an `exTASSucc p e it` step
`t_tas < t_del` of the same operation `stepOp t_tas = stepOp t_del`. -/
theorem exists_exTASSucc_before_exDelete (exec : GenericExec P Key wd dc)
    {t_del : Fin exec.len} {p : P} {e : End} {it : PQItem Key}
    (hdel : exec.actions t_del = .exDelete p e it) :
    ∃ t_tas : Fin exec.len, t_tas.1 < t_del.1 ∧ exec.actions t_tas = .exTASSucc p e it ∧
      exec.stepOp t_tas = exec.stepOp t_del := by
  have hph := (step_exDelete_spec (hdel ▸ exec.valid t_del)).1
  have h0 : (exec.states ⟨0, Nat.zero_lt_succ _⟩).threads p ≠ .exDel e it := by
    rw [exec.init_eq]; exact nofun
  obtain ⟨s, _, hslt, hns, hss, hall⟩ :=
    exists_last_true (fun u => (exec.states u).threads p = .exDel e it)
      (Nat.zero_le t_del.1) (Nat.le_of_lt t_del.2) h0 hph
  obtain ⟨ha, _, hcomp_s⟩ := step_entered_exDel (exec.valid s) hns hss
  have hcomp_eq := exec.completed_eq_of_const_nonret_phase (t :=
    ⟨t_del.1, Nat.lt_succ_of_lt t_del.2⟩)
    hslt hall (fun _ _ => nofun)
  refine ⟨s, hslt, ha, ?_⟩
  rw [stepOp_eq_mk, stepOp_eq_mk]
  simp only [ha, hdel, GenericAction.proc_exTASSucc, GenericAction.proc_exDelete,
    hcomp_s.symm.trans hcomp_eq]

/-- Every `insPQ p .max it` step is preceded by an `insPQ p .min it` step of the same operation. -/
theorem exists_insMin_before_insMax (exec : GenericExec P Key wd dc)
    {t_max : Fin exec.len} {p : P} {it : PQItem Key}
    (hmax : exec.actions t_max = .insPQ p .max it) :
    ∃ t_min : Fin exec.len, t_min.1 < t_max.1 ∧ exec.actions t_min = .insPQ p .min it ∧
      exec.stepOp t_min = exec.stepOp t_max := by
  have hph := (step_insMax_spec (hmax ▸ exec.valid t_max)).1
  have h0 : (exec.states ⟨0, Nat.zero_lt_succ _⟩).threads p ≠ .insMax it := by
    rw [exec.init_eq]; exact nofun
  obtain ⟨s, _, hslt, hns, hss, hall⟩ :=
    exists_last_true (fun u => (exec.states u).threads p = .insMax it)
      (Nat.zero_le t_max.1) (Nat.le_of_lt t_max.2) h0 hph
  obtain ⟨ha, hcomp_s⟩ := step_entered_insMax (exec.valid s) hns hss
  have hcomp_eq := exec.completed_eq_of_const_nonret_phase (t :=
    ⟨t_max.1, Nat.lt_succ_of_lt t_max.2⟩)
    hslt hall (fun _ _ => nofun)
  refine ⟨s, hslt, ha, ?_⟩
  rw [stepOp_eq_mk, stepOp_eq_mk]
  simp only [ha, hmax, GenericAction.proc_insPQ, hcomp_s.symm.trans hcomp_eq]

/-- Every `insPQ p .min it` step is preceded by an `insAlloc p it.key it.id` step of the same
operation. -/
theorem exists_insAlloc_before_insMin (exec : GenericExec P Key wd dc)
    {t_min : Fin exec.len} {p : P} {it : PQItem Key}
    (hmin : exec.actions t_min = .insPQ p .min it) :
    ∃ t_alloc : Fin exec.len, t_alloc.1 < t_min.1 ∧
      exec.actions t_alloc = .insAlloc p it.key it.id ∧
      exec.stepOp t_alloc = exec.stepOp t_min := by
  have hph := (step_insMin_spec (hmin ▸ exec.valid t_min)).1
  have h0 : (exec.states ⟨0, Nat.zero_lt_succ _⟩).threads p ≠ .insMin it := by
    rw [exec.init_eq]; exact nofun
  obtain ⟨s, _, hslt, hns, hss, hall⟩ :=
    exists_last_true (fun u => (exec.states u).threads p = .insMin it)
      (Nat.zero_le t_min.1) (Nat.le_of_lt t_min.2) h0 hph
  obtain ⟨ha, hcomp_s⟩ := step_entered_insMin (exec.valid s) hns hss
  have hcomp_eq := exec.completed_eq_of_const_nonret_phase (t :=
    ⟨t_min.1, Nat.lt_succ_of_lt t_min.2⟩)
    hslt hall (fun _ _ => nofun)
  refine ⟨s, hslt, ha, ?_⟩
  rw [stepOp_eq_mk, stepOp_eq_mk]
  simp only [ha, hmin, GenericAction.proc_insAlloc, GenericAction.proc_insPQ,
    hcomp_s.symm.trans hcomp_eq]

/-- Once a thread enters `.exDel` or `.returning` (a post-loop phase), it remains in a post-loop
phase at every subsequent configuration until `completed p` changes. -/
theorem postLoop_persists (exec : GenericExec P Key wd dc) {p : P}
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1)
    (hpl : isPostLoop ((exec.states t₁).threads p))
    (hcomp : (exec.states t₂).completed p = (exec.states t₁).completed p) :
    isPostLoop ((exec.states t₂).threads p) := by
  rcases t₁ with ⟨i, hi⟩
  rcases t₂ with ⟨j, hj⟩
  dsimp only at hle hpl hcomp ⊢
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact hpl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hpl
    · have hk : k < exec.len := Nat.lt_of_succ_lt_succ hj
      have h1 := exec.completed_mono p (t₁ := ⟨i, hi⟩) (t₂ := ⟨k, Nat.lt_succ_of_lt hk⟩)
        (Nat.le_of_lt_succ hlt)
      have h2 := exec.completed_mono p (t₁ := ⟨k, Nat.lt_succ_of_lt hk⟩) (t₂ := ⟨k + 1, hj⟩)
        (Nat.le_succ k)
      have hck : (exec.states ⟨k, Nat.lt_succ_of_lt hk⟩).completed p =
          (exec.states ⟨i, hi⟩).completed p := by omega
      have hck1 : (exec.states ⟨k + 1, hj⟩).completed p =
          (exec.states ⟨k, Nat.lt_succ_of_lt hk⟩).completed p := by omega
      exact step_postLoop_stays (exec.valid ⟨k, hk⟩)
        (ih (Nat.lt_succ_of_lt hk) (Nat.le_of_lt_succ hlt) hck) hck1

private theorem step_left_insMax_isPostLoop {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {it : PQItem Key}
    (heq : s.threads p = .insMax it) (hne : s'.threads p ≠ .insMax it) :
    isPostLoop (s'.threads p) := by
  cases h with
  | insMax q _ _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self, isPostLoop]
    · simp [Function.update_of_ne hpq, heq] at hne
  | invokeInsert q _ hph | invokeExtract q _ hph _ | insAlloc q _ hph | insMin q _ hph
  | exPQEmpty q _ hph _ | exPQSome q _ _ hph _ _ | exTASSucc q _ _ hph _ | exTASFail q _ _ hph _
  | exDelete q _ _ hph | ret q _ _ hph =>
    have hpq : p ≠ q := by rintro rfl; rw [heq] at hph; nomatch hph
    simp [Function.update_of_ne hpq, heq] at hne

private theorem step_activeExtract_persists {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} {e : End}
    (hact : (s.threads p).isActiveExtract e) (hcomp : s'.completed p = s.completed p) :
    (s'.threads p).isActiveExtract e := by
  cases h with
  | ret q _ _ _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self] at hcomp
    · simpa only [Function.update_of_ne hpq] using hact
  | invokeInsert q _ hph | invokeExtract q _ hph _ | insAlloc q _ hph | insMin q _ hph
  | insMax q _ hph =>
    have hpq : p ≠ q := by rintro rfl; rw [hph] at hact; exact hact
    simpa only [Function.update_of_ne hpq] using hact
  | exPQEmpty q e' hph _ | exPQSome q e' _ hph _ _ | exTASFail q e' _ hph _
  | exDelete q e' _ hph =>
    by_cases hpq : p = q
    · subst hpq; rw [hph] at hact
      simpa [Function.update_self] using hact
    · simpa only [Function.update_of_ne hpq] using hact
  | exTASSucc q e' _ hph _ =>
    by_cases hpq : p = q
    · subst hpq; rw [hph] at hact
      cases wd <;> simpa [Function.update_self] using hact
    · simpa only [Function.update_of_ne hpq] using hact

/-- An operation performs at most one `insPQ` on a given end `e` (and an item `id` is inserted into
`pq e` at most once across the entire execution). -/
theorem insPQ_unique_id (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p₁ p₂ : P} {e : End} {it₁ it₂ : PQItem Key}
    (h₁ : exec.actions t₁ = .insPQ p₁ e it₁)
    (h₂ : exec.actions t₂ = .insPQ p₂ e it₂)
    (hid : it₁.id = it₂.id) : t₁ = t₂ := by
  have haux : ∀ {a b : Fin exec.len} {pa pb : P} {ia ib : PQItem Key},
      exec.actions a = .insPQ pa e ia → exec.actions b = .insPQ pb e ib →
      ia.id = ib.id → a.1 < b.1 → False := by
    intro a b pa pb ia ib ha hb hid' hlt
    cases e
    · obtain ⟨ta, _, ha_alloc, hso_a⟩ := exec.exists_insAlloc_before_insMin ha
      obtain ⟨tb, _, hb_alloc, hso_b⟩ := exec.exists_insAlloc_before_insMin hb
      have htab : ta = tb := exec.insAlloc_unique ha_alloc (hid' ▸ hb_alloc)
      subst htab
      have hso_eq : exec.stepOp a = exec.stepOp b := hso_a.symm.trans hso_b
      have hpeq : pa = pb := by
        have := congrArg OpId.proc hso_eq
        simpa [ha, hb] using this
      subst hpeq
      have hcomp_eq : (exec.states ⟨a.1, Nat.lt_succ_of_lt a.2⟩).completed pa =
          (exec.states ⟨b.1, Nat.lt_succ_of_lt b.2⟩).completed pa := by
        have := congrArg OpId.idx hso_eq
        simpa [ha, hb] using this
      have hspec_a := step_insMin_spec (ha ▸ exec.valid a)
      have hph_b := (step_insMin_spec (hb ▸ exec.valid b)).1
      obtain ⟨u, hu1, hu2, hnu, huu, _⟩ :=
        exists_first_true (fun v => (exec.states v).threads pa ≠ .insMax ia)
          (Nat.succ_le_of_lt hlt) (Nat.le_of_lt b.2) (not_not.mpr hspec_a.2.1)
          (by rw [hph_b]; exact nofun)
      have hpl_u1 := step_left_insMax_isPostLoop (exec.valid u) (not_not.mp hnu) huu
      have hcomp_u1 : (exec.states ⟨b.1, Nat.lt_succ_of_lt b.2⟩).completed pa =
          (exec.states ⟨u.1 + 1, Nat.succ_lt_succ u.2⟩).completed pa := by
        have h1 := exec.completed_mono pa (t₁ := ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩)
          (t₂ := ⟨u.1 + 1, Nat.succ_lt_succ u.2⟩) (by dsimp only; omega)
        have h2 := exec.completed_mono pa (t₁ := ⟨u.1 + 1, Nat.succ_lt_succ u.2⟩)
          (t₂ := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hu2)
        have hca := hspec_a.2.2.2
        omega
      have hpl_b := exec.postLoop_persists (t₁ := ⟨u.1 + 1, Nat.succ_lt_succ u.2⟩)
        (t₂ := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hu2) hpl_u1 hcomp_u1
      rw [hph_b] at hpl_b; exact hpl_b
    · obtain ⟨tma, _, ha_min, hso_ma⟩ := exec.exists_insMin_before_insMax ha
      obtain ⟨tmb, _, hb_min, hso_mb⟩ := exec.exists_insMin_before_insMax hb
      obtain ⟨ta, _, ha_alloc, hso_a⟩ := exec.exists_insAlloc_before_insMin ha_min
      obtain ⟨tb, _, hb_alloc, hso_b⟩ := exec.exists_insAlloc_before_insMin hb_min
      have htab : ta = tb := exec.insAlloc_unique ha_alloc (hid' ▸ hb_alloc)
      subst htab
      have hso_eq : exec.stepOp a = exec.stepOp b :=
        hso_ma.symm.trans (hso_a.symm.trans (hso_b.trans hso_mb))
      have hpeq : pa = pb := by
        have := congrArg OpId.proc hso_eq
        simpa [ha, hb] using this
      subst hpeq
      have hcomp_eq : (exec.states ⟨a.1, Nat.lt_succ_of_lt a.2⟩).completed pa =
          (exec.states ⟨b.1, Nat.lt_succ_of_lt b.2⟩).completed pa := by
        have := congrArg OpId.idx hso_eq
        simpa [ha, hb] using this
      have hspec_a := step_insMax_spec (ha ▸ exec.valid a)
      have hph_b := (step_insMax_spec (hb ▸ exec.valid b)).1
      have hpl_a1 : isPostLoop ((exec.states ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩).threads pa) := by
        rw [hspec_a.2.1]; trivial
      have hca := hspec_a.2.2.2
      have hpl_b := exec.postLoop_persists (t₁ := ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩)
        (t₂ := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hlt) hpl_a1 (by omega)
      rw [hph_b] at hpl_b; exact hpl_b
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux h₁ h₂ hid hlt
  · exact haux h₂ h₁ hid.symm hgt

/-- An item `it` can be extracted via `exPQSome` from `pq e` at most once across `exec`
(since it is inserted into `pq e` at most once). -/
theorem exPQSome_unique_id (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p₁ p₂ : P} {e : End} {it₁ it₂ : PQItem Key}
    (h₁ : exec.actions t₁ = .exPQSome p₁ e it₁)
    (h₂ : exec.actions t₂ = .exPQSome p₂ e it₂)
    (hid : it₁.id = it₂.id) : t₁ = t₂ := by
  have haux : ∀ {a b : Fin exec.len} {pa pb : P} {ia ib : PQItem Key},
      exec.actions a = .exPQSome pa e ia → exec.actions b = .exPQSome pb e ib →
      ia.id = ib.id → a.1 < b.1 → False := by
    intro a b pa pb ia ib ha hb hid' hlt
    have hspec_a := step_exPQSome_spec (ha ▸ exec.valid a)
    have hmem_a := hspec_a.2.1
    have hnot_a1 : ∀ y ∈ (exec.states ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩).pq e, y.id ≠ ia.id := by
      have huniq := (exec.itemInv ⟨a.1, Nat.lt_succ_of_lt a.2⟩).pq_id_uniq e
      rw [hspec_a.2.2.2.1]
      intro y hy hyid
      rw [Finset.mem_erase] at hy
      exact hy.1 (huniq y ia hy.2 hmem_a hyid)
    have hmem_b := (step_exPQSome_spec (hb ▸ exec.valid b)).2.1
    obtain ⟨sa, _, hsa_lt, hsa_ins⟩ := exec.exists_insPQ_of_mem_pq hmem_a
    have hnot_ib : ib ∉ (exec.states ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩).pq e :=
      fun hm => hnot_a1 ib hm hid'.symm
    obtain ⟨sb, hsb1, _, hns, hss, _⟩ :=
      exists_first_true (fun u => ib ∈ (exec.states u).pq e)
        (Nat.succ_le_of_lt hlt) (Nat.le_of_lt b.2) hnot_ib hmem_b
    obtain ⟨_, hsb_ins⟩ := step_mem_pq_added (exec.valid sb) hns hss
    have heq_s := exec.insPQ_unique_id hsa_ins hsb_ins hid'
    have hval : sa.1 = sb.1 := congrArg Fin.val heq_s
    dsimp only at hsa_lt
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux h₁ h₂ hid hlt
  · exact haux h₂ h₁ hid.symm hgt

/-- No operation executes `exPQEmpty` or `exPQSome` after an `exPQEmpty` or `exTASSucc` step of the
same operation. -/
theorem no_extract_step_after_postLoop (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p : P}
    (hpl : isPostLoop ((exec.states ⟨t₁.1 + 1, Nat.succ_lt_succ t₁.2⟩).threads p))
    (hcomp₁ : (exec.states ⟨t₁.1 + 1, Nat.succ_lt_succ t₁.2⟩).completed p =
      (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).completed p)
    (hlt : t₁.1 < t₂.1) :
    (∀ e, exec.actions t₂ ≠ .exPQEmpty p e) ∧
    (∀ e it, exec.actions t₂ ≠ .exPQSome p e it) ∧
    (∀ e it, exec.actions t₂ ≠ .exTASSucc p e it) := by
  have hpl₂ := exec.postLoop_persists (t₁ := ⟨t₁.1 + 1, Nat.succ_lt_succ t₁.2⟩)
    (t₂ := ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩) (Nat.succ_le_of_lt hlt) hpl hcomp₁.symm
  refine ⟨fun e ha => ?_, fun e it ha => ?_, fun e it ha => ?_⟩
  · have hph := (step_exPQEmpty_spec (ha ▸ exec.valid t₂)).1; rw [hph] at hpl₂; exact hpl₂
  · have hph := (step_exPQSome_spec (ha ▸ exec.valid t₂)).1; rw [hph] at hpl₂; exact hpl₂
  · have hph := (step_exTASSucc_spec (ha ▸ exec.valid t₂)).1; rw [hph] at hpl₂; exact hpl₂

/-- If an `Extract` executes `exPQSome p e it` at `t₁` and later executes a step at `t₂ > t₁` in
the same operation while no longer in `.exTAS e it`, then `it.id` is already reserved at `t₂`. -/
theorem reserved_before_next_extract_or_ret (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin exec.len} {p : P} {e : End} {it : PQItem Key}
    (h₁ : exec.actions t₁ = .exPQSome p e it)
    (hlt : t₁.1 < t₂.1)
    (hne_tas : (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).threads p ≠ .exTAS e it) :
    (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).reserved it.id = true := by
  have hph₁ := (step_exPQSome_spec (h₁ ▸ exec.valid t₁)).2.2.2.2.1
  obtain ⟨s, hs1, hs2, hns, hss, _⟩ :=
    exists_first_true (fun u => (exec.states u).threads p ≠ .exTAS e it)
      (Nat.succ_le_of_lt hlt) (Nat.le_of_lt t₂.2) (not_not.mpr hph₁) hne_tas
  obtain ⟨ha_tas | ha_tas, _⟩ := step_left_exTAS (exec.valid s) (not_not.mp hns) hss
  · exact exec.reserved_mono (Nat.succ_le_of_lt hs2)
      (step_exTASSucc_spec (ha_tas ▸ exec.valid s)).2.2.1
  · exact exec.reserved_mono (Nat.le_of_lt hs2)
      (step_exTASFail_spec (ha_tas ▸ exec.valid s)).2.1

/-- Under `dualConsumer = true`, if two distinct `Extract` operations on the same end `e` execute
steps `t₁ < t₂` while active in `Extract(e)`, then the first operation already executed `ret`
strictly before `t₂`. -/
theorem dualConsumer_prev_ret_before (exec : GenericExec P Key wd true)
    {t₁ t₂ : Fin exec.len} {e : End}
    (hact₁ : ((exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).threads
      (exec.actions t₁).proc).isActiveExtract e)
    (hact₂ : ((exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).threads
      (exec.actions t₂).proc).isActiveExtract e)
    (hlt : t₁.1 < t₂.1) (hne_op : exec.stepOp t₁ ≠ exec.stepOp t₂) :
    ∃ (t_ret : Fin exec.len) (resp : DEPQResp Key),
      t₁.1 ≤ t_ret.1 ∧ t_ret.1 < t₂.1 ∧
      exec.actions t_ret = .ret (exec.actions t₁).proc resp ∧
      exec.stepOp t_ret = exec.stepOp t₁ := by
  set p₁ := (exec.actions t₁).proc
  set p₂ := (exec.actions t₂).proc
  have hcomp_chg : (exec.states ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).completed p₁ ≠
      (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).completed p₁ := by
    intro hsame
    have hstay : ∀ k : ℕ, (hk : k ≤ t₂.1) → t₁.1 ≤ k →
        ((exec.states ⟨k, Nat.lt_succ_of_le (le_trans hk (Nat.le_of_lt t₂.2))⟩).threads
          p₁).isActiveExtract e := by
      intro k hk hge
      induction k with
      | zero =>
        have : t₁.1 = 0 := by omega
        have hfin : (⟨0, Nat.lt_succ_of_le (le_trans hk (Nat.le_of_lt t₂.2))⟩ :
            Fin (exec.len + 1)) = ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩ := Fin.ext this.symm
        rw [hfin]; exact hact₁
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le hge with heq | hm_lt
        · have hfin : (⟨m + 1, Nat.lt_succ_of_le (le_trans hk (Nat.le_of_lt t₂.2))⟩ :
              Fin (exec.len + 1)) = ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩ := Fin.ext heq.symm
          rw [hfin]; exact hact₁
        · have hm_lt_len : m < exec.len := lt_of_lt_of_le hk (Nat.le_of_lt t₂.2)
          have hprev := ih (Nat.le_of_succ_le hk) (Nat.le_of_lt_succ hm_lt)
          have hcm : (exec.states ⟨m + 1, Nat.succ_lt_succ hm_lt_len⟩).completed p₁ =
              (exec.states ⟨m, Nat.lt_succ_of_lt hm_lt_len⟩).completed p₁ := by
            have h1 := exec.completed_mono p₁ (t₁ := ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩)
              (t₂ := ⟨m, Nat.lt_succ_of_lt hm_lt_len⟩) (Nat.le_of_lt_succ hm_lt)
            have h2 := exec.completed_mono p₁ (t₁ := ⟨m, Nat.lt_succ_of_lt hm_lt_len⟩)
              (t₂ := ⟨m + 1, Nat.succ_lt_succ hm_lt_len⟩) (Nat.le_succ m)
            have h3 := exec.completed_mono p₁ (t₁ := ⟨m + 1, Nat.succ_lt_succ hm_lt_len⟩)
              (t₂ := ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩) hk
            omega
          exact step_activeExtract_persists (exec.valid ⟨m, hm_lt_len⟩) hprev hcm
    have hact₁_at_t₂ := hstay t₂.1 (le_refl _) (Nat.le_of_lt hlt)
    have hpeq : p₁ = p₂ :=
      (exec.dualConsumerInv ⟨t₂.1, Nat.lt_succ_of_lt t₂.2⟩).proc_eq hact₁_at_t₂ hact₂
    apply hne_op
    exact OpId.ext hpeq (by
      rw [stepOp_idx, stepOp_idx]; change (exec.states _).completed p₁ =
        (exec.states _).completed p₂
      rw [← hpeq, hsame])
  obtain ⟨u, hu1, hu2, hnu, huu, _⟩ :=
    exists_first_true (fun v => (exec.states v).completed p₁ ≠
      (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).completed p₁)
      (Nat.le_of_lt hlt) (Nat.le_of_lt t₂.2) (not_not.mpr rfl) hcomp_chg
  have hcu : (exec.states ⟨u.1, Nat.lt_succ_of_lt u.2⟩).completed p₁ =
      (exec.states ⟨t₁.1, Nat.lt_succ_of_lt t₁.2⟩).completed p₁ := not_not.mp hnu
  obtain ⟨resp, ha_ret, _⟩ := step_completed_eq_of_ne_ret (exec.valid u) (hcu ▸ huu)
  refine ⟨u, resp, hu1, hu2, ha_ret, OpId.ext ?_ ?_⟩
  · simp only [stepOp_proc, ha_ret, GenericAction.proc_ret]; rfl
  · simp only [stepOp_idx, ha_ret, GenericAction.proc_ret]; exact hcu

/-! ### Exact Linearization Rules L1, L2a, L2b (`main.tex:465-479`) -/

/-- A single entry in the linearization of a dual-consumer execution `exec`. -/
structure LinEntry (P Key : Type u) where
  /-- Operation identifier `(proc, idx)`. -/
  opId : OpId P
  /-- Invoked DEPQ operation. -/
  op : DEPQOp Key
  /-- Linearized response. -/
  res : DEPQResp Key
  /-- Trace step index `t` of the linearization point. -/
  step : ℕ
  /-- Tie-breaker (`0` for L2b `Insert` placed immediately before its `ExtractMin`; `1` else). -/
  sub : ℕ
  /-- Underlying item (present for `Insert` and non-empty `Extract`; `none` for empty `Extract`). -/
  item : Option (PQItem Key)
  deriving @[expose] DecidableEq

/-- The `OpCall` carried by a `LinEntry`. -/
@[expose]
def LinEntry.toOpCall (e : LinEntry P Key) :
    OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key) :=
  ⟨e.opId.proc, (), e.op, e.res⟩

omit [DecidableEq P] [LinearOrder Key] in
@[simp] theorem LinEntry.toOpCall_proc (e : LinEntry P Key) :
    e.toOpCall.proc = e.opId.proc := rfl
omit [DecidableEq P] [LinearOrder Key] in
@[simp] theorem LinEntry.toOpCall_obj (e : LinEntry P Key) : e.toOpCall.obj = () := rfl
omit [DecidableEq P] [LinearOrder Key] in
@[simp] theorem LinEntry.toOpCall_op (e : LinEntry P Key) : e.toOpCall.op = e.op := rfl
omit [DecidableEq P] [LinearOrder Key] in
@[simp] theorem LinEntry.toOpCall_res (e : LinEntry P Key) : e.toOpCall.res = e.res := rfl

omit [DecidableEq P] [LinearOrder Key] in
theorem LinEntry.toOpCall_eq_of_fields {e : LinEntry P Key}
    {c : OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)}
    (hp : e.opId.proc = c.proc) (hop : e.op = c.op) (hres : e.res = c.res) :
    e.toOpCall = c := by
  rcases c with ⟨_, ⟨⟩, _, _⟩
  dsimp only at hp hop hres
  subst hp hop hres
  rfl

/-- Timestamp `(step, sub) : ℕ × ℕ` of a `LinEntry`. -/
@[expose]
def LinEntry.key (e : LinEntry P Key) : ℕ × ℕ :=
  (e.step, e.sub)

omit [DecidableEq P] [LinearOrder Key] in
@[simp] theorem LinEntry.key_fst (e : LinEntry P Key) : e.key.1 = e.step := rfl
omit [DecidableEq P] [LinearOrder Key] in
@[simp] theorem LinEntry.key_snd (e : LinEntry P Key) : e.key.2 = e.sub := rfl

/-- Whether step `t` is the winning `exPQSome` of a linearized non-empty `Extract` (Rule L1). -/
@[expose]
def IsWinningExtract (exec : GenericExec P Key wd dc) (t : Fin exec.len)
    (p : P) (e : End) (it : PQItem Key) : Prop :=
  exec.actions t = .exPQSome p e it ∧
    ∃ t_tas : Fin exec.len, exec.actions t_tas = .exTASSucc p e it ∧
      exec.stepOp t_tas = exec.stepOp t

/-- Whether `it` was inserted into `MaxPQ` strictly before step `k`. -/
@[expose]
def HasInsMaxBefore (exec : GenericExec P Key wd dc) (it : PQItem Key) (k : ℕ) : Prop :=
  ∃ (t_max : Fin exec.len) (q : P), t_max.1 < k ∧ exec.actions t_max = .insPQ q .max it

/-- Whether a winning `ExtractMin` removed `it` from `MinPQ` strictly before step `k`. -/
@[expose]
def HasWinningMinExtractBefore (exec : GenericExec P Key wd dc) (it : PQItem Key) (k : ℕ) : Prop :=
  ∃ (t_ex : Fin exec.len) (q : P), t_ex.1 < k ∧ exec.IsWinningExtract t_ex q .min it

/-- Entries emitted at step `t` according to Rules L1, L2a, and L2b (`main.tex:465-479`). -/
noncomputable def emitAt (exec : GenericExec P Key wd dc) (t : Fin exec.len) :
    List (LinEntry P Key) := by
  classical
  exact match exec.actions t with
  | .exPQEmpty _ e =>
    [⟨exec.stepOp t, .extract e, .extractRet none, t.1, 1, none⟩]
  | .exPQSome p e it =>
    if ∃ t_tas : Fin exec.len, exec.actions t_tas = .exTASSucc p e it ∧
        exec.stepOp t_tas = exec.stepOp t then
      let exEntry : LinEntry P Key :=
        ⟨exec.stepOp t, .extract e, .extractRet (some it.key), t.1, 1, some it⟩
      if e = .min ∧ ¬ exec.HasInsMaxBefore it t.1 then
        if hmin : ∃ (s : Fin exec.len) (q : P), exec.actions s = .insPQ q .min it then
          let insEntry : LinEntry P Key :=
            ⟨exec.stepOp hmin.choose, .insert it.key, .insertAck, t.1, 0, some it⟩
          [insEntry, exEntry]
        else
          [exEntry]
      else
        [exEntry]
    else []
  | .insPQ _ .max it =>
    if exec.HasWinningMinExtractBefore it t.1 then []
    else [⟨exec.stepOp t, .insert it.key, .insertAck, t.1, 1, some it⟩]
  | _ => []

/-- The complete linearization of `exec` in strict linearization order (Rules L1, L2a, L2b). -/
@[expose]
noncomputable def linearization (exec : GenericExec P Key wd dc) : List (LinEntry P Key) :=
  (List.finRange exec.len).flatMap (exec.emitAt)

/-- Every entry emitted at step `t` has `entry.step = t.1`. -/
theorem emitAt_step_eq (exec : GenericExec P Key wd dc) {t : Fin exec.len}
    {entry : LinEntry P Key} (hmem : entry ∈ exec.emitAt t) :
    entry.step = t.1 := by
  unfold emitAt at hmem
  cases hact : exec.actions t with
  | exPQEmpty p e =>
    simp only [hact, List.mem_singleton] at hmem
    subst hmem; rfl
  | exPQSome p e it =>
    simp only [hact] at hmem
    split_ifs at hmem with hwin he hmin
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> rfl
    · simp only [List.mem_singleton] at hmem; subst hmem; rfl
    · simp only [List.mem_singleton] at hmem; subst hmem; rfl
    · simp at hmem
  | insPQ p e it =>
    cases e
    · simp [hact] at hmem
    · simp only [hact] at hmem
      split_ifs at hmem with hwin
      · simp at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; rfl
  | invoke _ _ | insAlloc _ _ _ | exTASSucc _ _ _ | exTASFail _ _ _
  | exDelete _ _ _ | ret _ _ =>
    simp [hact] at hmem

/-- Entries emitted at the same step are strictly ordered by `linKeyLt`. -/
theorem emitAt_pairwise_lt (exec : GenericExec P Key wd dc) (t : Fin exec.len) :
    (exec.emitAt t).Pairwise (fun a b => linKeyLt a.key b.key) := by
  unfold emitAt
  cases hact : exec.actions t with
  | exPQEmpty p e => simp
  | exPQSome p e it =>
    simp only
    split_ifs with hwin he hmin
    · simp [linKeyLt_iff]
    · simp
    · simp
    · simp
  | insPQ p e it =>
    cases e
    · simp
    · simp only
      split_ifs <;> simp
  | invoke _ _ | insAlloc _ _ _ | exTASSucc _ _ _ | exTASFail _ _ _
  | exDelete _ _ _ | ret _ _ =>
    simp

/-- Characterization of membership in `exec.emitAt t` by the three linearization rules
(L1 empty, L1 non-empty, L2b paired with `ExtractMin`, and L2a at `MaxPQ.Insert`). -/
theorem mem_emitAt_iff (exec : GenericExec P Key wd dc) {t : Fin exec.len}
    {entry : LinEntry P Key} :
    entry ∈ exec.emitAt t ↔
      (∃ p e, exec.actions t = .exPQEmpty p e ∧
        entry = ⟨exec.stepOp t, .extract e, .extractRet none, t.1, 1, none⟩) ∨
      (∃ p e it, exec.IsWinningExtract t p e it ∧
        entry = ⟨exec.stepOp t, .extract e, .extractRet (some it.key), t.1, 1, some it⟩) ∨
      (∃ p it t_min q, exec.IsWinningExtract t p .min it ∧ ¬ exec.HasInsMaxBefore it t.1 ∧
        t_min.1 < t.1 ∧ exec.actions t_min = .insPQ q .min it ∧
        entry = ⟨exec.stepOp t_min, .insert it.key, .insertAck, t.1, 0, some it⟩) ∨
      (∃ p it, exec.actions t = .insPQ p .max it ∧ ¬ exec.HasWinningMinExtractBefore it t.1 ∧
        entry = ⟨exec.stepOp t, .insert it.key, .insertAck, t.1, 1, some it⟩) := by
  constructor
  · intro hmem
    unfold emitAt at hmem
    cases hact : exec.actions t with
    | exPQEmpty p e =>
      simp only [hact, List.mem_singleton] at hmem
      exact Or.inl ⟨p, e, rfl, hmem⟩
    | exPQSome p e it =>
      simp only [hact] at hmem
      split_ifs at hmem with hwin he hmin
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · rcases he with ⟨rfl, hno⟩
          have hmem_min : it ∈ (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).pq .min :=
            (step_exPQSome_spec (hact ▸ exec.valid t)).2.1
          obtain ⟨s, q, hslt, hsins⟩ := exec.exists_insPQ_of_mem_pq hmem_min
          obtain ⟨q', hsins'⟩ := hmin.choose_spec
          have hseq : hmin.choose = s := exec.insPQ_unique_id hsins' hsins rfl
          exact Or.inr (Or.inr (Or.inl
            ⟨p, it, hmin.choose, q', ⟨hact, hwin⟩, hno, hseq ▸ hslt, hsins', rfl⟩))
        · exact Or.inr (Or.inl ⟨p, e, it, ⟨hact, hwin⟩, rfl⟩)
      · simp only [List.mem_singleton] at hmem
        exact Or.inr (Or.inl ⟨p, e, it, ⟨hact, hwin⟩, hmem⟩)
      · simp only [List.mem_singleton] at hmem
        exact Or.inr (Or.inl ⟨p, e, it, ⟨hact, hwin⟩, hmem⟩)
      · simp at hmem
    | insPQ p e it =>
      cases e
      · simp [hact] at hmem
      · simp only [hact] at hmem
        split_ifs at hmem with hwin
        · simp at hmem
        · simp only [List.mem_singleton] at hmem
          exact Or.inr (Or.inr (Or.inr ⟨p, it, rfl, hwin, hmem⟩))
    | invoke _ _ | insAlloc _ _ _ | exTASSucc _ _ _ | exTASFail _ _ _
    | exDelete _ _ _ | ret _ _ =>
      simp [hact] at hmem
  · rintro (⟨p, e, hact, rfl⟩ | ⟨p, e, it, ⟨hact, hwin⟩, rfl⟩ |
            ⟨p, it, t_min, q, ⟨hact, hwin⟩, hno, _, hins, rfl⟩ |
            ⟨p, it, hact, hno, rfl⟩)
    · unfold emitAt; simp [hact]
    · unfold emitAt
      simp only [hact, hwin, ↓reduceIte]
      split_ifs <;> simp
    · unfold emitAt
      have hmin : ∃ (s : Fin exec.len) (q : P), exec.actions s = .insPQ q .min it :=
        ⟨t_min, q, hins⟩
      simp only [hact, hwin, hno, hmin, ↓reduceIte, ↓reduceDIte, not_false_eq_true, and_self,
        List.mem_cons]
      left
      obtain ⟨q', hins'⟩ := hmin.choose_spec
      have ht_eq : t_min = hmin.choose := exec.insPQ_unique_id hins hins' rfl
      rw [ht_eq]
    · unfold emitAt; simp [hact, hno]

/-- Membership in `exec.linearization` is membership in `exec.emitAt t` for some step `t`. -/
theorem mem_linearization_iff (exec : GenericExec P Key wd dc) {entry : LinEntry P Key} :
    entry ∈ exec.linearization ↔ ∃ t : Fin exec.len, entry ∈ exec.emitAt t := by
  simp [linearization, List.mem_flatMap, List.mem_finRange]

/-- `exec.linearization` is strictly ordered by `linKeyLt` on `(step, sub)`. -/
theorem linearization_pairwise_lt (exec : GenericExec P Key wd dc) :
    exec.linearization.Pairwise (fun a b => linKeyLt a.key b.key) := by
  have hfin : (List.finRange exec.len).Pairwise (fun t₁ t₂ : Fin exec.len => t₁.1 < t₂.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  have hflat : ∀ (l : List (Fin exec.len)),
      l.Pairwise (fun t₁ t₂ : Fin exec.len => t₁.1 < t₂.1) →
      (l.flatMap exec.emitAt).Pairwise (fun a b => linKeyLt a.key b.key) := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      rw [List.pairwise_cons] at hl
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨exec.emitAt_pairwise_lt t, ih hl.2, ?_⟩
      intro a ha b hb
      rw [List.mem_flatMap] at hb
      obtain ⟨t', ht'_mem, hb'⟩ := hb
      have hlt : t.1 < t'.1 := hl.1 t' ht'_mem
      left
      change a.step < b.step
      rw [exec.emitAt_step_eq ha, exec.emitAt_step_eq hb']
      exact hlt
  exact hflat _ hfin

/-- Whenever `exec` executes `.ret p resp` at step `t_ret`, some earlier step `s < t_ret` of the
same operation entered `.returning op resp` (via `insPQ p .max`, `exPQEmpty`, `exTASSucc`, or
`exDelete`). -/
theorem exists_returning_cause (exec : GenericExec P Key wd dc)
    {t_ret : Fin exec.len} {p : P} {resp : DEPQResp Key}
    (hret : exec.actions t_ret = .ret p resp) :
    ∃ (op : DEPQOp Key) (s : Fin exec.len), s.1 < t_ret.1 ∧
      exec.stepOp s = exec.stepOp t_ret ∧
      ((∃ it, op = .insert it.key ∧ resp = .insertAck ∧ exec.actions s = .insPQ p .max it) ∨
       (∃ e, op = .extract e ∧ resp = .extractRet none ∧ exec.actions s = .exPQEmpty p e) ∨
       (∃ e it, op = .extract e ∧ resp = .extractRet (some it.key) ∧
         (exec.actions s = .exTASSucc p e it ∨ exec.actions s = .exDelete p e it))) := by
  obtain ⟨op, hph, _⟩ := step_ret_spec (hret ▸ exec.valid t_ret)
  have h0 : (exec.states ⟨0, Nat.zero_lt_succ _⟩).threads p ≠ .returning op resp := by
    rw [exec.init_eq]; exact nofun
  obtain ⟨s, _, hslt, hns, hss, hall⟩ :=
    exists_last_true (fun u => (exec.states u).threads p = .returning op resp)
      (Nat.zero_le t_ret.1) (Nat.le_of_lt t_ret.2) h0 hph
  obtain ⟨hcomp_s, hcause⟩ := step_entered_returning (exec.valid s) hns hss
  have hcomp_eq : (exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).completed p =
      (exec.states ⟨t_ret.1, Nat.lt_succ_of_lt t_ret.2⟩).completed p := by
    by_contra hne
    obtain ⟨u, hu1, hu2, hnu, huu, _⟩ :=
      exists_first_true (fun v => (exec.states v).completed p ≠
        (exec.states ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).completed p)
        (Nat.succ_le_of_lt hslt) (Nat.le_of_lt t_ret.2) (not_not.mpr rfl) (Ne.symm hne)
    obtain ⟨resp', ha_ret', _⟩ := step_completed_eq_of_ne_ret (exec.valid u) (not_not.mp hnu ▸ huu)
    obtain ⟨_, _, _, _, hph_u1⟩ := step_ret_spec (ha_ret' ▸ exec.valid u)
    have hstay_u1 := hall (u.1 + 1) (Nat.succ_le_of_lt hu2) (by omega)
    rw [hph_u1] at hstay_u1; nomatch hstay_u1
  have hproc_s : (exec.actions s).proc = p := by
    rcases hcause with ⟨it, _, _, ha⟩ | ⟨e, _, _, ha⟩ | ⟨e, it, _, _, ha | ha⟩ <;>
      simp [ha]
  refine ⟨op, s, hslt, ?_, hcause⟩
  exact OpId.ext
    (by change (exec.actions s).proc = (exec.actions t_ret).proc
        rw [hproc_s, hret]; rfl)
    (by change (exec.states _).completed (exec.actions s).proc =
          (exec.states _).completed (exec.actions t_ret).proc
        rw [hproc_s, hret]; exact hcomp_s.symm.trans hcomp_eq)

end GenericExec

end Papers.arxiv_2508_13399
