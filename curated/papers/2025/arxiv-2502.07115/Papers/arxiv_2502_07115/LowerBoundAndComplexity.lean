module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Jaillet, Jiashuo Jiang, Konstantina
   Mellou, Marco Molinaro, Chara Podimata, Zijie Zhou, "Online Scheduling for LLM Inference with
   KV Cache Constraints", arXiv:2502.07115 (v1), https://arxiv.org/abs/2502.07115v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07115.Defs
public import Papers.arxiv_2502_07115.OnlineAlgorithms
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Round Complexity, Adversarial Lower Bound, and Two-Prompt Concurrency

Formalization of the `O(M^2)` per-round complexity bound for `MC-SF` (`thm:complexity`), the
deterministic online adversarial competitive-ratio lower bound `Ω(√n)` (`thm:advr`), and the
two-prompt concurrency illustration (`subsec:diff`) from `arXiv:2502.07115v1` under standard Lean
axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_07115

open scoped Papers.arxiv_2502_07115 Papers.arxiv_2502_07115.KVSchedule

/-! ### Per-Round Computational Complexity of `MC-SF` (`thm:complexity`) -/

section Complexity
variable {ι : Type*}

/-- At any round `t`, if `1 ≤ predOut i` and `(req i).outputLen ≤ predOut i` for all `i`, and
`U ⊆ waitingSet` is batch-feasible, then `|S^{(t)} ∪ U| ≤ M` (`Append1.tex:41`). -/
theorem mcsf_round_active_card_le [Fintype ι] [DecidableEq ι] {M : ℕ} {req : ι → KVRequest}
    {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ} {U : Finset ι}
    (hU : U ⊆ waitingSet req started t)
    (hpos : ∀ i, 1 ≤ predOut i)
    (hpred : ∀ i, (req i).outputLen ≤ predOut i)
    (hfeas : IsBatchFeasible M req predOut started t U) :
    (ongoingSet req started t ∪ U).card ≤ M := by
  have hmem1 := hfeas (t + 1) le_rfl
  rw [predMemStep_def] at hmem1
  have hcard : (ongoingSet req started t ∪ U).card =
      ∑ i : ι, if i ∈ ongoingSet req started t ∪ U then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard]
  refine le_trans (Finset.sum_le_sum (fun i _ ↦ ?_)) hmem1
  by_cases hmem : i ∈ ongoingSet req started t ∪ U
  · simp only [hmem, ↓reduceIte]
    rcases Finset.mem_union.mp hmem with hS | hU'
    · obtain ⟨p, hp, hlt1, hlt2⟩ := (mem_ongoingSet req started t i).mp hS
      have hpo := hpred i
      have hcond : p < t ∧ t < p + (req i).outputLen ∧ p < t + 1 ∧ t + 1 ≤ p + predOut i :=
        ⟨hlt1, hlt2, by omega, by omega⟩
      simp only [hp]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]
      omega
    · have hst := ((mem_waitingSet req started t i).mp (hU hU')).1
      have hp := hpos i
      have hcond : i ∈ U ∧ t < t + 1 ∧ t + 1 ≤ t + predOut i := ⟨hU', by omega, by omega⟩
      simp only [hst]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]
      omega
  · simp only [hmem, ↓reduceIte]; exact Nat.zero_le _

/-- Number of candidate requests in `R^{(t)}` inspected by the `MC-SF` greedy loop at round `t`. -/
@[expose] def mcsfTestedCandidatesCount [Fintype ι] [LinearOrder ι] (M : ℕ)
    (req : ι → KVRequest) (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) : ℕ :=
  min (sortedWaitingBy predOut req started t).length
    ((mcsfSelectBatch M req predOut started t).card + 1)

/-- Total number of completion-time feasibility checks performed across all candidate tests in
round `t` of `MC-SF` (`alg:1` lines 65-74). -/
@[expose] def mcsfRoundCompletionChecks [Fintype ι] [LinearOrder ι] (M : ℕ)
    (req : ι → KVRequest) (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (mcsfTestedCandidatesCount M req predOut started t),
    (ongoingSet req started t ∪
      ((sortedWaitingBy predOut req started t).take (m + 1)).toFinset).card

/-- Proposition `thm:complexity` (`Stochastic2.tex:83-85`, `Append1.tex:38-42`): in each round `t`,
`MC-SF` tests at most `M + 1` candidate requests and performs at most `(M + 1) ^ 2`
completion-time checks (`O(M^2)` per-round complexity independent of `n`). -/
theorem mcsf_round_complexity_bound [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ}
    (hpos : ∀ i, 1 ≤ predOut i)
    (hpred : ∀ i, (req i).outputLen ≤ predOut i)
    (hongoing : IsBatchFeasible M req predOut started t ∅) :
    mcsfTestedCandidatesCount M req predOut started t ≤ M + 1 ∧
      mcsfRoundCompletionChecks M req predOut started t ≤ (M + 1) ^ 2 := by
  have hU_sub := mcsfSelectBatch_subset_waiting M req predOut started t
  have hcard_le := mcsf_round_active_card_le hU_sub hpos hpred (mcsfSelectBatch_feasible hongoing)
  have hcand_le : mcsfTestedCandidatesCount M req predOut started t ≤ M + 1 := by
    refine le_trans (Nat.min_le_right _ _) ?_
    have h1 : (mcsfSelectBatch M req predOut started t).card ≤
        (ongoingSet req started t ∪ mcsfSelectBatch M req predOut started t).card :=
      Finset.card_le_card Finset.subset_union_right
    omega
  refine ⟨hcand_le, ?_⟩
  set L := sortedWaitingBy predOut req started t
  obtain ⟨k, hklen, heq, _⟩ := mcsfSelectBatch_eq_longest_feasible_prefix hongoing
  have hnodup : L.Nodup := Finset.sort_nodup (waitingSet req started t) (lexNatLe predOut)
  have hcard_U : (mcsfSelectBatch M req predOut started t).card = k := by
    rw [heq, List.toFinset_card_of_nodup hnodup.take, List.length_take,
      Nat.min_eq_left hklen]
  have hterm_le : ∀ m ∈ Finset.range (mcsfTestedCandidatesCount M req predOut started t),
      (ongoingSet req started t ∪ (L.take (m + 1)).toFinset).card ≤ M + 1 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hm_lt_len : m < L.length := lt_of_lt_of_le hm (Nat.min_le_left _ _)
    have hm_le_k : m ≤ k := by
      have hm1 : m < (mcsfSelectBatch M req predOut started t).card + 1 :=
        lt_of_lt_of_le hm (Nat.min_le_right _ _)
      omega
    have htake_sub : (L.take (m + 1)).toFinset ⊆
        insert L[m] (mcsfSelectBatch M req predOut started t) := by
      rw [heq, List.take_add_one, List.getElem?_eq_getElem hm_lt_len]
      intro y hy; rw [List.mem_toFinset] at hy
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
      simp only [Finset.mem_insert, List.mem_toFinset]
      rcases hy with hy1 | rfl
      · exact Or.inr (List.mem_of_mem_take (by rwa [List.take_take, Nat.min_eq_left hm_le_k]))
      · exact Or.inl rfl
    have hunion_sub : ongoingSet req started t ∪ (L.take (m + 1)).toFinset ⊆
        insert L[m] (ongoingSet req started t ∪ mcsfSelectBatch M req predOut started t) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyS | hyT
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hyS)
      · rcases Finset.mem_insert.mp (htake_sub hyT) with rfl | hyU
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hyU)
    refine le_trans (Finset.card_le_card hunion_sub)
      (le_trans (Finset.card_insert_le _ _) (by omega))
  calc
    mcsfRoundCompletionChecks M req predOut started t
        ≤ ∑ _m ∈ Finset.range (mcsfTestedCandidatesCount M req predOut started t), (M + 1) :=
          Finset.sum_le_sum hterm_le
    _ = mcsfTestedCandidatesCount M req predOut started t * (M + 1) := by simp
    _ ≤ (M + 1) * (M + 1) := Nat.mul_le_mul_right (M + 1) hcand_le
    _ = (M + 1) ^ 2 := by ring

end Complexity

/-! ### Adversarial Competitive-Ratio Lower Bound `Ω(√n)` (`thm:advr`) -/

section AdversarialLowerBound
variable {ι : Type*}

/-- Validity condition on an instance for memory limit `M`: every request has positive output
length (`1 ≤ o_i`) and single-request peak memory at most `M` (`s_i + o_i ≤ M`). -/
@[expose] def IsValidKVInstance (M : ℕ) (req : ι → KVRequest) : Prop :=
  ∀ i : ι, 1 ≤ (req i).outputLen ∧ (req i).peakMem ≤ M

/-- A deterministic non-anticipative online scheduling algorithm: for every memory limit `M` and
valid instance `req : Fin n → KVRequest`, it produces a feasible schedule whose start decisions at
any round `t` depend only on the requests that have arrived by round `t` (`model.tex:16`). -/
structure DeterministicOnlineAlg where
  /-- Schedule produced on memory limit `M` and request sequence `req : Fin n → KVRequest`. -/
  schedule : ∀ {n : ℕ}, ℕ → (Fin n → KVRequest) → KVSchedule (Fin n)
  /-- Feasibility on every valid instance. -/
  feasible : ∀ {n : ℕ} (M : ℕ) (req : Fin n → KVRequest),
    IsValidKVInstance M req → IsFeasibleSchedule M req (schedule M req)
  /-- Non-anticipativity: if two valid instances have identical prefixes of requests arriving by
  round `t` (and no extra requests arriving by `t`), the algorithm makes identical start
  decisions at round `t` on those requests. -/
  nonAnticipative : ∀ {n₁ n₂ : ℕ} (M t : ℕ)
    (req₁ : Fin n₁ → KVRequest) (req₂ : Fin n₂ → KVRequest),
    IsValidKVInstance M req₁ → IsValidKVInstance M req₂ →
    (∀ (m : ℕ) (h₁ : m < n₁) (h₂ : m < n₂),
      ((req₁ ⟨m, h₁⟩).arrival ≤ t ∨ (req₂ ⟨m, h₂⟩).arrival ≤ t) →
        req₁ ⟨m, h₁⟩ = req₂ ⟨m, h₂⟩) →
    (∀ i : Fin n₁, n₂ ≤ i.val → t < (req₁ i).arrival) →
    (∀ j : Fin n₂, n₁ ≤ j.val → t < (req₂ j).arrival) →
    ∀ (m : ℕ) (h₁ : m < n₁) (h₂ : m < n₂),
      (schedule M req₁).start ⟨m, h₁⟩ = t ↔ (schedule M req₂).start ⟨m, h₂⟩ = t

private def advLongReq (M : ℕ) : KVRequest where
  arrival := 0
  promptSize := 1
  outputLen := M - 1

private def advShortReq (r : ℕ) : KVRequest where
  arrival := r
  promptSize := 1
  outputLen := 1

private def advInst (n M r : ℕ) : Fin n → KVRequest :=
  fun j ↦ if j.val = 0 then advLongReq M else advShortReq r

private theorem hk_sq_ge {k : ℕ} (hk : 2 ≤ k) : 16 ≤ 4 * k ^ 2 := by
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  omega

private theorem advShort_card (k : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * k ^ 2 + 1) ↦ j.val ≠ 0)).card = 2 * k ^ 2 := by
  have heq : Finset.univ.filter (fun j : Fin (2 * k ^ 2 + 1) ↦ j.val ≠ 0) =
      Finset.univ.erase ⟨0, by omega⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

private theorem advInst_valid {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    IsValidKVInstance (4 * k ^ 2) (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) := by
  intro j
  have hM := hk_sq_ge hk
  simp only [KVRequest.peakMem_apply]
  dsimp [advInst, advLongReq, advShortReq]
  split_ifs <;> simp only <;> constructor <;> omega

private theorem advInst_sched_feasible {k : ℕ} (hk : 2 ≤ k) (r p₀ : ℕ)
    (hp₀_disj : p₀ + (4 * k ^ 2 - 1) ≤ r ∨ r + 1 ≤ p₀) :
    IsFeasibleSchedule (4 * k ^ 2) (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r)
      ⟨fun j ↦ if j.val = 0 then p₀ else r⟩ := by
  have hM := hk_sq_ge hk
  have hshort := advShort_card k
  refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
  · dsimp [advInst, advLongReq, advShortReq]; split_ifs <;> simp only <;> omega
  · rw [KVSchedule.memUsageAt_eq_sum_ite]
    let i₀ : Fin (2 * k ^ 2 + 1) := ⟨0, Nat.succ_pos _⟩
    by_cases ht_long : p₀ < t ∧ t ≤ p₀ + (4 * k ^ 2 - 1)
    · have hsum : (∑ j : Fin (2 * k ^ 2 + 1),
          if (⟨fun j ↦ if j.val = 0 then p₀ else r⟩ : KVSchedule _).isActiveAt
            (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) j t
          then (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r j).promptSize +
            (t - if j.val = 0 then p₀ else r)
          else 0) = 1 + (t - p₀) := by
        rw [Finset.sum_eq_single i₀]
        · simp [i₀, advInst, advLongReq, KVSchedule.isActiveAt_iff, KVSchedule.completion_apply,
            ht_long]
        · intro j _ hj0
          have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp only [advInst, advShortReq, hjval, ↓reduceIte, KVSchedule.isActiveAt_iff,
            KVSchedule.completion_apply, ite_eq_right_iff]
          omega
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum]; omega
    · by_cases ht_short : t = r + 1
      · subst ht_short
        have hsum : (∑ j : Fin (2 * k ^ 2 + 1),
            if (⟨fun j ↦ if j.val = 0 then p₀ else r⟩ : KVSchedule _).isActiveAt
              (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) j (r + 1)
            then (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r j).promptSize +
              ((r + 1) - if j.val = 0 then p₀ else r)
            else 0) = ∑ j : Fin (2 * k ^ 2 + 1) with j.val ≠ 0, 2 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          by_cases hj0 : j.val = 0
          · simp only [ne_eq, not_true_eq_false, advInst, advLongReq, hj0, ↓reduceIte,
              KVSchedule.isActiveAt_iff, KVSchedule.completion_apply, ite_eq_right_iff]
            omega
          · simp only [ne_eq, not_false_eq_true, advInst, advShortReq, hj0, ↓reduceIte,
              KVSchedule.isActiveAt_iff, KVSchedule.completion_apply]
            split_ifs <;> omega
        rw [hsum, Finset.sum_const, hshort, smul_eq_mul]; omega
      · have hz : (∑ j : Fin (2 * k ^ 2 + 1),
            if (⟨fun j ↦ if j.val = 0 then p₀ else r⟩ : KVSchedule _).isActiveAt
              (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) j t
            then (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r j).promptSize +
              (t - if j.val = 0 then p₀ else r)
            else 0) = 0 := by
          refine Finset.sum_eq_zero (fun j _ ↦ ?_)
          by_cases hj0 : j.val = 0
          · simp only [advInst, advLongReq, hj0, ↓reduceIte, KVSchedule.isActiveAt_iff,
              KVSchedule.completion_apply, ite_eq_right_iff]
            omega
          · simp only [advInst, advShortReq, hj0, ↓reduceIte, KVSchedule.isActiveAt_iff,
              KVSchedule.completion_apply, ite_eq_right_iff]
            omega
        rw [hz]; exact Nat.zero_le _

private theorem advInst_sched_latency (k r p₀ : ℕ) :
    (⟨fun j ↦ if j.val = 0 then p₀ else r⟩ : KVSchedule (Fin (2 * k ^ 2 + 1))).totalLatency
      (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) =
      (p₀ + (4 * k ^ 2 - 1)) + 2 * k ^ 2 := by
  let req := advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r
  let sched : KVSchedule (Fin (2 * k ^ 2 + 1)) := ⟨fun j ↦ if j.val = 0 then p₀ else r⟩
  let i₀ : Fin (2 * k ^ 2 + 1) := ⟨0, Nat.succ_pos _⟩
  rw [KVSchedule.totalLatency_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h0 : sched.latency req i₀ = p₀ + (4 * k ^ 2 - 1) := by
    simp [i₀, sched, req, advInst, advLongReq, KVSchedule.latency_apply,
      KVSchedule.completion_apply]
  have herase : Finset.univ.erase i₀ =
      Finset.univ.filter (fun j : Fin (2 * k ^ 2 + 1) ↦ j.val ≠ 0) := by
    ext j
    dsimp [i₀]
    simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_zero, Finset.mem_univ, and_true,
      true_and, Finset.mem_filter]
  have hrest : ∑ j ∈ Finset.univ.erase i₀, sched.latency req j = 2 * k ^ 2 := by
    rw [herase]
    have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k ^ 2 + 1) ↦ j.val ≠ 0),
        sched.latency req j =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (2 * k ^ 2 + 1) ↦ j.val ≠ 0), 1 := by
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj0 := (Finset.mem_filter.mp hj).2
      simp only [sched, req, advInst, advShortReq, hj0, ↓reduceIte, KVSchedule.latency_apply,
        KVSchedule.completion_apply]
      omega
    rw [hconst, Finset.sum_const, advShort_card k, smul_eq_mul, mul_one]
  rw [h0, hrest]

private theorem advInst_opt_bounds {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    1 ≤ optLatency (4 * k ^ 2) (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) ∧
    2 * optLatency (4 * k ^ 2) (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) ≤ 7 * (4 * k ^ 2) := by
  have hM := hk_sq_ge hk
  have hvalid := advInst_valid hk r
  refine ⟨?_, ?_⟩
  · obtain ⟨sched_opt, _, hlat_opt⟩ :=
      exists_opt_schedule (exists_isFeasibleSchedule_of_peak_le (fun j ↦ (hvalid j).2))
    rw [← hlat_opt, KVSchedule.totalLatency_def]
    have h0 : sched_opt.latency (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) ⟨0, by omega⟩ ≤
        ∑ j : Fin (2 * k ^ 2 + 1),
          sched_opt.latency (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hlat0 : 4 * k ^ 2 - 1 ≤
        sched_opt.latency (advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r) ⟨0, by omega⟩ := by
      simp [KVSchedule.latency_apply, KVSchedule.completion_apply, advInst, advLongReq]
    omega
  · by_cases hMr : 4 * k ^ 2 ≤ r
    · have hopt := optLatency_le (advInst_sched_feasible hk r 0 (Or.inl (by omega)))
      rw [advInst_sched_latency] at hopt; omega
    · have hopt := optLatency_le (advInst_sched_feasible hk r (r + 1) (Or.inr le_rfl))
      rw [advInst_sched_latency] at hopt; omega

/-- Theorem `thm:advr` (`Stochastic2.tex:9-12`, `Append1.tex:9-32`): for every deterministic
online algorithm `alg` and `k ≥ 2`, with `M = 4 * k ^ 2` and `n = 2 * k ^ 2 + 1`, there exists
a valid instance `req : Fin n → KVRequest` with `1 ≤ optLatency M req` whose competitive ratio is
at least `√M / 28 = √(2 * (n - 1)) / 28 = Ω(√n)`. -/
theorem exists_adversarial_instance_competitive_ratio_ge
    (alg : DeterministicOnlineAlg) {k : ℕ} (hk : 2 ≤ k) :
    let M := 4 * k ^ 2
    let n := 2 * k ^ 2 + 1
    ∃ req : Fin n → KVRequest,
      IsValidKVInstance M req ∧
        1 ≤ optLatency M req ∧
        (Real.sqrt (M : ℝ) / 28) * (optLatency M req : ℝ) ≤
          ((alg.schedule M req).totalLatency req : ℝ) ∧
        (Real.sqrt (2 * ((n : ℝ) - 1)) / 28) * (optLatency M req : ℝ) ≤
          ((alg.schedule M req).totalLatency req : ℝ) := by
  dsimp only
  have hM := hk_sq_ge hk
  have hk4 : k ≤ 4 * k ^ 2 := by nlinarith
  let req₀ : Fin 1 → KVRequest := fun _ ↦ advLongReq (4 * k ^ 2)
  have hvalid₀ : IsValidKVInstance (4 * k ^ 2) req₀ := fun _ ↦ by
    simp only [KVRequest.peakMem_apply]
    dsimp [req₀, advLongReq]; omega
  set b := (alg.schedule (4 * k ^ 2) req₀).start ⟨0, Nat.zero_lt_one⟩
  set r := b + 4 * k ^ 2 - k with hr_def
  let req := advInst (2 * k ^ 2 + 1) (4 * k ^ 2) r
  have hvalid : IsValidKVInstance (4 * k ^ 2) req := advInst_valid hk r
  have hb : (alg.schedule (4 * k ^ 2) req).start ⟨0, by omega⟩ = b := by
    have hna := alg.nonAnticipative (4 * k ^ 2) b req₀ req hvalid₀ hvalid
      (fun m h₁ h₂ _ ↦ by
        have hm0 : m = 0 := by omega
        subst hm0
        rfl)
      (fun i hi ↦ by omega)
      (fun j hj ↦ by
        have hj0 : j.val ≠ 0 := by omega
        have hk_lt : k + 1 ≤ 4 * k ^ 2 := by nlinarith
        simp only [req, advInst, advShortReq, hj0, ↓reduceIte, hr_def]
        omega)
      0 Nat.zero_lt_one (by omega)
    exact hna.mp rfl
  set sched := alg.schedule (4 * k ^ 2) req
  have hfeas : IsFeasibleSchedule (4 * k ^ 2) req sched := alg.feasible (4 * k ^ 2) req hvalid
  let shortSet : Finset (Fin (2 * k ^ 2 + 1)) :=
    Finset.univ.filter (fun j : Fin (2 * k ^ 2 + 1) ↦ j.val ≠ 0)
  have hshort_card : shortSet.card = 2 * k ^ 2 := advShort_card k
  let earlyShort := shortSet.filter (fun j ↦ sched.start j < b + 4 * k ^ 2 - 1)
  let lateShort := shortSet.filter (fun j ↦ ¬ sched.start j < b + 4 * k ^ 2 - 1)
  have hcard_split : earlyShort.card + lateShort.card = 2 * k ^ 2 := by
    have hsum := Finset.sum_filter_add_sum_filter_not shortSet
      (fun j ↦ sched.start j < b + 4 * k ^ 2 - 1) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hshort_card] at hsum
    exact hsum
  let win : Finset ℕ := Finset.Ioc r (b + 4 * k ^ 2 - 1)
  have hwin_card : win.card = k - 1 := by simp only [win, Nat.card_Ioc, r]; omega
  have hearly_le_sum : earlyShort.card ≤
      ∑ t ∈ win, (earlyShort.filter (fun j ↦ sched.isActiveAt req j t)).card := by
    have h1 : earlyShort.card = ∑ _j ∈ earlyShort, 1 := by simp
    have h2 : ∑ _j ∈ earlyShort, 1 ≤
        ∑ j ∈ earlyShort, ∑ t ∈ win, if sched.isActiveAt req j t then 1 else 0 := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      obtain ⟨hjshort, hjlt⟩ := Finset.mem_filter.mp hj
      have hj0 := (Finset.mem_filter.mp hjshort).2
      have harr : r ≤ sched.start j := by
        have ha := hfeas.1 j; dsimp [req, advInst, advShortReq] at ha
        simp only [hj0, ↓reduceIte] at ha; exact ha
      have htj_mem : sched.start j + 1 ∈ win := by rw [Finset.mem_Ioc]; omega
      have htj_act : sched.isActiveAt req j (sched.start j + 1) := by
        simp [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply, req, advInst, advShortReq,
          hj0]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) htj_mem)
      simp only [htj_act, ↓reduceIte, le_rfl]
    rw [h1]; refine le_trans h2 (le_of_eq ?_); rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun t _ ↦ by rw [Finset.card_filter])
  have hstep_bound : ∀ t ∈ win,
      2 * (earlyShort.filter (fun j ↦ sched.isActiveAt req j t)).card ≤ k - 2 := by
    intro t ht
    obtain ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp ht
    have hmemt := hfeas.2 t; rw [KVSchedule.memUsageAt_eq_sum_ite] at hmemt
    let S_t := insert (⟨0, by omega⟩ : Fin (2 * k ^ 2 + 1))
      (earlyShort.filter (fun j ↦ sched.isActiveAt req j t))
    have h0_not : (⟨0, by omega⟩ : Fin (2 * k ^ 2 + 1)) ∉
        earlyShort.filter (fun j ↦ sched.isActiveAt req j t) := fun hmem ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1).2 rfl
    have hsum_le : ∑ j ∈ S_t,
        (if sched.isActiveAt req j t then (req j).promptSize + (t - sched.start j) else 0) ≤
        4 * k ^ 2 :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) hmemt
    rw [Finset.sum_insert h0_not] at hsum_le
    have h0_act : sched.isActiveAt req ⟨0, by omega⟩ t := by
      simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply, hb, req, advInst,
        advLongReq, ↓reduceIte]
      dsimp [r] at htlo; omega
    have h0_term :
        (if sched.isActiveAt req ⟨0, by omega⟩ t
        then (req ⟨0, by omega⟩).promptSize + (t - sched.start ⟨0, by omega⟩) else 0) =
        1 + (t - b) := by
      simp only [h0_act, ↓reduceIte, hb, req, advInst, advLongReq]
    have hrest_ge : 2 * (earlyShort.filter (fun j ↦ sched.isActiveAt req j t)).card ≤
        ∑ j ∈ earlyShort.filter (fun j ↦ sched.isActiveAt req j t),
          (if sched.isActiveAt req j t
          then (req j).promptSize + (t - sched.start j) else 0) := by
      have hconst : 2 * (earlyShort.filter (fun j ↦ sched.isActiveAt req j t)).card =
          ∑ _j ∈ earlyShort.filter (fun j ↦ sched.isActiveAt req j t), 2 := by simp [mul_comm]
      rw [hconst]; refine Finset.sum_le_sum (fun j hj ↦ ?_)
      obtain ⟨hjearly, hjact⟩ := Finset.mem_filter.mp hj
      have hj0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjearly).1).2
      have hjact' := (KVSchedule.isActiveAt_iff _ _ _ _).mp hjact
      simp only [hjact, ↓reduceIte]
      dsimp [req, advInst, advShortReq]; simp only [hj0, ↓reduceIte]; omega
    rw [h0_term] at hsum_le; dsimp [r] at htlo; omega
  have hearly_bound : 2 * earlyShort.card ≤ k ^ 2 := by
    have h1 : 2 * earlyShort.card ≤
        ∑ t ∈ win, 2 * (earlyShort.filter (fun j ↦ sched.isActiveAt req j t)).card := by
      rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 hearly_le_sum
    have h2 : ∑ t ∈ win, 2 * (earlyShort.filter (fun j ↦ sched.isActiveAt req j t)).card ≤
        ∑ _t ∈ win, (k - 2) := Finset.sum_le_sum hstep_bound
    rw [Finset.sum_const, hwin_card, smul_eq_mul] at h2
    have h3 : (k - 1) * (k - 2) ≤ k ^ 2 := by
      calc (k - 1) * (k - 2) ≤ k * k := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 2)
        _ = k ^ 2 := (sq k).symm
    omega
  have hlate_ge : k ^ 2 ≤ lateShort.card := by omega
  have hlat_ge : k ^ 3 ≤ sched.totalLatency req := by
    rw [KVSchedule.totalLatency_def]
    have h1 : ∑ j ∈ lateShort, k ≤ ∑ j ∈ lateShort, sched.latency req j := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      obtain ⟨hjshort, hjge⟩ := Finset.mem_filter.mp hj
      have hj0 := (Finset.mem_filter.mp hjshort).2
      simp only [KVSchedule.latency_apply, KVSchedule.completion_apply, req, advInst, advShortReq,
        hj0, ↓reduceIte]
      dsimp [r]; omega
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : k ^ 3 ≤ lateShort.card * k := by
      calc k ^ 3 = k ^ 2 * k := by ring
        _ ≤ lateShort.card * k := Nat.mul_le_mul_right k hlate_ge
    exact le_trans h2 (le_trans h1 (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
  obtain ⟨hopt1, hopt2⟩ := advInst_opt_bounds hk r
  have hoptR : (optLatency (4 * k ^ 2) req : ℝ) ≤ 14 * (k : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) * (optLatency (4 * k ^ 2) req : ℝ) ≤ 7 * ((4 * k ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hopt2
    push_cast at h2; linarith
  have hlatR : (k : ℝ) ^ 3 ≤ (sched.totalLatency req : ℝ) := by exact_mod_cast hlat_ge
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨req, hvalid, hopt1, ?_, ?_⟩
  · have hsqrtM : Real.sqrt ((4 * k ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      have hcast : ((4 * k ^ 2 : ℕ) : ℝ) = (2 * (k : ℝ)) ^ 2 := by push_cast; ring
      rw [hcast, Real.sqrt_sq (by positivity)]
    rw [hsqrtM]; nlinarith
  · have hsqrtN : Real.sqrt (2 * (((2 * k ^ 2 + 1 : ℕ) : ℝ) - 1)) = 2 * (k : ℝ) := by
      have hcast : 2 * (((2 * k ^ 2 + 1 : ℕ) : ℝ) - 1) = (2 * (k : ℝ)) ^ 2 := by push_cast; ring
      rw [hcast, Real.sqrt_sq (by positivity)]
    rw [hsqrtN]; nlinarith

end AdversarialLowerBound

/-! ### Two-Prompt Concurrency Example (`subsec:diff`) -/

section ConcurrencyExample

/-- Two-prompt concurrency illustration (`Preliminary.tex:40`): two requests with identical prompt
size `s` and output lengths `t₁ - s` and `t₂ - s` (`s ≤ t₁`, `2 * t₁ ≤ M`, `t₁ < t₂`, `t₂ ≤ M`) can
start concurrently at `t = 0` (`IsFeasibleSchedule M`), even when `t₁ + t₂ > M`. -/
theorem two_prompt_concurrent_feasible {s t₁ t₂ M : ℕ}
    (hs : s ≤ t₁) (ht₁ : 2 * t₁ ≤ M) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ M) :
    let req : Fin 2 → KVRequest := fun i ↦
      if i = 0 then ⟨0, s, t₁ - s⟩ else ⟨0, s, t₂ - s⟩
    IsFeasibleSchedule M req ⟨fun _ ↦ 0⟩ := by
  dsimp only
  refine ⟨fun i ↦ ?_, fun t ↦ ?_⟩
  · rcases i with ⟨_ | _ | n, hi⟩ <;> simp at hi ⊢
  · rw [KVSchedule.memUsageAt_eq_sum_ite, Fin.sum_univ_two]
    simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply, ↓reduceIte,
      Fin.reduceEq, Nat.zero_add, Nat.sub_zero]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · split_ifs <;> omega

end ConcurrencyExample

end Papers.arxiv_2502_07115
