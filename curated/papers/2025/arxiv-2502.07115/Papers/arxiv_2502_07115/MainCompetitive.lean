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
public import Papers.arxiv_2502_07115.LowerBoundAndComplexity
public import Papers.arxiv_2502_07115.LPLowerBound
public import Papers.arxiv_2502_07115.AlgUpperBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Constant-Factor Competitive Ratio Theorem for `MC-SF` (`thm:main`)

Formalization of Theorem `thm:main` (`Stochastic2.tex:90-92`, `robustUBApp.tex:174`) for
`arXiv:2502.07115v1` under standard Lean axioms, combining the `MC-SF` total latency upper bound
(`lemma:UBAlg2`, `lemma:UBAlg`) with the hindsight optimal LP latency lower bound (`lemma:LBOPT2`,
`lemma:LBOPT`), together with unconditional non-degenerate joint-hypothesis witnesses.

## Main declarations

- `Papers.arxiv_2502_07115.mcsf_competitive_robust` (`thm:main`, robust prediction regime).
- `Papers.arxiv_2502_07115.mcsf_competitive_exact` (`thm:main`, exact prediction regime `α = 1`).
- `Papers.arxiv_2502_07115.mcsf_competitive_joint_witness`,
  `Papers.arxiv_2502_07115.adversarial_lower_bound_joint_witness` (non-degenerate witnesses).

## Source correspondence

Corresponds to `Stochastic2.tex` (lines 90–92) and
`robustUBApp.tex` (lines 171–175).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_07115

open scoped Papers.arxiv_2502_07115 Papers.arxiv_2502_07115.KVSchedule

/-! ### Main Competitive Ratio Theorem (`thm:main`) -/

section MainCompetitiveTheorem
variable {ι : Type*}

/-- **Theorem `thm:main` (`Stochastic2.tex:90-92`, `robustUBApp.tex:174`)**: when all requests
arrive at `t = 0` with identical prompt size `s`, predicted output lengths satisfy `o_i ≤ predOut i
≤ α * o_i` (`α ≥ 1`), and memory capacity satisfies `2 * (s + predOut i) ≤ M` for all `i`,
Algorithm 1 (`MC-SF`) produces a feasible schedule with total end-to-end latency at most
`9216 * α ^ 5 * optLatency M req`. -/
theorem mcsf_competitive_robust [Fintype ι] [LinearOrder ι]
    {M s : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0)
    (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α)
    (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M) :
    IsFeasibleSchedule M req (mcsfSchedule M req predOut) ∧
      ((mcsfSchedule M req predOut).totalLatency req : ℝ) ≤
        9216 * α ^ 5 * (optLatency M req : ℝ) := by
  have hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M :=
    fun i ↦ ⟨hpos i, (hpred i).1, by have := hM i; rw [hprompt i]; omega⟩
  refine ⟨mcsfSchedule_isFeasibleSchedule hvalid, ?_⟩
  by_cases hemp : IsEmpty ι
  · rw [KVSchedule.totalLatency_def, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    positivity
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    have hM1 : 1 ≤ M := by
      have := hM i₀; have := hpos i₀; have := (hpred i₀).1; omega
    have hpeak : ∀ i : ι, (req i).peakMem ≤ M := fun i ↦ by
      rw [KVRequest.peakMem_apply, hprompt i]
      have := hM i; have := (hpred i).1; omega
    let O : ℕ := Finset.univ.sup predOut + 1
    have hO : ∀ i : ι, predOut i ≤ O := fun i ↦
      Nat.le_succ_of_le (Finset.le_sup (f := predOut) (Finset.mem_univ i))
    have hub := mcsf_totalLatency_upper_bound_robust harr hprompt hpos hpred hα hM hO
    have hlb := optLatency_lower_bound_robust harr hprompt hpos hpred hα hM1 hpeak hO
    have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    let S₁ : ℝ := ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
      ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)
    let S₃ : ℝ := ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ)
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg (fun _ _ ↦ by positivity)
    have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg (fun _ _ ↦ by positivity)
    have hα4 : (1 : ℝ) ≤ α ^ 4 := one_le_pow₀ hα
    have hscale :
        9216 * α ^ 5 * ((1 / (6 * (M : ℝ) * α ^ 2)) * S₁ + (1 / (6 * α)) * S₃) =
          (1536 * α ^ 3 / (M : ℝ)) * S₁ + 1536 * α ^ 4 * S₃ := by
      field_simp
      ring
    have hmul_lb :
        (1536 * α ^ 3 / (M : ℝ)) * S₁ + 1536 * α ^ 4 * S₃ ≤
          9216 * α ^ 5 * (optLatency M req : ℝ) := by
      rw [← hscale]
      exact mul_le_mul_of_nonneg_left hlb (by positivity)
    have hS₃_le : 24 * S₃ ≤ 1536 * α ^ 4 * S₃ := by nlinarith
    change ((mcsfSchedule M req predOut).totalLatency req : ℝ) ≤
      9216 * α ^ 5 * (optLatency M req : ℝ)
    change ((mcsfSchedule M req predOut).totalLatency req : ℝ) ≤
      (1536 * α ^ 3 / (M : ℝ)) * S₁ + 24 * S₃ at hub
    linarith

/-- **Theorem `thm:main` (`Stochastic2.tex:90-92`, exact predictions `α = 1`)**: when all requests
arrive at `t = 0` with identical prompt size `s` and `2 * (s + o_i) ≤ M`, `MC-SF` with exact
output-length predictions produces a feasible schedule with total latency at most
`9216 * optLatency M req`. -/
theorem mcsf_competitive_exact [Fintype ι] [LinearOrder ι]
    {M s : ℕ} {req : ι → KVRequest}
    (harr : ∀ i : ι, (req i).arrival = 0)
    (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hM : ∀ i : ι, 2 * (s + (req i).outputLen) ≤ M) :
    IsFeasibleSchedule M req (mcsfSchedule M req (fun i ↦ (req i).outputLen)) ∧
      ((mcsfSchedule M req (fun i ↦ (req i).outputLen)).totalLatency req : ℝ) ≤
        9216 * (optLatency M req : ℝ) := by
  have h := mcsf_competitive_robust (predOut := fun i ↦ (req i).outputLen) (α := 1)
    harr hprompt hpos (fun _ ↦ ⟨le_rfl, by simp⟩) le_rfl hM
  norm_num at h ⊢
  exact h

end MainCompetitiveTheorem

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

private def witnessReq : Fin 3 → KVRequest
  | ⟨0, _⟩ => ⟨0, 3, 2⟩
  | ⟨1, _⟩ => ⟨0, 3, 3⟩
  | ⟨2, _⟩ => ⟨0, 3, 4⟩

private def witnessPredOut : Fin 3 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 5

private def witnessStarted2 : Fin 3 → Option ℕ
  | ⟨0, _⟩ => some 0
  | ⟨1, _⟩ => some 0
  | ⟨2, _⟩ => none

private theorem witnessReq_harr : ∀ i : Fin 3, (witnessReq i).arrival = 0 := by
  intro i; fin_cases i <;> rfl

private theorem witnessReq_hprompt : ∀ i : Fin 3, (witnessReq i).promptSize = 3 := by
  intro i; fin_cases i <;> rfl

private theorem witnessReq_hpos : ∀ i : Fin 3, 1 ≤ (witnessReq i).outputLen := by
  intro i; fin_cases i <;> decide

private theorem witnessReq_hpred : ∀ i : Fin 3,
    (witnessReq i).outputLen ≤ witnessPredOut i ∧
      (witnessPredOut i : ℝ) ≤ (2 : ℝ) * ((witnessReq i).outputLen : ℝ) := by
  intro i
  fin_cases i <;> dsimp [witnessReq, witnessPredOut] <;> constructor <;> norm_num

private theorem witnessReq_hM : ∀ i : Fin 3, 2 * (3 + witnessPredOut i) ≤ 16 := by
  intro i; fin_cases i <;> decide

private theorem witnessReq_hM_exact : ∀ i : Fin 3, 2 * (3 + (witnessReq i).outputLen) ≤ 16 := by
  intro i; fin_cases i <;> decide

private theorem witnessReq_opt_pos : 1 ≤ optLatency 16 witnessReq := by
  obtain ⟨sched, _, hopt⟩ := exists_opt_schedule
    (exists_isFeasibleSchedule_of_peak_le (M := 16) (req := witnessReq) (fun i ↦ by
      fin_cases i <;> decide))
  rw [← hopt, KVSchedule.totalLatency_def]
  have h0 : sched.latency witnessReq 0 ≤ ∑ i : Fin 3, sched.latency witnessReq i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  have hlat0 : 2 ≤ sched.latency witnessReq 0 := by
    simp [KVSchedule.latency_apply, KVSchedule.completion_apply, witnessReq]
  omega

private theorem witnessStarted2_ongoing_clear :
    (0 : Fin 3) ∉ ongoingSet witnessReq witnessStarted2 2 ∧
      (1 : Fin 3) ∈ ongoingSet witnessReq witnessStarted2 2 ∧
      (ongoingSet witnessReq witnessStarted2 2).Nonempty := by
  have h0 : (0 : Fin 3) ∉ ongoingSet witnessReq witnessStarted2 2 := by
    rw [mem_ongoingSet]
    rintro ⟨p, hp, _, hlt⟩
    dsimp only [witnessStarted2] at hp
    cases hp
    simp only [witnessReq] at hlt
    omega
  have h1 : (1 : Fin 3) ∈ ongoingSet witnessReq witnessStarted2 2 :=
    (mem_ongoingSet witnessReq witnessStarted2 2 1).mpr ⟨0, rfl, by decide, by decide⟩
  exact ⟨h0, h1, ⟨1, h1⟩⟩

private theorem isBatchFeasible_witness_empty_zero :
    IsBatchFeasible 16 witnessReq witnessPredOut (fun _ ↦ none) 0 ∅ := by
  intro t' _
  rw [predMemStep_def]
  simp

private theorem witnessStarted2_batch_feasible :
    IsBatchFeasible 16 witnessReq witnessPredOut witnessStarted2 2 ∅ ∧
      IsBatchFeasible 16 witnessReq witnessPredOut witnessStarted2 2 {2} := by
  constructor
  · rw [isBatchFeasible_iff_bounded]
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    have hmax : maxPredHorizon witnessPredOut witnessStarted2 2 = 7 := by
      rw [maxPredHorizon_def]
      decide
    rw [hmax] at ht'_hi
    interval_cases t' <;> decide
  · rw [isBatchFeasible_iff_bounded]
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    have hmax : maxPredHorizon witnessPredOut witnessStarted2 2 = 7 := by
      rw [maxPredHorizon_def]
      decide
    rw [hmax] at ht'_hi
    interval_cases t' <;> decide

private lemma sortedWaitingBy_univ_fin3 {req : Fin 3 → KVRequest} {predOut : Fin 3 → ℕ}
    (harr : ∀ i : Fin 3, (req i).arrival = 0)
    (hmono : ∀ i j : Fin 3, lexNatLe predOut i j → i ≤ j) :
    sortedWaitingBy predOut req (fun _ ↦ none) 0 = [0, 1, 2] := by
  have hwait : waitingSet req (fun _ ↦ none) 0 = Finset.univ := by
    ext i
    simp [mem_waitingSet, harr i]
  set L := sortedWaitingBy predOut req (fun _ ↦ none) 0
  have hlen : L.length = 3 := by
    change ((waitingSet req (fun _ ↦ none) 0).sort (lexNatLe predOut)).length = 3
    rw [Finset.length_sort, hwait, Finset.card_fin]
  have hnodup : L.Nodup :=
    Finset.sort_nodup (waitingSet req (fun _ ↦ none) 0) (lexNatLe predOut)
  have hpair : L.Pairwise (lexNatLe predOut) :=
    Finset.pairwise_sort (waitingSet req (fun _ ↦ none) 0) (lexNatLe predOut)
  match L, hlen, hpair, hnodup with
  | [a, b, c], _, hp, hnd =>
    rcases List.pairwise_cons.mp hp with ⟨habc, hbc⟩
    rcases List.nodup_cons.mp hnd with ⟨hnd_a, hnd_bc⟩
    have hab_le : a ≤ b := hmono a b (habc b (by simp))
    have hbc_le : b ≤ c := hmono b c ((List.pairwise_cons.mp hbc).1 c (by simp))
    have hab_ne : a ≠ b := fun h ↦ hnd_a (by simp [h])
    have hbc_ne : b ≠ c := fun h ↦ (List.nodup_cons.mp hnd_bc).1 (by simp [h])
    have hab : a < b := lt_of_le_of_ne hab_le hab_ne
    have hbc' : b < c := lt_of_le_of_ne hbc_le hbc_ne
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    have hc : c = 2 := by omega
    subst ha hb hc; rfl

private lemma sortedWaitingBy_singleton2 {req : Fin 3 → KVRequest} {predOut : Fin 3 → ℕ}
    {started : Fin 3 → Option ℕ} {t : ℕ}
    (hwait : waitingSet req started t = {2}) :
    sortedWaitingBy predOut req started t = [2] := by
  set L := sortedWaitingBy predOut req started t
  have hmem : (2 : Fin 3) ∈ L := by
    change (2 : Fin 3) ∈ (waitingSet req started t).sort (lexNatLe predOut)
    rw [Finset.mem_sort, hwait]
    exact Finset.mem_singleton_self 2
  have hlen : L.length = 1 := by
    change ((waitingSet req started t).sort (lexNatLe predOut)).length = 1
    rw [Finset.length_sort, hwait, Finset.card_singleton]
  match L, hlen, hmem with
  | [a], _, hm =>
    simp only [List.mem_singleton] at hm
    subst hm; rfl

private theorem witnessReq_mcsf_starts :
    (mcsfSchedule 16 witnessReq witnessPredOut).start 0 = 0 ∧
      (mcsfSchedule 16 witnessReq witnessPredOut).start 1 = 0 ∧
      (mcsfSchedule 16 witnessReq witnessPredOut).start 2 = 2 := by
  let st₀ : Fin 3 → Option ℕ := fun _ ↦ none
  let st₂ : Fin 3 → Option ℕ := fun i ↦ if i.1 < 2 then some 0 else some 2
  have hL0 : sortedWaitingBy witnessPredOut witnessReq st₀ 0 = [0, 1, 2] := by
    refine sortedWaitingBy_univ_fin3 witnessReq_harr (fun a b hab ↦ ?_)
    fin_cases a <;> fin_cases b <;>
      simp [lexNatLe_iff, witnessPredOut] at hab <;> decide
  have hfeas01 : IsBatchFeasible 16 witnessReq witnessPredOut st₀ 0 {0, 1} := by
    rw [isBatchFeasible_iff_bounded]
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    have hmax : maxPredHorizon witnessPredOut st₀ 0 = 5 := by
      dsimp only [st₀]; rw [maxPredHorizon_def]; decide
    rw [hmax] at ht'_hi
    interval_cases t' <;> decide
  have hnot012 : ¬ IsBatchFeasible 16 witnessReq witnessPredOut st₀ 0 {0, 1, 2} := by
    intro h
    have h4 := h 4 (by decide)
    have hval : predMemStep witnessReq witnessPredOut st₀ 0 {0, 1, 2} 4 = 21 := by
      decide
    omega
  have hsel0 : mcsfSelectBatch 16 witnessReq witnessPredOut st₀ 0 = {0, 1} := by
    obtain ⟨k, hklen, heq, hpref⟩ :=
      mcsfSelectBatch_eq_longest_feasible_prefix isBatchFeasible_witness_empty_zero
    rw [hL0] at heq hpref hklen
    dsimp only [List.length_cons, List.length_nil] at hklen
    have hk2 : 2 ≤ k := by
      rw [← hpref 2 (by decide)]
      have hset : ([0, 1, 2].take 2).toFinset = ({0, 1} : Finset (Fin 3)) := by decide
      rw [hset]
      exact hfeas01
    have hklt3 : k < 3 := by
      by_contra hge
      have hk3 : k = 3 := by omega
      subst hk3
      have h3 := (hpref 3 le_rfl).mpr le_rfl
      have hset : ([0, 1, 2].take 3).toFinset = ({0, 1, 2} : Finset (Fin 3)) := by decide
      rw [hset] at h3
      exact hnot012 h3
    have hk_eq : k = 2 := by omega
    subst hk_eq
    rw [heq]; decide
  have hrun0 : greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut 0 =
      witnessStarted2 := by
    change advanceStarted st₀ 0 (mcsfSelectBatch 16 witnessReq witnessPredOut st₀ 0) =
      witnessStarted2
    rw [hsel0]
    ext i
    fin_cases i <;> rfl
  have hL1 : sortedWaitingBy witnessPredOut witnessReq witnessStarted2 1 = [2] := by
    refine sortedWaitingBy_singleton2 ?_
    ext i
    fin_cases i <;> simp [mem_waitingSet, witnessStarted2, witnessReq]
  have hnot2_1 : ¬ IsBatchFeasible 16 witnessReq witnessPredOut witnessStarted2 1 {2} := by
    intro h
    have h4 := h 4 (by decide)
    have hval : predMemStep witnessReq witnessPredOut witnessStarted2 1 {2} 4 = 20 := by
      decide
    omega
  have hfeas1_empty : IsBatchFeasible 16 witnessReq witnessPredOut witnessStarted2 1 ∅ := by
    rw [isBatchFeasible_iff_bounded]
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    have hmax : maxPredHorizon witnessPredOut witnessStarted2 1 = 6 := by
      rw [maxPredHorizon_def]; decide
    rw [hmax] at ht'_hi
    interval_cases t' <;> decide
  have hsel1 : mcsfSelectBatch 16 witnessReq witnessPredOut witnessStarted2 1 = ∅ := by
    obtain ⟨k, hklen, heq, hpref⟩ :=
      mcsfSelectBatch_eq_longest_feasible_prefix hfeas1_empty
    rw [hL1] at heq hpref hklen
    dsimp only [List.length_cons, List.length_nil] at hklen
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : k = 1 := by omega
      subst hk1
      have h1 := (hpref 1 le_rfl).mpr le_rfl
      have hset : ([2].take 1).toFinset = ({2} : Finset (Fin 3)) := by decide
      rw [hset] at h1
      exact hnot2_1 h1
    subst hk0
    rw [heq]; decide
  have hrun1 : greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut 1 =
      witnessStarted2 := by
    change advanceStarted (greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut 0) 1
      (mcsfSelectBatch 16 witnessReq witnessPredOut
        (greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut 0) 1) = witnessStarted2
    rw [hrun0, hsel1]
    ext i
    fin_cases i <;> rfl
  have hL2 : sortedWaitingBy witnessPredOut witnessReq witnessStarted2 2 = [2] := by
    refine sortedWaitingBy_singleton2 ?_
    ext i
    fin_cases i <;> simp [mem_waitingSet, witnessStarted2, witnessReq]
  have hsel2 : mcsfSelectBatch 16 witnessReq witnessPredOut witnessStarted2 2 = {2} := by
    obtain ⟨k, hklen, heq, hpref⟩ :=
      mcsfSelectBatch_eq_longest_feasible_prefix witnessStarted2_batch_feasible.1
    rw [hL2] at heq hpref hklen
    dsimp only [List.length_cons, List.length_nil] at hklen
    have hk1 : 1 ≤ k := by
      rw [← hpref 1 le_rfl]
      have hset : ([2].take 1).toFinset = ({2} : Finset (Fin 3)) := by decide
      rw [hset]
      exact witnessStarted2_batch_feasible.2
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [heq]; decide
  have hrun2 : greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut 2 = st₂ := by
    change advanceStarted (greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut 1) 2
      (mcsfSelectBatch 16 witnessReq witnessPredOut
        (greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut 1) 2) = st₂
    rw [hrun1, hsel2]
    ext i
    fin_cases i <;> rfl
  have hrun_ge2 : ∀ k : ℕ,
      greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut (2 + k) = st₂ := by
    intro k
    induction k with
    | zero => exact hrun2
    | succ m ih =>
      change advanceStarted
          (greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut (2 + m))
          (2 + m + 1)
          (mcsfSelectBatch 16 witnessReq witnessPredOut
            (greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut (2 + m)) (2 + m + 1)) =
        st₂
      rw [ih]
      ext i
      fin_cases i <;> rfl
  have hH : greedyHorizon witnessReq witnessPredOut = 2 + 15 := by decide
  have hfinal : greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut
      (greedyHorizon witnessReq witnessPredOut) = st₂ := by
    rw [hH]
    exact hrun_ge2 15
  refine ⟨?_, ?_, ?_⟩ <;>
    · change (greedyRunRounds witnessPredOut 16 witnessReq witnessPredOut
        (greedyHorizon witnessReq witnessPredOut) _).getD 0 = _
      rw [hfinal]
      rfl

/-- Unconditional non-degenerate witness verifying that the joint hypotheses of
`mcsf_competitive_robust`, `mcsf_competitive_exact`, and `mcsf_round_complexity_bound` are
simultaneously satisfied on a concrete multi-round `3`-request instance (`M = 16`, `s = 3`, distinct
output lengths `(2, 3, 4)`, imperfect predictions `(4, 5, 5)` with `α = 2`, `1 ≤ optLatency`,
nonempty `S^{(2)} = {1}`, completed request `0` cleared at `t = p₀ + o₀ = 2 < p₀ + predOut 0 = 4`,
and `mcsfSchedule` starting requests at rounds `(0, 0, 2)`). -/
theorem mcsf_competitive_joint_witness :
    ∃ (M s : ℕ) (α : ℝ) (req : Fin 3 → KVRequest) (predOut : Fin 3 → ℕ)
      (started : Fin 3 → Option ℕ) (t : ℕ),
      (∀ i, (req i).arrival = 0) ∧
      (∀ i, (req i).promptSize = s) ∧
      (∀ i, 1 ≤ (req i).outputLen) ∧
      (∀ i, (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ)) ∧
      1 ≤ α ∧
      (∀ i, 2 * (s + predOut i) ≤ M) ∧
      (∀ i, 2 * (s + (req i).outputLen) ≤ M) ∧
      1 ≤ optLatency M req ∧
      (0 : Fin 3) ∉ ongoingSet req started t ∧
      (1 : Fin 3) ∈ ongoingSet req started t ∧
      (ongoingSet req started t).Nonempty ∧
      IsBatchFeasible M req predOut started t ∅ ∧
      IsBatchFeasible M req predOut started t {2} ∧
      (mcsfSchedule M req predOut).start 0 = 0 ∧
      (mcsfSchedule M req predOut).start 1 = 0 ∧
      (mcsfSchedule M req predOut).start 2 = t ∧
      IsFeasibleSchedule M req (mcsfSchedule M req predOut) ∧
      ((mcsfSchedule M req predOut).totalLatency req : ℝ) ≤
        9216 * α ^ 5 * (optLatency M req : ℝ) ∧
      ((mcsfSchedule M req (fun i ↦ (req i).outputLen)).totalLatency req : ℝ) ≤
        9216 * (optLatency M req : ℝ) ∧
      mcsfTestedCandidatesCount M req predOut started t ≤ M + 1 ∧
      mcsfRoundCompletionChecks M req predOut started t ≤ (M + 1) ^ 2 := by
  have hrob := mcsf_competitive_robust (M := 16) (s := 3) (α := 2)
    witnessReq_harr witnessReq_hprompt witnessReq_hpos witnessReq_hpred (by norm_num) witnessReq_hM
  have hex := mcsf_competitive_exact (M := 16) (s := 3)
    witnessReq_harr witnessReq_hprompt witnessReq_hpos witnessReq_hM_exact
  obtain ⟨h0_out, h1_in, hS_ne⟩ := witnessStarted2_ongoing_clear
  obtain ⟨hfeas_empty, hfeas_two⟩ := witnessStarted2_batch_feasible
  obtain ⟨hst0, hst1, hst2⟩ := witnessReq_mcsf_starts
  have hcomp := mcsf_round_complexity_bound (M := 16) (req := witnessReq)
    (predOut := witnessPredOut) (started := witnessStarted2) (t := 2)
    (fun i ↦ le_trans (witnessReq_hpos i) (witnessReq_hpred i).1)
    (fun i ↦ (witnessReq_hpred i).1) hfeas_empty
  exact ⟨16, 3, 2, witnessReq, witnessPredOut, witnessStarted2, 2,
    witnessReq_harr, witnessReq_hprompt, witnessReq_hpos, witnessReq_hpred,
    by norm_num, witnessReq_hM, witnessReq_hM_exact, witnessReq_opt_pos,
    h0_out, h1_in, hS_ne, hfeas_empty, hfeas_two, hst0, hst1, hst2,
    hrob.1, hrob.2, hex.2, hcomp.1, hcomp.2⟩

/-- Explicit completion-clearing witness on `M = 8`, `req _ = ⟨0, 0, 1⟩`, `predOut _ = 4`:
requests `0` and `1` start at round `0` and finish at `t = 1`, clearing `S^{(1)} = ∅` before
`p + predOut i = 4`, so request `2` starts at round `1` and `totalLatency = 4`. -/
theorem mcsf_completion_clearing_witness :
    let req : Fin 3 → KVRequest := fun _ ↦ ⟨0, 0, 1⟩
    let predOut : Fin 3 → ℕ := fun _ ↦ 4
    let sched := mcsfSchedule 8 req predOut
    sched.start 0 = 0 ∧ sched.start 1 = 0 ∧ sched.start 2 = 1 ∧
      sched.totalLatency req = 4 := by
  let req : Fin 3 → KVRequest := fun _ ↦ ⟨0, 0, 1⟩
  let predOut : Fin 3 → ℕ := fun _ ↦ 4
  let st₀ : Fin 3 → Option ℕ := fun _ ↦ none
  let st₁ : Fin 3 → Option ℕ := fun i ↦ if i.1 < 2 then some 0 else none
  let st₂ : Fin 3 → Option ℕ := fun i ↦ if i.1 < 2 then some 0 else some 1
  have hL0 : sortedWaitingBy predOut req st₀ 0 = [0, 1, 2] := by
    refine sortedWaitingBy_univ_fin3 (fun _ ↦ rfl) (fun a b hab ↦ ?_)
    fin_cases a <;> fin_cases b <;> simp [lexNatLe_iff, predOut] at hab <;> decide
  have hfeas0_empty : IsBatchFeasible 8 req predOut st₀ 0 ∅ := by
    intro t' _; rw [predMemStep_def]; simp [st₀]
  have hfeas01 : IsBatchFeasible 8 req predOut st₀ 0 {0, 1} := by
    rw [isBatchFeasible_iff_bounded]
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    have hmax : maxPredHorizon predOut st₀ 0 = 4 := by
      dsimp only [st₀, predOut]; rw [maxPredHorizon_def]; decide
    rw [hmax] at ht'_hi
    interval_cases t' <;> decide
  have hnot012 : ¬ IsBatchFeasible 8 req predOut st₀ 0 {0, 1, 2} := by
    intro h
    have h4 := h 4 (by decide)
    have hval : predMemStep req predOut st₀ 0 {0, 1, 2} 4 = 12 := by decide
    omega
  have hsel0 : mcsfSelectBatch 8 req predOut st₀ 0 = {0, 1} := by
    obtain ⟨k, hklen, heq, hpref⟩ :=
      mcsfSelectBatch_eq_longest_feasible_prefix hfeas0_empty
    rw [hL0] at heq hpref hklen
    dsimp only [List.length_cons, List.length_nil] at hklen
    have hk2 : 2 ≤ k := by
      rw [← hpref 2 (by decide)]
      have hset : ([0, 1, 2].take 2).toFinset = ({0, 1} : Finset (Fin 3)) := by decide
      rwa [hset]
    have hklt3 : k < 3 := by
      by_contra hge
      have hk3 : k = 3 := by omega
      subst hk3
      have h3 := (hpref 3 le_rfl).mpr le_rfl
      have hset : ([0, 1, 2].take 3).toFinset = ({0, 1, 2} : Finset (Fin 3)) := by decide
      rw [hset] at h3
      exact hnot012 h3
    have hk_eq : k = 2 := by omega
    subst hk_eq
    rw [heq]; decide
  have hrun0 : greedyRunRounds predOut 8 req predOut 0 = st₁ := by
    change advanceStarted st₀ 0 (mcsfSelectBatch 8 req predOut st₀ 0) = st₁
    rw [hsel0]
    ext i
    fin_cases i <;> rfl
  have hL1 : sortedWaitingBy predOut req st₁ 1 = [2] := by
    refine sortedWaitingBy_singleton2 ?_
    ext i
    fin_cases i <;> simp [mem_waitingSet, st₁, req]
  have hfeas1_empty : IsBatchFeasible 8 req predOut st₁ 1 ∅ := by
    rw [isBatchFeasible_iff_bounded]
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    have hmax : maxPredHorizon predOut st₁ 1 = 5 := by
      dsimp only [st₁, predOut]; rw [maxPredHorizon_def]; decide
    rw [hmax] at ht'_hi
    interval_cases t' <;> decide
  have hfeas1_2 : IsBatchFeasible 8 req predOut st₁ 1 {2} := by
    rw [isBatchFeasible_iff_bounded]
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    have hmax : maxPredHorizon predOut st₁ 1 = 5 := by
      dsimp only [st₁, predOut]; rw [maxPredHorizon_def]; decide
    rw [hmax] at ht'_hi
    interval_cases t' <;> decide
  have hsel1 : mcsfSelectBatch 8 req predOut st₁ 1 = {2} := by
    obtain ⟨k, hklen, heq, hpref⟩ :=
      mcsfSelectBatch_eq_longest_feasible_prefix hfeas1_empty
    rw [hL1] at heq hpref hklen
    dsimp only [List.length_cons, List.length_nil] at hklen
    have hk1 : 1 ≤ k := by
      rw [← hpref 1 le_rfl]
      have hset : ([2].take 1).toFinset = ({2} : Finset (Fin 3)) := by decide
      rwa [hset]
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [heq]; decide
  have hrun1 : greedyRunRounds predOut 8 req predOut 1 = st₂ := by
    change advanceStarted (greedyRunRounds predOut 8 req predOut 0) 1
      (mcsfSelectBatch 8 req predOut (greedyRunRounds predOut 8 req predOut 0) 1) = st₂
    rw [hrun0, hsel1]
    ext i
    fin_cases i <;> rfl
  have hrun_ge1 : ∀ k : ℕ, greedyRunRounds predOut 8 req predOut (1 + k) = st₂ := by
    intro k
    induction k with
    | zero => exact hrun1
    | succ m ih =>
      change advanceStarted (greedyRunRounds predOut 8 req predOut (1 + m)) (1 + m + 1)
        (mcsfSelectBatch 8 req predOut (greedyRunRounds predOut 8 req predOut (1 + m))
          (1 + m + 1)) = st₂
      rw [ih]
      ext i
      fin_cases i <;> rfl
  have hH : greedyHorizon req predOut = 1 + 14 := by decide
  have hfinal : greedyRunRounds predOut 8 req predOut (greedyHorizon req predOut) = st₂ := by
    rw [hH]
    exact hrun_ge1 14
  have hs0 : (mcsfSchedule 8 req predOut).start 0 = 0 := by
    change (greedyRunRounds predOut 8 req predOut (greedyHorizon req predOut) 0).getD 0 = 0
    rw [hfinal]; rfl
  have hs1 : (mcsfSchedule 8 req predOut).start 1 = 0 := by
    change (greedyRunRounds predOut 8 req predOut (greedyHorizon req predOut) 1).getD 0 = 0
    rw [hfinal]; rfl
  have hs2 : (mcsfSchedule 8 req predOut).start 2 = 1 := by
    change (greedyRunRounds predOut 8 req predOut (greedyHorizon req predOut) 2).getD 0 = 1
    rw [hfinal]; rfl
  refine ⟨hs0, hs1, hs2, ?_⟩
  change (mcsfSchedule 8 req predOut).totalLatency req = 4
  rw [KVSchedule.totalLatency_def, Fin.sum_univ_three]
  simp only [KVSchedule.latency_apply, KVSchedule.completion_apply, hs0, hs1, hs2, req]

private def seqStartTime {n : ℕ} (req : Fin n → KVRequest) : ℕ → ℕ
  | 0 => if h : 0 < n then (req ⟨0, h⟩).arrival else 0
  | k + 1 =>
    if h : k + 1 < n then max (req ⟨k + 1, h⟩).arrival (seqStartTime req k +
      (req ⟨k, by omega⟩).outputLen)
    else 0

private lemma seqStartTime_zero {n : ℕ} (req : Fin n → KVRequest) (h : 0 < n) :
    seqStartTime req 0 = (req ⟨0, h⟩).arrival := by
  dsimp [seqStartTime]; split_ifs; rfl

private lemma seqStartTime_succ {n : ℕ} (req : Fin n → KVRequest) (k : ℕ) (h : k + 1 < n) :
    seqStartTime req (k + 1) =
      max (req ⟨k + 1, h⟩).arrival (seqStartTime req k + (req ⟨k, by omega⟩).outputLen) := by
  dsimp [seqStartTime]; split_ifs; rfl

private lemma seqStartTime_spec {n : ℕ} (req : Fin n → KVRequest) (k : ℕ) (hk : k < n) :
    (req ⟨k, hk⟩).arrival ≤ seqStartTime req k ∧
      ∀ j (hj : j < k), seqStartTime req j + (req ⟨j, by omega⟩).outputLen ≤
        seqStartTime req k := by
  induction k with
  | zero =>
    rw [seqStartTime_zero req hk]; exact ⟨le_rfl, fun _ hj ↦ by omega⟩
  | succ m ih =>
    rw [seqStartTime_succ req m hk]
    obtain ⟨harr, hprev⟩ := ih (by omega)
    refine ⟨le_max_left _ _, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact le_trans (hprev j hlt) (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
    · exact le_max_right _ _

private def seqOnlineAlg : DeterministicOnlineAlg where
  schedule {n} _ req := ⟨fun i ↦ seqStartTime req i.val⟩
  feasible {n} M req hvalid := by
    refine ⟨fun i ↦ (seqStartTime_spec req i.val i.2).1, fun t ↦ ?_⟩
    rw [KVSchedule.memUsageAt_eq_sum_ite]
    by_cases hact : ∃ i₀ : Fin n,
        (⟨fun i ↦ seqStartTime req i.val⟩ : KVSchedule (Fin n)).isActiveAt req i₀ t
    · obtain ⟨i₀, hi₀⟩ := hact
      have huniq : ∀ j : Fin n,
          (⟨fun i ↦ seqStartTime req i.val⟩ : KVSchedule (Fin n)).isActiveAt req j t → j = i₀ := by
        intro j hj; by_contra hne
        have hval_ne : j.val ≠ i₀.val := fun h ↦ hne (Fin.ext h)
        simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hj hi₀
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hgap := (seqStartTime_spec req i₀.val i₀.2).2 j.val hlt
          rw [show (⟨j.val, j.2⟩ : Fin n) = j from rfl] at hgap
          omega
        · have hgap := (seqStartTime_spec req j.val j.2).2 i₀.val hgt
          rw [show (⟨i₀.val, i₀.2⟩ : Fin n) = i₀ from rfl] at hgap
          omega
      rw [Finset.sum_eq_single i₀]
      · simp only [hi₀, ↓reduceIte]
        simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hi₀
        have hp := (hvalid i₀).2; rw [KVRequest.peakMem_apply] at hp; omega
      · intro j _ hjne; rw [ite_eq_right_iff]; intro hj; exact absurd (huniq j hj) hjne
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    · push Not at hact
      rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (hact i)))]
      exact Nat.zero_le _
  nonAnticipative {n₁ n₂} _ t req₁ req₂ _ _ hpref htail₁ htail₂ m h₁ h₂ := by
    have hagree : ∀ k (hk₁ : k < n₁) (hk₂ : k < n₂),
        (seqStartTime req₁ k ≤ t ∨ seqStartTime req₂ k ≤ t) →
          seqStartTime req₁ k = seqStartTime req₂ k := by
      intro k
      induction k with
      | zero =>
        intro hk₁ hk₂ hle
        rw [seqStartTime_zero req₁ hk₁, seqStartTime_zero req₂ hk₂] at hle ⊢
        rw [hpref 0 hk₁ hk₂ hle]
      | succ r ih =>
        intro hk₁ hk₂ hle
        rw [seqStartTime_succ req₁ r hk₁, seqStartTime_succ req₂ r hk₂] at hle ⊢
        have harr_r1 : (req₁ ⟨r + 1, hk₁⟩).arrival ≤ t ∨ (req₂ ⟨r + 1, hk₂⟩).arrival ≤ t := by
          rcases hle with h1 | h2
          · exact Or.inl (le_trans (le_max_left _ _) h1)
          · exact Or.inr (le_trans (le_max_left _ _) h2)
        have hprev_le : seqStartTime req₁ r ≤ t ∨ seqStartTime req₂ r ≤ t := by
          rcases hle with h1 | h2
          · exact Or.inl (le_trans (Nat.le_add_right _ _) (le_trans (le_max_right _ _) h1))
          · exact Or.inr (le_trans (Nat.le_add_right _ _) (le_trans (le_max_right _ _) h2))
        have harr_r : (req₁ ⟨r, by omega⟩).arrival ≤ t ∨ (req₂ ⟨r, by omega⟩).arrival ≤ t := by
          rcases hprev_le with h1 | h2
          · exact Or.inl (le_trans (seqStartTime_spec req₁ r (by omega)).1 h1)
          · exact Or.inr (le_trans (seqStartTime_spec req₂ r (by omega)).1 h2)
        rw [hpref (r + 1) hk₁ hk₂ harr_r1, hpref r (by omega) (by omega) harr_r,
          ih (by omega) (by omega) hprev_le]
    constructor
    · intro h1; exact (hagree m h₁ h₂ (Or.inl (le_of_eq h1))).symm.trans h1
    · intro h2; exact (hagree m h₁ h₂ (Or.inr (le_of_eq h2))).trans h2

/-- Unconditional non-degenerate witness verifying
`exists_adversarial_instance_competitive_ratio_ge` on a concrete `DeterministicOnlineAlg`
(`seqOnlineAlg`) with `k = 2` (`M = 16`, `n = 9`). -/
theorem adversarial_lower_bound_joint_witness :
    ∃ (alg : DeterministicOnlineAlg) (req : Fin 9 → KVRequest),
      IsValidKVInstance 16 req ∧
      1 ≤ optLatency 16 req ∧
      (Real.sqrt (16 : ℝ) / 28) * (optLatency 16 req : ℝ) ≤
        ((alg.schedule 16 req).totalLatency req : ℝ) ∧
      (Real.sqrt (2 * ((9 : ℝ) - 1)) / 28) * (optLatency 16 req : ℝ) ≤
        ((alg.schedule 16 req).totalLatency req : ℝ) := by
  obtain ⟨req, hvalid, hopt1, h1, h2⟩ :=
    exists_adversarial_instance_competitive_ratio_ge seqOnlineAlg (k := 2) (by decide)
  exact ⟨seqOnlineAlg, req, hvalid, hopt1, h1, h2⟩

end Witnesses

end Papers.arxiv_2502_07115
