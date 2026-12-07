module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Positivity

/-!
# Sparse Snapshot-Trigger Schedules and Series Bounds (`arXiv:2406.04731v1`)

Formalizes the deterministic stage-trigger schedules, snapshot-lag invariants, sparse full-gradient
recomputation counts, first-order oracle (FO) accounting, and harmonic/quadratic-reciprocal series
bounds from `arXiv:2406.04731v1`:

1. **CSVRG snapshot-trigger schedule**: `csvrgTrigger`,
   `csvrgPrevAtFum`, `csvrgPrevAfter`,
   `csvrgPrevBeforeRaw`, `csvrgPrevBefore`,
   `csvrgFumPrevRaw`, and `csvrgFumPrev`, together with range invariants
   `1 ≤ prev ≤ i - 1` for `2 ≤ i`, the raw `initPrev = 0` behavior for `α ≤ 1` vs. `1 < α`, the
   three-case inductive dichotomy for `3 ≤ i`, and sharp stage-lag bounds at `FUM`.
2. **Sparse update cardinality and FO complexity**: `csvrgUpdateStagesRaw`,
   `csvrgUpdateStages`, the logarithmic trigger-count bounds
   `card_csvrgUpdateStages_le` (with strict-slack strengthening
   `card_csvrgUpdateStages_add_one_le`) and
   `card_csvrgUpdateStagesRaw_zero_le`, per-stage snapshot cost
   `csvrgSnapshotFOs`, `sum_csvrgSnapshotFOs_add_one_le`, and cumulative
   FO bound `csvrg_total_fos_le`.
3. **Series bounds**: the harmonic sum bound `sum_inv_Icc_le_one_add_log` and the
   early-stage reciprocal-square sum bound `sum_inv_two_mul_sub_one_sq_le_half`.
4. **Sparse SGD stage-trigger schedule**: `sparseSgdTrigger`,
   `sparseSgdPrevBefore`, `sparseSgdActivePrev`,
   `sparseSgdUpdateStages`, active-stage range and relative-lag bounds, and geometric
   update-count bounds `card_sparseSgdUpdateStages_le` and
   `card_sparseSgdUpdateStages_le_of_le_one`.

## Main declarations

- `csvrgTrigger`, `csvrgTrigger_eq_true_iff`,
  `csvrgTrigger_eq_false_iff`, `csvrgPrevAtFum`,
  `csvrgPrevAfter`, `csvrgPrevBeforeRaw`,
  `csvrgPrevBefore`, `csvrgFumPrevRaw`, `csvrgFumPrev`.
- `csvrgPrevBefore_bounds`, `csvrgFumPrev_bounds`,
  `csvrgFumPrevRaw_zero_bounds`, `csvrgFumPrevRaw_zero_two_of_one_lt`,
  `csvrgFumPrev_trichotomy`, `sub_csvrgFumPrev_le_max`,
  `csvrgFumPrev_lag_ratio_sq_le_max`,
  `sub_csvrgFumPrev_le_of_one_le_mul`,
  `csvrgFumPrev_lag_ratio_sq_le_of_one_le_mul`.
- `csvrgUpdateStagesRaw`, `csvrgUpdateStages`,
  `card_csvrgUpdateStages_add_one_le`, `card_csvrgUpdateStages_le`,
  `card_csvrgUpdateStagesRaw_zero_le`, `csvrgSnapshotFOs`,
  `sum_csvrgSnapshotFOs_add_one_le`, `csvrg_total_fos_le`.
- `sum_inv_Icc_le_one_add_log`,
  `sum_inv_two_mul_sub_one_sq_le_half`.
- `sparseSgdTrigger`, `sparseSgdPrevBefore`,
  `sparseSgdActivePrev`, `sparseSgdActivePrev_bounds`,
  `le_one_add_mul_sparseSgdActivePrev`,
  `sub_sparseSgdActivePrev_div_le`, `sparseSgdUpdateStages`,
  `card_sparseSgdUpdateStages_le`,
  `card_sparseSgdUpdateStages_le_of_le_one`.

## Source correspondence

`arXiv:2406.04731v1`:

- Section 3 (`sections_updated/Algorithm.tex`) and Appendix F.1
  (`appendix_updated/OmittedProofs.tex`,
  lines 1–22): CSVRG snapshot-trigger schedule, sparse update count, and FO accounting.
- Appendix C (`appendix_updated/BiasVariance.tex`, lines 7–11) and Appendix D
  (`appendix_updated/Variance.tex`, lines 26–31): three-case snapshot-index transition dichotomy
  and relative lag bounds at `FUM`.
- Appendix G (`appendix_updated/ConstantApproxSeq.tex`, lines 9–16):
  harmonic sum bound.
- Appendix I (`appendix_updated/LowAccuracyRegime.tex`, lines 28–45 and 75–78): sparse SGD
  stage-trigger schedule and geometric
  trigger-count bound.

## Formalization Notes

In `arXiv:2406.04731v1`:

1. `sections_updated/Algorithm.tex` (`\label{alg:1}`, lines 8–10) initializes `prev ← 0` before
   stage `1` without setting `prev ← 1` after stage `1` (whereas
   `appendix_updated/OmittedProofs.tex`, line 12 begins the snapshot sequence at `z₀ = 1`). When
   `1 < α`, `csvrgFumPrevRaw α 0 2 = 0` (`csvrgFumPrevRaw_zero_two_of_one_lt`),
   whereas `csvrgPrevBefore` (`initPrev = 1`) satisfies `1 ≤ prev ≤ i - 1` unconditionally for all
   `2 ≤ i` and `csvrgFumPrevRaw α 0 i` satisfies `1 ≤ prev ≤ i - 1` whenever `α ≤ 1`.
2. `appendix_updated/Variance.tex` (line 28) writes `i - prev ≤ α i` at `FUM`, whereas
   `prev ≤ i - 1` implies `1 ≤ i - prev`, which exceeds `α i` on early stages with `α i < 1`. The
   sharp bound is `(i : ℝ) - prev ≤ max (α * i) 1` (`sub_csvrgFumPrev_le_max`), with
   squared relative lag bounded by `max (α ^ 2) (1 / (2 * i - 1) ^ 2)` whose early-stage excess
   sums to at most `1 / 2` (`sum_inv_two_mul_sub_one_sq_le_half`).
-/

@[expose] public section

namespace Papers.arxiv_2406_04731

/-! ### CSVRG snapshot-trigger schedule -/

section CsvrgSchedule

/-- Boolean snapshot-recomputation trigger testing whether the stage lag `i - prev` is at least
`α * i`. -/
noncomputable def csvrgTrigger (α : ℝ) (prev i : ℕ) : Bool :=
  decide (α * (i : ℝ) ≤ (i : ℝ) - (prev : ℝ))

lemma csvrgTrigger_def (α : ℝ) (prev i : ℕ) :
    csvrgTrigger α prev i = decide (α * (i : ℝ) ≤ (i : ℝ) - (prev : ℝ)) := rfl

@[simp, grind =]
lemma csvrgTrigger_eq_true_iff (α : ℝ) (prev i : ℕ) :
    csvrgTrigger α prev i = true ↔ α * (i : ℝ) ≤ (i : ℝ) - (prev : ℝ) :=
  decide_eq_true_iff

@[simp, grind =]
lemma csvrgTrigger_eq_false_iff (α : ℝ) (prev i : ℕ) :
    csvrgTrigger α prev i = false ↔ (i : ℝ) - (prev : ℝ) < α * (i : ℝ) := by
  rw [csvrgTrigger_def, decide_eq_false_iff_not, not_le]

/-- Snapshot stage index passed into the inner variance-reduced subroutine at stage `i`: reset to
`i - 1` when `csvrgTrigger α prevBefore i` fires, and kept at `prevBefore` otherwise. -/
noncomputable def csvrgPrevAtFum (α : ℝ) (prevBefore i : ℕ) : ℕ :=
  if csvrgTrigger α prevBefore i then i - 1 else prevBefore

lemma csvrgPrevAtFum_def (α : ℝ) (prevBefore i : ℕ) :
    csvrgPrevAtFum α prevBefore i =
      if csvrgTrigger α prevBefore i then i - 1 else prevBefore := rfl

@[simp, grind =]
lemma csvrgPrevAtFum_of_trigger_true {α : ℝ} {prevBefore i : ℕ}
    (h : csvrgTrigger α prevBefore i = true) :
    csvrgPrevAtFum α prevBefore i = i - 1 := by
  rw [csvrgPrevAtFum_def, h]
  rfl

@[simp, grind =]
lemma csvrgPrevAtFum_of_trigger_false {α : ℝ} {prevBefore i : ℕ}
    (h : csvrgTrigger α prevBefore i = false) :
    csvrgPrevAtFum α prevBefore i = prevBefore := by
  rw [csvrgPrevAtFum_def, h]
  rfl

/-- Snapshot stage index at the end of stage `i`: updated to `i` when
`csvrgTrigger α prevBefore i` fires, and kept at `prevBefore` otherwise. -/
noncomputable def csvrgPrevAfter (α : ℝ) (prevBefore i : ℕ) : ℕ :=
  if csvrgTrigger α prevBefore i then i else prevBefore

lemma csvrgPrevAfter_def (α : ℝ) (prevBefore i : ℕ) :
    csvrgPrevAfter α prevBefore i =
      if csvrgTrigger α prevBefore i then i else prevBefore := rfl

@[simp, grind =]
lemma csvrgPrevAfter_of_trigger_true {α : ℝ} {prevBefore i : ℕ}
    (h : csvrgTrigger α prevBefore i = true) :
    csvrgPrevAfter α prevBefore i = i := by
  rw [csvrgPrevAfter_def, h]
  rfl

@[simp, grind =]
lemma csvrgPrevAfter_of_trigger_false {α : ℝ} {prevBefore i : ℕ}
    (h : csvrgTrigger α prevBefore i = false) :
    csvrgPrevAfter α prevBefore i = prevBefore := by
  rw [csvrgPrevAfter_def, h]
  rfl

/-- Snapshot index entering stage `i` for an arbitrary initial value `initPrev` prior to stage `2`:
equal to `initPrev` for `i ≤ 2`, and recursively updated via `csvrgPrevAfter` from stage `2`
onward. -/
noncomputable def csvrgPrevBeforeRaw (α : ℝ) (initPrev : ℕ) : ℕ → ℕ
  | 0 => initPrev
  | 1 => initPrev
  | 2 => initPrev
  | m + 3 => csvrgPrevAfter α (csvrgPrevBeforeRaw α initPrev (m + 2)) (m + 2)

@[simp, grind =]
lemma csvrgPrevBeforeRaw_zero (α : ℝ) (initPrev : ℕ) :
    csvrgPrevBeforeRaw α initPrev 0 = initPrev := rfl

@[simp, grind =]
lemma csvrgPrevBeforeRaw_one (α : ℝ) (initPrev : ℕ) :
    csvrgPrevBeforeRaw α initPrev 1 = initPrev := rfl

@[simp, grind =]
lemma csvrgPrevBeforeRaw_two (α : ℝ) (initPrev : ℕ) :
    csvrgPrevBeforeRaw α initPrev 2 = initPrev := rfl

@[simp, grind =]
lemma csvrgPrevBeforeRaw_add_three (α : ℝ) (initPrev m : ℕ) :
    csvrgPrevBeforeRaw α initPrev (m + 3) =
      csvrgPrevAfter α (csvrgPrevBeforeRaw α initPrev (m + 2)) (m + 2) := rfl

/-- For `i ≤ 2`, `csvrgPrevBeforeRaw α initPrev i` equals `initPrev`. -/
lemma csvrgPrevBeforeRaw_of_le_two (α : ℝ) (initPrev : ℕ) {i : ℕ} (hi : i ≤ 2) :
    csvrgPrevBeforeRaw α initPrev i = initPrev := by
  rcases i with _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · omega

/-- Step recursion for `csvrgPrevBeforeRaw` from stage `i ≥ 2` to stage `i + 1`. -/
lemma csvrgPrevBeforeRaw_add_one (α : ℝ) (initPrev : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    csvrgPrevBeforeRaw α initPrev (i + 1) =
      csvrgPrevAfter α (csvrgPrevBeforeRaw α initPrev i) i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 m]
  rfl

/-- Predecessor-indexed recursion for `csvrgPrevBeforeRaw` at stage `i ≥ 3`. -/
lemma csvrgPrevBeforeRaw_eq_prevAfter_sub_one (α : ℝ) (initPrev : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    csvrgPrevBeforeRaw α initPrev i =
      csvrgPrevAfter α (csvrgPrevBeforeRaw α initPrev (i - 1)) (i - 1) := by
  have hi2 : 2 ≤ i - 1 := by omega
  have hsub : i - 1 + 1 = i := by omega
  rw [← hsub, csvrgPrevBeforeRaw_add_one α initPrev hi2]
  simp only [Nat.add_sub_cancel]

/-- Snapshot stage index entering stage `i` under CSVRG with initial snapshot stage `1`. -/
noncomputable def csvrgPrevBefore (α : ℝ) (i : ℕ) : ℕ :=
  csvrgPrevBeforeRaw α 1 i

lemma csvrgPrevBefore_def (α : ℝ) (i : ℕ) :
    csvrgPrevBefore α i = csvrgPrevBeforeRaw α 1 i := rfl

@[simp, grind =]
lemma csvrgPrevBefore_zero (α : ℝ) : csvrgPrevBefore α 0 = 1 := rfl

@[simp, grind =]
lemma csvrgPrevBefore_one (α : ℝ) : csvrgPrevBefore α 1 = 1 := rfl

@[simp, grind =]
lemma csvrgPrevBefore_two (α : ℝ) : csvrgPrevBefore α 2 = 1 := rfl

@[simp, grind =]
lemma csvrgPrevBefore_add_three (α : ℝ) (m : ℕ) :
    csvrgPrevBefore α (m + 3) = csvrgPrevAfter α (csvrgPrevBefore α (m + 2)) (m + 2) := rfl

/-- For `i ≤ 2`, `csvrgPrevBefore α i` equals `1`. -/
lemma csvrgPrevBefore_of_le_two (α : ℝ) {i : ℕ} (hi : i ≤ 2) :
    csvrgPrevBefore α i = 1 :=
  csvrgPrevBeforeRaw_of_le_two α 1 hi

/-- Step recursion for `csvrgPrevBefore` from stage `i ≥ 2` to stage `i + 1`. -/
lemma csvrgPrevBefore_add_one (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    csvrgPrevBefore α (i + 1) = csvrgPrevAfter α (csvrgPrevBefore α i) i :=
  csvrgPrevBeforeRaw_add_one α 1 hi

/-- Predecessor-indexed recursion for `csvrgPrevBefore` at stage `i ≥ 3`. -/
lemma csvrgPrevBefore_eq_prevAfter_sub_one (α : ℝ) {i : ℕ} (hi : 3 ≤ i) :
    csvrgPrevBefore α i = csvrgPrevAfter α (csvrgPrevBefore α (i - 1)) (i - 1) :=
  csvrgPrevBeforeRaw_eq_prevAfter_sub_one α 1 hi

/-- Active snapshot stage index during the inner subroutine at stage `i` for general `initPrev`. -/
noncomputable def csvrgFumPrevRaw (α : ℝ) (initPrev i : ℕ) : ℕ :=
  csvrgPrevAtFum α (csvrgPrevBeforeRaw α initPrev i) i

lemma csvrgFumPrevRaw_def (α : ℝ) (initPrev i : ℕ) :
    csvrgFumPrevRaw α initPrev i = csvrgPrevAtFum α (csvrgPrevBeforeRaw α initPrev i) i := rfl

@[simp, grind =]
lemma csvrgFumPrevRaw_of_trigger_true {α : ℝ} {initPrev i : ℕ}
    (h : csvrgTrigger α (csvrgPrevBeforeRaw α initPrev i) i = true) :
    csvrgFumPrevRaw α initPrev i = i - 1 :=
  csvrgPrevAtFum_of_trigger_true h

@[simp, grind =]
lemma csvrgFumPrevRaw_of_trigger_false {α : ℝ} {initPrev i : ℕ}
    (h : csvrgTrigger α (csvrgPrevBeforeRaw α initPrev i) i = false) :
    csvrgFumPrevRaw α initPrev i = csvrgPrevBeforeRaw α initPrev i :=
  csvrgPrevAtFum_of_trigger_false h

/-- Active snapshot stage index during the inner subroutine at stage `i` under CSVRG (`initPrev`
equal to `1`). -/
noncomputable def csvrgFumPrev (α : ℝ) (i : ℕ) : ℕ :=
  csvrgFumPrevRaw α 1 i

lemma csvrgFumPrev_def (α : ℝ) (i : ℕ) :
    csvrgFumPrev α i = csvrgFumPrevRaw α 1 i := rfl

/-- Characterization of `csvrgFumPrev` directly in terms of `csvrgPrevAtFum` and
`csvrgPrevBefore`. -/
lemma csvrgFumPrev_eq_csvrgPrevAtFum (α : ℝ) (i : ℕ) :
    csvrgFumPrev α i = csvrgPrevAtFum α (csvrgPrevBefore α i) i := rfl

@[simp, grind =]
lemma csvrgFumPrev_of_trigger_true {α : ℝ} {i : ℕ}
    (h : csvrgTrigger α (csvrgPrevBefore α i) i = true) :
    csvrgFumPrev α i = i - 1 :=
  csvrgPrevAtFum_of_trigger_true h

@[simp, grind =]
lemma csvrgFumPrev_of_trigger_false {α : ℝ} {i : ℕ}
    (h : csvrgTrigger α (csvrgPrevBefore α i) i = false) :
    csvrgFumPrev α i = csvrgPrevBefore α i :=
  csvrgPrevAtFum_of_trigger_false h

/-! ### Range invariants and raw initialization behavior -/

private lemma csvrgPrevBeforeRaw_le_sub_one (α : ℝ) {initPrev i : ℕ}
    (hinit : initPrev ≤ 1) (hi : 2 ≤ i) :
    csvrgPrevBeforeRaw α initPrev i ≤ i - 1 := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [csvrgPrevBeforeRaw_two]
    exact hinit
  | succ k hk ih =>
    rw [csvrgPrevBeforeRaw_add_one α initPrev hk, csvrgPrevAfter_def]
    split_ifs <;> omega

/-- For every `α : ℝ` and stage `2 ≤ i`, the pre-stage snapshot index `csvrgPrevBefore α i` lies in
`[1, i - 1]`. -/
theorem csvrgPrevBefore_bounds (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    1 ≤ csvrgPrevBefore α i ∧ csvrgPrevBefore α i ≤ i - 1 := by
  refine ⟨?_, csvrgPrevBeforeRaw_le_sub_one α le_rfl hi⟩
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [csvrgPrevBefore_add_one α hk, csvrgPrevAfter_def]
    split_ifs <;> omega

/-- For `2 ≤ i`, `1 ≤ csvrgPrevBefore α i`. -/
lemma one_le_csvrgPrevBefore (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    1 ≤ csvrgPrevBefore α i :=
  (csvrgPrevBefore_bounds α hi).1

/-- For `2 ≤ i`, `csvrgPrevBefore α i ≤ i - 1`. -/
lemma csvrgPrevBefore_le_sub_one (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    csvrgPrevBefore α i ≤ i - 1 :=
  (csvrgPrevBefore_bounds α hi).2

/-- For `2 ≤ i`, `csvrgPrevBefore α i < i`. -/
lemma csvrgPrevBefore_lt (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    csvrgPrevBefore α i < i := by
  have h := csvrgPrevBefore_le_sub_one α hi
  omega

/-- For every `α : ℝ` and stage `2 ≤ i`, the active subroutine snapshot index `csvrgFumPrev α i`
lies in `[1, i - 1]`. -/
theorem csvrgFumPrev_bounds (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    1 ≤ csvrgFumPrev α i ∧ csvrgFumPrev α i ≤ i - 1 := by
  have hb := csvrgPrevBefore_bounds α hi
  rw [csvrgFumPrev_eq_csvrgPrevAtFum, csvrgPrevAtFum_def]
  split_ifs <;> omega

/-- For `2 ≤ i`, `1 ≤ csvrgFumPrev α i`. -/
lemma one_le_csvrgFumPrev (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    1 ≤ csvrgFumPrev α i :=
  (csvrgFumPrev_bounds α hi).1

/-- For `2 ≤ i`, `csvrgFumPrev α i ≤ i - 1`. -/
lemma csvrgFumPrev_le_sub_one (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    csvrgFumPrev α i ≤ i - 1 :=
  (csvrgFumPrev_bounds α hi).2

/-- For `2 ≤ i`, `csvrgFumPrev α i < i`. -/
lemma csvrgFumPrev_lt (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    csvrgFumPrev α i < i := by
  have h := csvrgFumPrev_le_sub_one α hi
  omega

private lemma csvrgTrigger_zero_two_of_le_one {α : ℝ} (hα : α ≤ 1) :
    csvrgTrigger α 0 2 = true := by
  rw [csvrgTrigger_eq_true_iff]
  norm_num
  linarith

private lemma two_le_csvrgPrevBeforeRaw_zero_of_le_one {α : ℝ} {i : ℕ} (hα : α ≤ 1) (hi : 3 ≤ i) :
    2 ≤ csvrgPrevBeforeRaw α 0 i := by
  induction i, hi using Nat.le_induction with
  | base =>
    change 2 ≤ csvrgPrevBeforeRaw α 0 (0 + 3)
    rw [csvrgPrevBeforeRaw_add_three, csvrgPrevBeforeRaw_two,
      csvrgPrevAfter_of_trigger_true (csvrgTrigger_zero_two_of_le_one hα)]
  | succ k hk ih =>
    have hk2 : 2 ≤ k := by omega
    rw [csvrgPrevBeforeRaw_add_one α 0 hk2, csvrgPrevAfter_def]
    split_ifs <;> omega

/-- Under `initPrev = 0` and `α ≤ 1`, stage `2` triggers a snapshot reset to `1`, so
`csvrgFumPrevRaw α 0 i` lies in `[1, i - 1]` for all `2 ≤ i`. -/
theorem csvrgFumPrevRaw_zero_bounds {α : ℝ} {i : ℕ} (hα : α ≤ 1) (hi : 2 ≤ i) :
    1 ≤ csvrgFumPrevRaw α 0 i ∧ csvrgFumPrevRaw α 0 i ≤ i - 1 := by
  have hle : csvrgPrevBeforeRaw α 0 i ≤ i - 1 :=
    csvrgPrevBeforeRaw_le_sub_one α (Nat.zero_le 1) hi
  rcases eq_or_lt_of_le hi with rfl | hi3
  · rw [csvrgFumPrevRaw_def, csvrgPrevBeforeRaw_two,
      csvrgPrevAtFum_of_trigger_true (csvrgTrigger_zero_two_of_le_one hα)]
    omega
  · have hge : 2 ≤ csvrgPrevBeforeRaw α 0 i :=
      two_le_csvrgPrevBeforeRaw_zero_of_le_one hα hi3
    rw [csvrgFumPrevRaw_def, csvrgPrevAtFum_def]
    split_ifs <;> omega

/-- When `1 < α`, the unadjusted `initPrev = 0` schedule fails to trigger at stage `2` and leaves
`csvrgFumPrevRaw α 0 2 = 0`. -/
theorem csvrgFumPrevRaw_zero_two_of_one_lt {α : ℝ} (hα : 1 < α) :
    csvrgFumPrevRaw α 0 2 = 0 := by
  have hfalse : csvrgTrigger α 0 2 = false := by
    rw [csvrgTrigger_eq_false_iff]
    norm_num
    linarith
  rw [csvrgFumPrevRaw_def, csvrgPrevBeforeRaw_two, csvrgPrevAtFum_of_trigger_false hfalse]

/-- When `1 < α`, `csvrgFumPrevRaw α 0 i = 0` persists at every positive stage `1 ≤ i`. -/
theorem csvrgFumPrevRaw_zero_eq_zero_of_one_lt {α : ℝ} (hα : 1 < α) {i : ℕ} (hi : 1 ≤ i) :
    csvrgFumPrevRaw α 0 i = 0 := by
  have hraw : ∀ m : ℕ, csvrgPrevBeforeRaw α 0 m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rcases le_or_gt (k + 1) 2 with hk2 | hk2
      · exact csvrgPrevBeforeRaw_of_le_two α 0 hk2
      · have hk_ge : 2 ≤ k := by omega
        rw [csvrgPrevBeforeRaw_add_one α 0 hk_ge, ih]
        have hfalse : csvrgTrigger α 0 k = false := by
          rw [csvrgTrigger_eq_false_iff]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          nlinarith
        exact csvrgPrevAfter_of_trigger_false hfalse
  have hfalse : csvrgTrigger α 0 i = false := by
    rw [csvrgTrigger_eq_false_iff]
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    nlinarith
  rw [csvrgFumPrevRaw_def, hraw i, csvrgPrevAtFum_of_trigger_false hfalse]

/-! ### Three-case inductive transition dichotomy (`3 ≤ i`) -/

/-- If the previous stage `i - 1` (`3 ≤ i`) triggered a snapshot update, then the pre-stage
snapshot index entering stage `i` equals `i - 1`. -/
theorem csvrgPrevBefore_eq_sub_one_of_prev_trigger_true {α : ℝ} {i : ℕ} (hi : 3 ≤ i)
    (hprev : csvrgTrigger α (csvrgPrevBefore α (i - 1)) (i - 1) = true) :
    csvrgPrevBefore α i = i - 1 := by
  rw [csvrgPrevBefore_eq_prevAfter_sub_one α hi, csvrgPrevAfter_of_trigger_true hprev]

/-- Second transition case (`3 ≤ i`): when stage `i` does not trigger and stage `i - 1` triggered,
both `csvrgPrevBefore α i` and `csvrgFumPrev α i` equal `i - 1`. -/
theorem csvrgFumPrev_eq_sub_one_of_trigger_false_of_prev_trigger_true {α : ℝ} {i : ℕ} (hi : 3 ≤ i)
    (hcur : csvrgTrigger α (csvrgPrevBefore α i) i = false)
    (hprev : csvrgTrigger α (csvrgPrevBefore α (i - 1)) (i - 1) = true) :
    csvrgPrevBefore α i = i - 1 ∧ csvrgFumPrev α i = i - 1 := by
  have hb : csvrgPrevBefore α i = i - 1 :=
    csvrgPrevBefore_eq_sub_one_of_prev_trigger_true hi hprev
  exact ⟨hb, (csvrgFumPrev_of_trigger_false hcur).trans hb⟩

/-- Third transition case (`3 ≤ i`): when neither stage `i` nor stage `i - 1` triggers, the active
subroutine snapshot index is unchanged (`csvrgFumPrev α i = csvrgFumPrev α (i - 1)`). -/
theorem csvrgFumPrev_eq_prev_of_trigger_false_of_prev_trigger_false {α : ℝ} {i : ℕ} (hi : 3 ≤ i)
    (hcur : csvrgTrigger α (csvrgPrevBefore α i) i = false)
    (hprev : csvrgTrigger α (csvrgPrevBefore α (i - 1)) (i - 1) = false) :
    csvrgFumPrev α i = csvrgFumPrev α (i - 1) := by
  rw [csvrgFumPrev_of_trigger_false hcur, csvrgFumPrev_of_trigger_false hprev,
    csvrgPrevBefore_eq_prevAfter_sub_one α hi, csvrgPrevAfter_of_trigger_false hprev]

/-- Exhaustive three-case dichotomy for `csvrgFumPrev α i` at any stage `3 ≤ i`:
(1) stage `i` triggers and `csvrgFumPrev α i = i - 1`;
(2) stage `i` does not trigger, stage `i - 1` triggered, and both `csvrgPrevBefore α i` and
`csvrgFumPrev α i` equal `i - 1`; or
(3) neither stage `i` nor stage `i - 1` triggers, and `csvrgFumPrev α i = csvrgFumPrev α (i - 1)`.
-/
theorem csvrgFumPrev_trichotomy (α : ℝ) {i : ℕ} (hi : 3 ≤ i) :
    (csvrgTrigger α (csvrgPrevBefore α i) i = true ∧ csvrgFumPrev α i = i - 1) ∨
      (csvrgTrigger α (csvrgPrevBefore α i) i = false ∧
        csvrgTrigger α (csvrgPrevBefore α (i - 1)) (i - 1) = true ∧
        csvrgPrevBefore α i = i - 1 ∧ csvrgFumPrev α i = i - 1) ∨
      (csvrgTrigger α (csvrgPrevBefore α i) i = false ∧
        csvrgTrigger α (csvrgPrevBefore α (i - 1)) (i - 1) = false ∧
        csvrgPrevBefore α i = csvrgPrevBefore α (i - 1) ∧
        csvrgFumPrev α i = csvrgFumPrev α (i - 1)) := by
  cases hcur : csvrgTrigger α (csvrgPrevBefore α i) i
  · cases hprev : csvrgTrigger α (csvrgPrevBefore α (i - 1)) (i - 1)
    · right
      right
      refine ⟨rfl, rfl, ?_,
        csvrgFumPrev_eq_prev_of_trigger_false_of_prev_trigger_false hi hcur hprev⟩
      rw [csvrgPrevBefore_eq_prevAfter_sub_one α hi, csvrgPrevAfter_of_trigger_false hprev]
    · right
      left
      obtain ⟨hb, hf⟩ := csvrgFumPrev_eq_sub_one_of_trigger_false_of_prev_trigger_true hi hcur hprev
      exact ⟨rfl, rfl, hb, hf⟩
  · left
    exact ⟨rfl, csvrgFumPrev_of_trigger_true hcur⟩

/-! ### Sharp lag bounds at `FUM` (`2 ≤ i`) -/

/-- Sharp stage-lag bound at the inner subroutine for `2 ≤ i`:
`(i : ℝ) - (csvrgFumPrev α i : ℝ) ≤ max (α * (i : ℝ)) 1`. -/
theorem sub_csvrgFumPrev_le_max (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    (i : ℝ) - (csvrgFumPrev α i : ℝ) ≤ max (α * (i : ℝ)) 1 := by
  cases hcur : csvrgTrigger α (csvrgPrevBefore α i) i
  · rw [csvrgFumPrev_of_trigger_false hcur]
    have hlt : (i : ℝ) - (csvrgPrevBefore α i : ℝ) < α * (i : ℝ) :=
      (csvrgTrigger_eq_false_iff α (csvrgPrevBefore α i) i).mp hcur
    exact hlt.le.trans (le_max_left _ _)
  · rw [csvrgFumPrev_of_trigger_true hcur]
    have hi1 : 1 ≤ i := by omega
    rw [Nat.cast_sub hi1, Nat.cast_one]
    linarith [le_max_right (α * (i : ℝ)) 1]

/-- Sharp squared relative-lag bound at the inner subroutine for `2 ≤ i`:
`(((i : ℝ) - (csvrgFumPrev α i : ℝ)) / ((i : ℝ) + (csvrgFumPrev α i : ℝ))) ^ 2` is at most
`max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2)`. -/
theorem csvrgFumPrev_lag_ratio_sq_le_max (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    (((i : ℝ) - (csvrgFumPrev α i : ℝ)) / ((i : ℝ) + (csvrgFumPrev α i : ℝ))) ^ 2 ≤
      max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) := by
  cases hcur : csvrgTrigger α (csvrgPrevBefore α i) i
  · rw [csvrgFumPrev_of_trigger_false hcur]
    set p := csvrgPrevBefore α i
    have hp_bounds := csvrgPrevBefore_bounds α hi
    have hlt : (i : ℝ) - (p : ℝ) < α * (i : ℝ) :=
      (csvrgTrigger_eq_false_iff α p i).mp hcur
    have hp_le : (p : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : p ≤ i)
    have hnum_nonneg : 0 ≤ (i : ℝ) - (p : ℝ) := sub_nonneg.mpr hp_le
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hden_pos : (0 : ℝ) < (i : ℝ) + (p : ℝ) := by linarith
    have hratio_nonneg : 0 ≤ ((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ)) :=
      div_nonneg hnum_nonneg hden_pos.le
    have hratio_le : ((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ)) ≤ α := by
      calc ((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ))
          ≤ ((i : ℝ) - (p : ℝ)) / (i : ℝ) :=
            div_le_div_of_nonneg_left hnum_nonneg hi_pos (by linarith)
        _ ≤ (α * (i : ℝ)) / (i : ℝ) :=
            div_le_div_of_nonneg_right hlt.le hi_pos.le
        _ = α := mul_div_cancel_right₀ α hi_pos.ne'
    have hsq : (((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ))) ^ 2 ≤ α ^ 2 := by
      nlinarith
    exact hsq.trans (le_max_left _ _)
  · rw [csvrgFumPrev_of_trigger_true hcur]
    have hi1 : 1 ≤ i := by omega
    have hval :
        (((i : ℝ) - ((i - 1 : ℕ) : ℝ)) / ((i : ℝ) + ((i - 1 : ℕ) : ℝ))) ^ 2 =
          1 / (2 * (i : ℝ) - 1) ^ 2 := by
      rw [Nat.cast_sub hi1, Nat.cast_one, div_pow]
      congr 1 <;> ring
    rw [hval]
    exact le_max_right _ _

/-- When `2 ≤ i` and `1 ≤ α * (i : ℝ)`, the stage lag at `FUM` satisfies
`(i : ℝ) - (csvrgFumPrev α i : ℝ) ≤ α * (i : ℝ)`. -/
theorem sub_csvrgFumPrev_le_of_one_le_mul {α : ℝ} {i : ℕ} (hi : 2 ≤ i) (hαi : 1 ≤ α * (i : ℝ)) :
    (i : ℝ) - (csvrgFumPrev α i : ℝ) ≤ α * (i : ℝ) :=
  (sub_csvrgFumPrev_le_max α hi).trans (max_le le_rfl hαi)

/-- When `2 ≤ i` and `1 ≤ α * (i : ℝ)`, the squared relative lag at `FUM` is at most `α ^ 2`. -/
theorem csvrgFumPrev_lag_ratio_sq_le_of_one_le_mul {α : ℝ} {i : ℕ} (hi : 2 ≤ i)
    (hαi : 1 ≤ α * (i : ℝ)) :
    (((i : ℝ) - (csvrgFumPrev α i : ℝ)) / ((i : ℝ) + (csvrgFumPrev α i : ℝ))) ^ 2 ≤ α ^ 2 := by
  refine (csvrgFumPrev_lag_ratio_sq_le_max α hi).trans (max_le le_rfl ?_)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h2i_pos : (0 : ℝ) < 2 * (i : ℝ) - 1 := by linarith
  have hinv_le : 1 / (2 * (i : ℝ) - 1) ≤ α := by
    rw [div_le_iff₀ h2i_pos]
    have hα_nonneg : 0 ≤ α := by nlinarith
    nlinarith
  have hinv_nonneg : 0 ≤ 1 / (2 * (i : ℝ) - 1) := by positivity
  calc 1 / (2 * (i : ℝ) - 1) ^ 2
      = (1 / (2 * (i : ℝ) - 1)) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ α ^ 2 := by nlinarith

end CsvrgSchedule

/-! ### Sparse full-gradient update count and first-order oracle complexity -/

section CsvrgComplexity

/-- Set of stages `i ∈ [2, n]` at which `csvrgTrigger` fires under initial value `initPrev`. -/
noncomputable def csvrgUpdateStagesRaw (α : ℝ) (initPrev n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun i ↦ csvrgTrigger α (csvrgPrevBeforeRaw α initPrev i) i = true)

lemma csvrgUpdateStagesRaw_def (α : ℝ) (initPrev n : ℕ) :
    csvrgUpdateStagesRaw α initPrev n =
      (Finset.Icc 2 n).filter
        (fun i ↦ csvrgTrigger α (csvrgPrevBeforeRaw α initPrev i) i = true) := rfl

@[simp, grind =]
lemma mem_csvrgUpdateStagesRaw {α : ℝ} {initPrev n i : ℕ} :
    i ∈ csvrgUpdateStagesRaw α initPrev n ↔
      (2 ≤ i ∧ i ≤ n) ∧ csvrgTrigger α (csvrgPrevBeforeRaw α initPrev i) i = true := by
  rw [csvrgUpdateStagesRaw_def, Finset.mem_filter, Finset.mem_Icc]

/-- Set of stages `i ∈ [2, n]` at which CSVRG (`initPrev = 1`) recomputes full prefix gradients. -/
noncomputable def csvrgUpdateStages (α : ℝ) (n : ℕ) : Finset ℕ :=
  csvrgUpdateStagesRaw α 1 n

lemma csvrgUpdateStages_def (α : ℝ) (n : ℕ) :
    csvrgUpdateStages α n = csvrgUpdateStagesRaw α 1 n := rfl

@[simp, grind =]
lemma mem_csvrgUpdateStages {α : ℝ} {n i : ℕ} :
    i ∈ csvrgUpdateStages α n ↔
      (2 ≤ i ∧ i ≤ n) ∧ csvrgTrigger α (csvrgPrevBefore α i) i = true :=
  mem_csvrgUpdateStagesRaw

private lemma csvrgUpdateStagesRaw_eq_empty_of_lt_two (α : ℝ) (initPrev : ℕ) {n : ℕ} (hn : n < 2) :
    csvrgUpdateStagesRaw α initPrev n = ∅ := by
  rw [csvrgUpdateStagesRaw_def, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  omega

private lemma Icc_add_one_eq_insert {a m : ℕ} (ham : a ≤ m + 1) :
    Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) ∧ m + 1 ∉ Finset.Icc a m := by
  refine ⟨?_, by simp only [Finset.mem_Icc]; omega⟩
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma card_csvrgUpdateStagesRaw_succ (α : ℝ) (initPrev : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (csvrgUpdateStagesRaw α initPrev (m + 1)).card =
      if csvrgTrigger α (csvrgPrevBeforeRaw α initPrev (m + 1)) (m + 1) then
        (csvrgUpdateStagesRaw α initPrev m).card + 1
      else
        (csvrgUpdateStagesRaw α initPrev m).card := by
  obtain ⟨hIcc, hnotmem⟩ := Icc_add_one_eq_insert (by omega : 2 ≤ m + 1)
  rw [csvrgUpdateStagesRaw_def, csvrgUpdateStagesRaw_def, hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    exact fun hmem ↦ hnotmem (Finset.mem_of_mem_filter _ hmem)
  · rfl

private lemma alpha_lt_one_of_mem_csvrgUpdateStages {α : ℝ} {n i : ℕ}
    (hi : i ∈ csvrgUpdateStages α n) : α < 1 := by
  rw [mem_csvrgUpdateStages, csvrgTrigger_eq_true_iff] at hi
  obtain ⟨⟨hi2, _⟩, htrig⟩ := hi
  have hp1 : (1 : ℝ) ≤ (csvrgPrevBefore α i : ℝ) := by
    exact_mod_cast one_le_csvrgPrevBefore α hi2
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hlt : α * (i : ℝ) < 1 * (i : ℝ) := by linarith
  exact lt_of_mul_lt_mul_right hlt hi_pos.le

private lemma one_le_one_sub_pow_mul_prevBefore_succ {α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (1 - α) ^ (csvrgUpdateStages α n).card * (csvrgPrevBefore α (n + 1) : ℝ) := by
  have h1α : 0 ≤ 1 - α := by linarith
  induction n, hn using Nat.le_induction with
  | base =>
    have hempty : csvrgUpdateStages α 1 = ∅ :=
      csvrgUpdateStagesRaw_eq_empty_of_lt_two α 1 (by omega)
    simp [hempty]
  | succ m hm ih =>
    have hm2 : 2 ≤ m + 1 := by omega
    rw [csvrgUpdateStages_def, card_csvrgUpdateStagesRaw_succ α 1 hm, ← csvrgUpdateStages_def,
      csvrgPrevBefore_add_one α hm2, ← csvrgPrevBefore_def]
    split_ifs with htrig
    · rw [csvrgPrevAfter_of_trigger_true htrig, pow_succ, mul_assoc]
      have hle : (csvrgPrevBefore α (m + 1) : ℝ) ≤ (1 - α) * ((m + 1 : ℕ) : ℝ) := by
        have ht := (csvrgTrigger_eq_true_iff α (csvrgPrevBefore α (m + 1)) (m + 1)).mp htrig
        linarith
      exact ih.trans (mul_le_mul_of_nonneg_left hle (pow_nonneg h1α _))
    · have hfalse : csvrgTrigger α (csvrgPrevBefore α (m + 1)) (m + 1) = false :=
        Bool.eq_false_iff.mpr htrig
      rw [csvrgPrevAfter_of_trigger_false hfalse]
      exact ih

private lemma lt_ceil_log_div_of_one_lt_exp_neg_mul {m n : ℕ} {α : ℝ} (hα : 0 < α)
    (h1_lt : (1 : ℝ) < (Real.exp (-α)) ^ m * (n : ℝ)) :
    m < Nat.ceil (Real.log (n : ℝ) / α) := by
  rw [← Real.exp_nat_mul] at h1_lt
  have hexp_lt_n : Real.exp ((m : ℝ) * α) < (n : ℝ) := by
    have hprod : Real.exp ((m : ℝ) * α) * Real.exp ((m : ℝ) * -α) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hexp_pos : 0 < Real.exp ((m : ℝ) * α) := Real.exp_pos _
    calc Real.exp ((m : ℝ) * α)
        = Real.exp ((m : ℝ) * α) * 1 := (mul_one _).symm
      _ < Real.exp ((m : ℝ) * α) * (Real.exp ((m : ℝ) * -α) * (n : ℝ)) :=
          mul_lt_mul_of_pos_left h1_lt hexp_pos
      _ = (Real.exp ((m : ℝ) * α) * Real.exp ((m : ℝ) * -α)) * (n : ℝ) := by ring
      _ = (n : ℝ) := by rw [hprod, one_mul]
  have hlog : (m : ℝ) * α < Real.log (n : ℝ) := by
    have hlt := Real.log_lt_log (Real.exp_pos _) hexp_lt_n
    rwa [Real.log_exp] at hlt
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ hα).mpr hlog)

/-- Strict-slack strengthening of the sparse snapshot count bound: whenever `2 ≤ n`, `0 < α`, and
at least one snapshot update occurs (`1 ≤ (csvrgUpdateStages α n).card`), the strict inequality
`1 - α < Real.exp (-α)` yields `(csvrgUpdateStages α n).card + 1 ≤ ⌈Real.log n / α⌉₊`. -/
theorem card_csvrgUpdateStages_add_one_le {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : 0 < α)
    (hcard : 1 ≤ (csvrgUpdateStages α n).card) :
    (csvrgUpdateStages α n).card + 1 ≤ Nat.ceil (Real.log (n : ℝ) / α) := by
  set k := (csvrgUpdateStages α n).card
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < k)
  have hα1 : α < 1 := alpha_lt_one_of_mem_csvrgUpdateStages hi₀
  have hinv := one_le_one_sub_pow_mul_prevBefore_succ hα1 (by omega : 1 ≤ n)
  have hp_le_n : (csvrgPrevBefore α (n + 1) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast csvrgPrevBefore_le_sub_one α (by omega : 2 ≤ n + 1)
  have h1α_pos : 0 < 1 - α := by linarith
  have h1_le_n : (1 : ℝ) ≤ (1 - α) ^ k * (n : ℝ) :=
    hinv.trans (mul_le_mul_of_nonneg_left hp_le_n (pow_nonneg h1α_pos.le k))
  have hexp_strict : 1 - α < Real.exp (-α) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hα.ne')
    linarith
  have hpow_lt : (1 - α) ^ k < (Real.exp (-α)) ^ k :=
    pow_lt_pow_left₀ hexp_strict h1α_pos.le (by omega : k ≠ 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_lt := lt_ceil_log_div_of_one_lt_exp_neg_mul hα
    (lt_of_le_of_lt h1_le_n (mul_lt_mul_of_pos_right hpow_lt hn_pos))
  omega

/-- Over `n` stages with `0 < α`, CSVRG recomputes full prefix gradients at most
`⌈Real.log n / α⌉₊` times. -/
theorem card_csvrgUpdateStages_le (n : ℕ) {α : ℝ} (hα : 0 < α) :
    (csvrgUpdateStages α n).card ≤ Nat.ceil (Real.log (n : ℝ) / α) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · rw [csvrgUpdateStages_def, csvrgUpdateStagesRaw_eq_empty_of_lt_two α 1 hn2, Finset.card_empty]
    exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos (csvrgUpdateStages α n).card with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · exact Nat.le_of_succ_le (card_csvrgUpdateStages_add_one_le hn2 hα hpos)

private lemma two_le_one_sub_pow_mul_prevBeforeRaw_zero_succ {α : ℝ} (hα : α ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) :
    1 ≤ (csvrgUpdateStagesRaw α 0 n).card ∧
      (2 : ℝ) ≤
        (1 - α) ^ ((csvrgUpdateStagesRaw α 0 n).card - 1) *
          (csvrgPrevBeforeRaw α 0 (n + 1) : ℝ) := by
  have h1α : 0 ≤ 1 - α := by linarith
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : csvrgUpdateStagesRaw α 0 2 = {2} := by
      ext x
      simp only [mem_csvrgUpdateStagesRaw, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, _⟩
        omega
      · rintro rfl
        exact ⟨⟨le_rfl, le_rfl⟩, csvrgTrigger_zero_two_of_le_one hα⟩
    have hp3 : csvrgPrevBeforeRaw α 0 3 = 2 := by
      change csvrgPrevBeforeRaw α 0 (0 + 3) = 2
      rw [csvrgPrevBeforeRaw_add_three, csvrgPrevBeforeRaw_two,
        csvrgPrevAfter_of_trigger_true (csvrgTrigger_zero_two_of_le_one hα)]
    rw [h2, hp3, Finset.card_singleton]
    norm_num
  | succ m hm ih =>
    obtain ⟨hcard_ge, hinv⟩ := ih
    have hm1 : 1 ≤ m := by omega
    have hm2 : 2 ≤ m + 1 := by omega
    rw [card_csvrgUpdateStagesRaw_succ α 0 hm1, csvrgPrevBeforeRaw_add_one α 0 hm2]
    split_ifs with htrig
    · refine ⟨by omega, ?_⟩
      have hsub : (csvrgUpdateStagesRaw α 0 m).card + 1 - 1 =
          (csvrgUpdateStagesRaw α 0 m).card - 1 + 1 := by omega
      rw [hsub, csvrgPrevAfter_of_trigger_true htrig, pow_succ, mul_assoc]
      have hle : (csvrgPrevBeforeRaw α 0 (m + 1) : ℝ) ≤ (1 - α) * ((m + 1 : ℕ) : ℝ) := by
        have ht := (csvrgTrigger_eq_true_iff α (csvrgPrevBeforeRaw α 0 (m + 1)) (m + 1)).mp htrig
        linarith
      exact hinv.trans (mul_le_mul_of_nonneg_left hle (pow_nonneg h1α _))
    · have hfalse : csvrgTrigger α (csvrgPrevBeforeRaw α 0 (m + 1)) (m + 1) = false :=
        Bool.eq_false_iff.mpr htrig
      rw [csvrgPrevAfter_of_trigger_false hfalse]
      exact ⟨hcard_ge, hinv⟩

/-- Over `n` stages with `0 < α`, the raw `initPrev = 0` trigger schedule also fires at most
`⌈Real.log n / α⌉₊` times. -/
theorem card_csvrgUpdateStagesRaw_zero_le (n : ℕ) {α : ℝ} (hα : 0 < α) :
    (csvrgUpdateStagesRaw α 0 n).card ≤ Nat.ceil (Real.log (n : ℝ) / α) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · rw [csvrgUpdateStagesRaw_eq_empty_of_lt_two α 0 hn2, Finset.card_empty]
    exact Nat.zero_le _
  · rcases lt_or_ge 1 α with hα1 | hα1
    · have hempty : csvrgUpdateStagesRaw α 0 n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [mem_csvrgUpdateStagesRaw] at hi
        have hprev0 : csvrgPrevBeforeRaw α 0 i = 0 := by
          have hf := csvrgFumPrevRaw_zero_eq_zero_of_one_lt hα1 (by omega : 1 ≤ i)
          rw [csvrgFumPrevRaw_def, csvrgPrevAtFum_def] at hf
          split_ifs at hf with ht
          · omega
          · exact hf
        rw [hprev0, csvrgTrigger_eq_true_iff] at hi
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        nlinarith [hi.2]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨hcard_ge, hinv⟩ := two_le_one_sub_pow_mul_prevBeforeRaw_zero_succ hα1 hn2
      set m := (csvrgUpdateStagesRaw α 0 n).card - 1
      have h1α : 0 ≤ 1 - α := by linarith
      have hp_le_n : (csvrgPrevBeforeRaw α 0 (n + 1) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast csvrgPrevBeforeRaw_le_sub_one α (Nat.zero_le 1) (by omega : 2 ≤ n + 1)
      have h2_le : (2 : ℝ) ≤ (1 - α) ^ m * (n : ℝ) :=
        hinv.trans (mul_le_mul_of_nonneg_left hp_le_n (pow_nonneg h1α m))
      have hexp_le : 1 - α ≤ Real.exp (-α) := by
        have h := Real.add_one_le_exp (-α)
        linarith
      have hpow_le : (1 - α) ^ m ≤ (Real.exp (-α)) ^ m :=
        pow_le_pow_left₀ h1α hexp_le m
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2_le_exp : (2 : ℝ) ≤ (Real.exp (-α)) ^ m * (n : ℝ) :=
        h2_le.trans (mul_le_mul_of_nonneg_right hpow_le hn_nonneg)
      have hm_lt := lt_ceil_log_div_of_one_lt_exp_neg_mul hα (lt_of_lt_of_le one_lt_two h2_le_exp)
      omega

/-- Exact number of snapshot-maintenance first-order oracle evaluations at stage `i`: `(i - 1) + i`
when `csvrgTrigger α (csvrgPrevBefore α i) i` fires, and `1` otherwise. -/
noncomputable def csvrgSnapshotFOs (α : ℝ) (i : ℕ) : ℕ :=
  if csvrgTrigger α (csvrgPrevBefore α i) i then (i - 1) + i else 1

lemma csvrgSnapshotFOs_def (α : ℝ) (i : ℕ) :
    csvrgSnapshotFOs α i =
      if csvrgTrigger α (csvrgPrevBefore α i) i then (i - 1) + i else 1 := rfl

@[simp, grind =]
lemma csvrgSnapshotFOs_of_trigger_true {α : ℝ} {i : ℕ}
    (h : csvrgTrigger α (csvrgPrevBefore α i) i = true) :
    csvrgSnapshotFOs α i = (i - 1) + i := by
  rw [csvrgSnapshotFOs_def, h]
  rfl

@[simp, grind =]
lemma csvrgSnapshotFOs_of_trigger_false {α : ℝ} {i : ℕ}
    (h : csvrgTrigger α (csvrgPrevBefore α i) i = false) :
    csvrgSnapshotFOs α i = 1 := by
  rw [csvrgSnapshotFOs_def, h]
  rfl

/-- Total snapshot-maintenance first-order oracle evaluations across stages `2, ..., n`, plus the
single initial gradient evaluation after stage `1`, is bounded by
`2 * n * ⌈Real.log n / α⌉₊` for `2 ≤ n` and `0 < α`. -/
theorem sum_csvrgSnapshotFOs_add_one_le {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : 0 < α) :
    (∑ i ∈ Finset.Icc 2 n, csvrgSnapshotFOs α i) + 1 ≤
      2 * n * Nat.ceil (Real.log (n : ℝ) / α) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 n)
    (fun i ↦ csvrgTrigger α (csvrgPrevBefore α i) i = true) (csvrgSnapshotFOs α)
  rw [← hsplit]
  set S := csvrgUpdateStages α n
  set Sc := (Finset.Icc 2 n).filter (fun i ↦ ¬ csvrgTrigger α (csvrgPrevBefore α i) i = true)
  have hS_sum : ∑ i ∈ S, csvrgSnapshotFOs α i ≤ S.card * (2 * n) := by
    refine Finset.sum_le_card_nsmul S (csvrgSnapshotFOs α) (2 * n) fun i hi ↦ ?_
    rw [mem_csvrgUpdateStages] at hi
    rw [csvrgSnapshotFOs_of_trigger_true hi.2]
    omega
  have hSc_sum : ∑ i ∈ Sc, csvrgSnapshotFOs α i = Sc.card := by
    calc ∑ i ∈ Sc, csvrgSnapshotFOs α i
        = ∑ i ∈ Sc, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          exact csvrgSnapshotFOs_of_trigger_false (Bool.eq_false_iff.mpr hi.2)
      _ = Sc.card := by simp
  have hSc_le : Sc.card + 1 ≤ n := by
    have hcard_le : Sc.card ≤ (Finset.Icc 2 n).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hcard_le
    omega
  change (∑ i ∈ S, csvrgSnapshotFOs α i + ∑ i ∈ Sc, csvrgSnapshotFOs α i) + 1 ≤
    2 * n * Nat.ceil (Real.log (n : ℝ) / α)
  rw [hSc_sum]
  rcases Nat.eq_zero_or_pos S.card with hcard0 | hcard_pos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hS0, Finset.sum_empty, zero_add]
    have hlog_pos : 0 < Real.log (n : ℝ) / α := by
      refine div_pos (Real.log_pos ?_) hα
      exact_mod_cast hn
    have hceil_ge_one : 1 ≤ Nat.ceil (Real.log (n : ℝ) / α) :=
      Nat.lt_ceil.mpr (by simpa using hlog_pos)
    calc Sc.card + 1
        ≤ n := hSc_le
      _ ≤ 2 * n * 1 := by omega
      _ ≤ 2 * n * Nat.ceil (Real.log (n : ℝ) / α) := Nat.mul_le_mul_left (2 * n) hceil_ge_one
  · have hk_ceil : S.card + 1 ≤ Nat.ceil (Real.log (n : ℝ) / α) :=
      card_csvrgUpdateStages_add_one_le hn hα hcard_pos
    calc (∑ i ∈ S, csvrgSnapshotFOs α i + Sc.card) + 1
        ≤ S.card * (2 * n) + 2 * n := by omega
      _ = 2 * n * (S.card + 1) := by ring
      _ ≤ 2 * n * Nat.ceil (Real.log (n : ℝ) / α) := Nat.mul_le_mul_left (2 * n) hk_ceil

/-- Total first-order oracle complexity bound for CSVRG across stages `1, ..., n`: if stage `1`
uses `T₁_gd + 1 ≤ 3 * T 1` oracle calls and each stage `i ∈ [2, n]` uses
`3 * T i + csvrgSnapshotFOs α i` oracle calls, then the total FO count is at most
`3 * (∑ i ∈ Finset.Icc 1 n, T i) + 2 * n * ⌈Real.log n / α⌉₊`. -/
theorem csvrg_total_fos_le {T₁_gd : ℕ} (T : ℕ → ℕ) {n : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hT₁ : T₁_gd + 1 ≤ 3 * T 1) :
    (T₁_gd + 1) + ∑ i ∈ Finset.Icc 2 n, (3 * T i + csvrgSnapshotFOs α i) ≤
      3 * (∑ i ∈ Finset.Icc 1 n, T i) + 2 * n * Nat.ceil (Real.log (n : ℝ) / α) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [hT₁]
  · have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hIcc_split, Finset.sum_insert hnotmem]
    have hsnap : ∑ i ∈ Finset.Icc 2 n, csvrgSnapshotFOs α i ≤
        2 * n * Nat.ceil (Real.log (n : ℝ) / α) :=
      Nat.le_of_succ_le (sum_csvrgSnapshotFOs_add_one_le hn2 hα)
    omega

end CsvrgComplexity

/-! ### Harmonic and quadratic-reciprocal series bounds -/

section SeriesBounds

/-- Elementary harmonic series upper bound: for `1 ≤ n`,
`∑ i ∈ Finset.Icc 1 n, (1 / (i : ℝ)) ≤ 1 + Real.log (n : ℝ)`. -/
theorem sum_inv_Icc_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (1 / (i : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨hIcc, hnotmem⟩ := Icc_add_one_eq_insert (by omega : 1 ≤ k + 1)
    rw [hIcc, Finset.sum_insert hnotmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog_le
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = - (1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

private lemma sum_inv_two_mul_sub_one_sq_le_telescoping {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 2 n, (1 / (2 * (i : ℝ) - 1) ^ 2) ≤
      (1 / 2 : ℝ) * (1 - 1 / (2 * (n : ℝ) - 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 2 1 = ∅ := by simp
    rw [hIcc]
    norm_num
  | succ k hk ih =>
    obtain ⟨hIcc, hnotmem⟩ := Icc_add_one_eq_insert (by omega : 2 ≤ k + 1)
    rw [hIcc, Finset.sum_insert hnotmem]
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hprev_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hcur_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    have hterm :
        1 / (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 ≤
          (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) - 1)) := by
      have hident :
          (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) - 1)) =
            1 / ((2 * (k : ℝ) - 1) * (2 * ((k + 1 : ℕ) : ℝ) - 1)) := by
        have hcur_ne : 2 * ((k : ℝ) + 1) - 1 ≠ 0 := by linarith
        push_cast
        field_simp [hprev_pos.ne', hcur_ne]
        ring
      rw [hident]
      refine one_div_le_one_div_of_le (mul_pos hprev_pos hcur_pos) ?_
      have hle : 2 * (k : ℝ) - 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
        push_cast
        linarith
      calc (2 * (k : ℝ) - 1) * (2 * ((k + 1 : ℕ) : ℝ) - 1)
          ≤ (2 * ((k + 1 : ℕ) : ℝ) - 1) * (2 * ((k + 1 : ℕ) : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hle hcur_pos.le
        _ = (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 := (sq _).symm
    linarith

/-- Telescoping upper bound on the early-stage odd-reciprocal-square sum: for all `n : ℕ`,
`∑ i ∈ Finset.Icc 2 n, (1 / (2 * (i : ℝ) - 1) ^ 2) ≤ 1 / 2`. -/
theorem sum_inv_two_mul_sub_one_sq_le_half (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 n, (1 / (2 * (i : ℝ) - 1) ^ 2) ≤ 1 / 2 := by
  rcases eq_zero_or_pos n with rfl | hn_pos
  · have hIcc : Finset.Icc 2 0 = ∅ := by simp
    rw [hIcc]
    norm_num
  · refine (sum_inv_two_mul_sub_one_sq_le_telescoping hn_pos).trans ?_
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hpos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have hinv_nonneg : 0 ≤ 1 / (2 * (n : ℝ) - 1) := by positivity
    linarith

end SeriesBounds

/-! ### `SGD-sparse` stage-trigger schedule and geometric update count -/

section SparseSgdSchedule

/-- Boolean stage-trigger condition for sparse SGD testing whether `(prev : ℝ) * (1 + α) < i`. -/
noncomputable def sparseSgdTrigger (α : ℝ) (prev i : ℕ) : Bool :=
  decide ((prev : ℝ) * (1 + α) < (i : ℝ))

lemma sparseSgdTrigger_def (α : ℝ) (prev i : ℕ) :
    sparseSgdTrigger α prev i = decide ((prev : ℝ) * (1 + α) < (i : ℝ)) := rfl

@[simp, grind =]
lemma sparseSgdTrigger_eq_true_iff (α : ℝ) (prev i : ℕ) :
    sparseSgdTrigger α prev i = true ↔ (prev : ℝ) * (1 + α) < (i : ℝ) :=
  decide_eq_true_iff

@[simp, grind =]
lemma sparseSgdTrigger_eq_false_iff (α : ℝ) (prev i : ℕ) :
    sparseSgdTrigger α prev i = false ↔ (i : ℝ) ≤ (prev : ℝ) * (1 + α) := by
  rw [sparseSgdTrigger_def, decide_eq_false_iff_not, not_lt]

/-- Pre-stage reference index `prev` entering stage `i` in sparse SGD: initialized to `0` for
`i ≤ 1`, and updated to `i` after stage `i ≥ 1` whenever `sparseSgdTrigger` fires. -/
noncomputable def sparseSgdPrevBefore (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
      if sparseSgdTrigger α (sparseSgdPrevBefore α (m + 1)) (m + 1) then
        m + 1
      else
        sparseSgdPrevBefore α (m + 1)

@[simp, grind =]
lemma sparseSgdPrevBefore_zero (α : ℝ) : sparseSgdPrevBefore α 0 = 0 := rfl

@[simp, grind =]
lemma sparseSgdPrevBefore_one (α : ℝ) : sparseSgdPrevBefore α 1 = 0 := rfl

@[simp, grind =]
lemma sparseSgdPrevBefore_add_two (α : ℝ) (m : ℕ) :
    sparseSgdPrevBefore α (m + 2) =
      if sparseSgdTrigger α (sparseSgdPrevBefore α (m + 1)) (m + 1) then
        m + 1
      else
        sparseSgdPrevBefore α (m + 1) := rfl

/-- For `i ≤ 1`, `sparseSgdPrevBefore α i = 0`. -/
lemma sparseSgdPrevBefore_of_le_one (α : ℝ) {i : ℕ} (hi : i ≤ 1) :
    sparseSgdPrevBefore α i = 0 := by
  rcases i with _ | _ | m
  · rfl
  · rfl
  · omega

/-- Active stage index whose iterate is output at stage `i` in sparse SGD: equal to `i` when
`sparseSgdTrigger α (sparseSgdPrevBefore α i) i` fires, and `sparseSgdPrevBefore α i` otherwise. -/
noncomputable def sparseSgdActivePrev (α : ℝ) (i : ℕ) : ℕ :=
  if sparseSgdTrigger α (sparseSgdPrevBefore α i) i then i else sparseSgdPrevBefore α i

lemma sparseSgdActivePrev_def (α : ℝ) (i : ℕ) :
    sparseSgdActivePrev α i =
      if sparseSgdTrigger α (sparseSgdPrevBefore α i) i then i else sparseSgdPrevBefore α i := rfl

@[simp, grind =]
lemma sparseSgdActivePrev_of_trigger_true {α : ℝ} {i : ℕ}
    (h : sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true) :
    sparseSgdActivePrev α i = i := by
  rw [sparseSgdActivePrev_def, h]
  rfl

@[simp, grind =]
lemma sparseSgdActivePrev_of_trigger_false {α : ℝ} {i : ℕ}
    (h : sparseSgdTrigger α (sparseSgdPrevBefore α i) i = false) :
    sparseSgdActivePrev α i = sparseSgdPrevBefore α i := by
  rw [sparseSgdActivePrev_def, h]
  rfl

/-- Step recursion for `sparseSgdPrevBefore` from stage `1 ≤ i` to `i + 1`. -/
lemma sparseSgdPrevBefore_add_one (α : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    sparseSgdPrevBefore α (i + 1) = sparseSgdActivePrev α i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 1 m]
  rfl

@[simp, grind =]
lemma sparseSgdTrigger_zero_one (α : ℝ) : sparseSgdTrigger α 0 1 = true := by
  rw [sparseSgdTrigger_eq_true_iff]
  norm_num

/-- Stage `1` always triggers an active update in `SGD-sparse`, setting `prev = 1`. -/
@[grind =]
lemma sparseSgdActivePrev_one (α : ℝ) : sparseSgdActivePrev α 1 = 1 := by
  rw [sparseSgdActivePrev_def, sparseSgdPrevBefore_one, sparseSgdTrigger_zero_one]
  rfl

private lemma sparseSgdPrevBefore_bounds (α : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    1 ≤ sparseSgdPrevBefore α i ∧ sparseSgdPrevBefore α i ≤ i - 1 := by
  induction i, hi using Nat.le_induction with
  | base =>
    change 1 ≤ sparseSgdPrevBefore α (0 + 2) ∧ sparseSgdPrevBefore α (0 + 2) ≤ 2 - 1
    simp
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    rw [sparseSgdPrevBefore_add_one α hk1, sparseSgdActivePrev_def]
    split_ifs <;> omega

/-- For every `α : ℝ` and stage `1 ≤ i`, the active reference stage `sparseSgdActivePrev α i` lies
in `[1, i]`. -/
theorem sparseSgdActivePrev_bounds (α : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ sparseSgdActivePrev α i ∧ sparseSgdActivePrev α i ≤ i := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp
  · obtain ⟨h1, h2⟩ := sparseSgdPrevBefore_bounds α hi2
    rw [sparseSgdActivePrev_def]
    split_ifs <;> omega

/-- For `1 ≤ i`, `1 ≤ sparseSgdActivePrev α i`. -/
lemma one_le_sparseSgdActivePrev (α : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ sparseSgdActivePrev α i :=
  (sparseSgdActivePrev_bounds α hi).1

/-- For `1 ≤ i`, `sparseSgdActivePrev α i ≤ i`. -/
lemma sparseSgdActivePrev_le (α : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    sparseSgdActivePrev α i ≤ i :=
  (sparseSgdActivePrev_bounds α hi).2

/-- Multiplicative lag bound for sparse SGD: for every stage `i : ℕ` and `0 ≤ α`,
`(i : ℝ) ≤ (1 + α) * (sparseSgdActivePrev α i : ℝ)`. -/
theorem le_one_add_mul_sparseSgdActivePrev (i : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (i : ℝ) ≤ (1 + α) * (sparseSgdActivePrev α i : ℝ) := by
  cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i
  · rw [sparseSgdActivePrev_of_trigger_false htrig]
    have hle := (sparseSgdTrigger_eq_false_iff α (sparseSgdPrevBefore α i) i).mp htrig
    linarith
  · rw [sparseSgdActivePrev_of_trigger_true htrig]
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith

/-- Relative stage-lag bound for sparse SGD: for `0 ≤ α` and `1 ≤ i`,
`((i : ℝ) - (sparseSgdActivePrev α i : ℝ)) / (sparseSgdActivePrev α i : ℝ) ≤ α`. -/
theorem sub_sparseSgdActivePrev_div_le {α : ℝ} {i : ℕ} (hα : 0 ≤ α) (hi : 1 ≤ i) :
    ((i : ℝ) - (sparseSgdActivePrev α i : ℝ)) / (sparseSgdActivePrev α i : ℝ) ≤ α := by
  have hp1 : 1 ≤ sparseSgdActivePrev α i := one_le_sparseSgdActivePrev α hi
  have hp_pos : (0 : ℝ) < (sparseSgdActivePrev α i : ℝ) := by
    exact_mod_cast (by omega : 0 < sparseSgdActivePrev α i)
  rw [div_le_iff₀ hp_pos]
  have hmul := le_one_add_mul_sparseSgdActivePrev i hα
  linarith

/-- Set of stages `i ∈ [1, n]` at which sparse SGD invokes the inner SGD subroutine. -/
noncomputable def sparseSgdUpdateStages (α : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun i ↦ sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true)

lemma sparseSgdUpdateStages_def (α : ℝ) (n : ℕ) :
    sparseSgdUpdateStages α n =
      (Finset.Icc 1 n).filter
        (fun i ↦ sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true) := rfl

@[simp, grind =]
lemma mem_sparseSgdUpdateStages {α : ℝ} {n i : ℕ} :
    i ∈ sparseSgdUpdateStages α n ↔
      (1 ≤ i ∧ i ≤ n) ∧ sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true := by
  rw [sparseSgdUpdateStages_def, Finset.mem_filter, Finset.mem_Icc]

private lemma sparseSgd_geometric_invariant {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (sparseSgdUpdateStages α n).card ∧
      (1 + α) ^ ((sparseSgdUpdateStages α n).card - 1) ≤ (sparseSgdActivePrev α n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : sparseSgdUpdateStages α 1 = {1} := by
      ext x
      simp only [mem_sparseSgdUpdateStages, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, _⟩
        omega
      · rintro rfl
        simp
    rw [h1, Finset.card_singleton, sparseSgdActivePrev_one]
    norm_num
  | succ k hk ih =>
    obtain ⟨hcard_ge, hinv⟩ := ih
    obtain ⟨hIcc, hnotmem⟩ := Icc_add_one_eq_insert (by omega : 1 ≤ k + 1)
    have hcard_succ :
        (sparseSgdUpdateStages α (k + 1)).card =
          if sparseSgdTrigger α (sparseSgdPrevBefore α (k + 1)) (k + 1) then
            (sparseSgdUpdateStages α k).card + 1
          else
            (sparseSgdUpdateStages α k).card := by
      rw [sparseSgdUpdateStages_def, sparseSgdUpdateStages_def, hIcc, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem]
        exact fun hmem ↦ hnotmem (Finset.mem_of_mem_filter _ hmem)
      · rfl
    rw [hcard_succ]
    split_ifs with htrig
    · refine ⟨by omega, ?_⟩
      have hsub : (sparseSgdUpdateStages α k).card + 1 - 1 =
          (sparseSgdUpdateStages α k).card - 1 + 1 := by omega
      rw [hsub, sparseSgdActivePrev_of_trigger_true htrig, pow_succ]
      have ht : (sparseSgdActivePrev α k : ℝ) * (1 + α) < ((k + 1 : ℕ) : ℝ) := by
        have ht' := (sparseSgdTrigger_eq_true_iff α (sparseSgdPrevBefore α (k + 1)) (k + 1)).mp
          htrig
        rwa [sparseSgdPrevBefore_add_one α hk] at ht'
      have h1α_nonneg : 0 ≤ 1 + α := by linarith
      exact (mul_le_mul_of_nonneg_right hinv h1α_nonneg).trans ht.le
    · have hfalse : sparseSgdTrigger α (sparseSgdPrevBefore α (k + 1)) (k + 1) = false :=
        Bool.eq_false_iff.mpr htrig
      rw [sparseSgdActivePrev_of_trigger_false hfalse, sparseSgdPrevBefore_add_one α hk]
      exact ⟨hcard_ge, hinv⟩

/-- Geometric upper bound on the number of SGD invocations in sparse SGD over `1 ≤ n` stages with
`0 < α`: `((sparseSgdUpdateStages α n).card : ℝ) ≤ 1 + Real.log (n : ℝ) / Real.log (1 + α)`. -/
theorem card_sparseSgdUpdateStages_le {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα : 0 < α) :
    ((sparseSgdUpdateStages α n).card : ℝ) ≤ 1 + Real.log (n : ℝ) / Real.log (1 + α) := by
  obtain ⟨hcard_ge, hinv⟩ := sparseSgd_geometric_invariant hα hn
  set m := (sparseSgdUpdateStages α n).card - 1
  have hp_le_n : (sparseSgdActivePrev α n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast sparseSgdActivePrev_le α hn
  have hpow_le_n : (1 + α) ^ m ≤ (n : ℝ) := hinv.trans hp_le_n
  have h1α_gt_one : 1 < 1 + α := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have hlog_pos : 0 < Real.log (1 + α) := Real.log_pos h1α_gt_one
  have hlog_le : (m : ℝ) * Real.log (1 + α) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (pow_pos h1α_pos m) hpow_le_n
    rwa [Real.log_pow] at h
  have hm_le : (m : ℝ) ≤ Real.log (n : ℝ) / Real.log (1 + α) :=
    (le_div_iff₀ hlog_pos).mpr hlog_le
  have hcast : ((sparseSgdUpdateStages α n).card : ℝ) = (m : ℝ) + 1 := by
    have heq : (sparseSgdUpdateStages α n).card = m + 1 := by omega
    rw [heq]
    push_cast
    rfl
  linarith

/-- Linear-in-`1 / α` upper bound on the number of SGD invocations in sparse SGD for `1 ≤ n` and
`0 < α ≤ 1`: `((sparseSgdUpdateStages α n).card : ℝ) ≤ 1 + 2 * Real.log (n : ℝ) / α`. -/
theorem card_sparseSgdUpdateStages_le_of_le_one {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) :
    ((sparseSgdUpdateStages α n).card : ℝ) ≤ 1 + 2 * Real.log (n : ℝ) / α := by
  refine (card_sparseSgdUpdateStages_le hn hα₀).trans ?_
  have h1α_pos : 0 < 1 + α := by linarith
  have hlog_lower : α / 2 ≤ Real.log (1 + α) := by
    have hinv_log := Real.log_le_sub_one_of_pos (inv_pos.mpr h1α_pos)
    rw [Real.log_inv] at hinv_log
    have hfrac : α / 2 ≤ 1 - (1 + α)⁻¹ := by
      have h1 : 1 - (1 + α)⁻¹ = α / (1 + α) := by
        field_simp [h1α_pos.ne']
        ring
      rw [h1]
      exact div_le_div_of_nonneg_left hα₀.le h1α_pos (by linarith)
    linarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hhalf_pos : 0 < α / 2 := by positivity
  have hdiv_le : Real.log (n : ℝ) / Real.log (1 + α) ≤ 2 * Real.log (n : ℝ) / α := by
    calc Real.log (n : ℝ) / Real.log (1 + α)
        ≤ Real.log (n : ℝ) / (α / 2) :=
          div_le_div_of_nonneg_left hlogn_nonneg hhalf_pos hlog_lower
      _ = 2 * Real.log (n : ℝ) / α := by ring
  linarith

end SparseSgdSchedule

end Papers.arxiv_2406_04731
