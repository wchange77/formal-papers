module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin R. Ellis-Mohr, Max Hartman, Lav R.
   Varshney, "Energy-Aware Routing to Large Reasoning Models", arXiv:2601.00823 (v2),
   https://arxiv.org/abs/2601.00823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Battery Dynamics and Greedy Auxiliary Energy Optimality

Formalization of Sections 2.4–2.5 and Appendix A (`thm:objective`) of Austin R. Ellis-Mohr,
Max Hartman, and Lav R. Varshney, *Energy-Aware Routing to Large Reasoning Models*
(`arXiv:2601.00823v2`).

Given initial energy `B₀ : ℝ`, per-slot harvested baseline energy `R : ℕ → ℝ`, and aggregate
consumption `C : ℕ → ℝ`, we study:

- **Uncontrolled and controlled battery trajectories**: `uncontrolledBattery` ($B_t$) and
  `controlledBattery` ($\widetilde{B}_t$ under auxiliary energy injections $G_t$), together with
  closed-form partial-sum expansions (`uncontrolledBattery_eq_add_sum`,
  `controlledBattery_eq_uncontrolled_add_sum`) and monotonicity in initial level, harvest,
  consumption (`uncontrolledBattery_antitone_consumption`), and injections.
- **Greedy auxiliary energy policy**: `greedyControlledBattery` and `greedyInjection`, satisfying
  nonnegativity (`greedyInjection_nonneg`, `greedyControlledBattery_nonneg`), consistency with
  `controlledBattery` (`greedyControlledBattery_succ_eq_add`, `greedyControlledBattery_eq`), and
  one-step minimality (`greedyInjection_le_of_nonneg`).
- **Running minimum and cumulative deficit**: `runningMinBattery`
  ($\mu_t = \min_{0 \le u \le t} B_u$) and `cumulativeDeficit` ($D_T = (-\mu_T)^+$), with
  recursive characterizations (`runningMinBattery_succ`, `cumulativeDeficit_succ`), attainment, and
  monotonicity.
- **Cumulative-injection identity and pathwise optimality**:
  `sum_greedyInjection_eq_cumulativeDeficit` ($\sum_{t=0}^{T-1} G_t = D_T$ for $B_0 \ge 0$),
  `sum_greedyInjection_le_of_feasible` (optimality of the greedy policy among all nonnegative
  feasible injection schedules), `cumulativeDeficit_mono_consumption`, and the concrete witness
  `exists_battery_deficit_witness`.

## Main declarations

- `uncontrolledBattery`, `uncontrolledBattery_eq_add_sum`,
  `uncontrolledBattery_antitone_consumption`, `controlledBattery`,
  `controlledBattery_eq_uncontrolled_add_sum`
- `greedyControlledBattery`, `greedyInjection`, `greedyControlledBattery_succ_eq_add`,
  `greedyControlledBattery_eq`, `greedyInjection_nonneg`, `greedyControlledBattery_nonneg`,
  `greedyInjection_le_of_nonneg`
- `runningMinBattery`, `runningMinBattery_zero`, `runningMinBattery_succ`, `runningMinBattery_le`,
  `cumulativeDeficit`, `cumulativeDeficit_nonneg`, `cumulativeDeficit_zero`,
  `cumulativeDeficit_succ`
- `sum_greedyInjection_eq_cumulativeDeficit`, `sum_greedyInjection_le_of_feasible`,
  `cumulativeDeficit_mono_consumption`, `exists_battery_deficit_witness`
  (all inside `Papers.arxiv_2601_00823`)

## Source correspondence

- `problem_setup.tex` (Sections 2.4–2.5):
  `\label{eq:Bnonnegdynamics}`, `\label{thm:objective}`, `\label{eq:objective}`.
- `appendix.tex` (Appendix A):
  `\label{eq:tildeB_equals_B_plus_S}`, `\label{eq:claim_S_equals_D}`,
  `\label{eq:G_t_in_terms_of_B_and_S}`, `\label{eq:S_update}`.
-/

@[expose] public section

namespace Papers.arxiv_2601_00823

/-! ### Uncontrolled and controlled battery dynamics -/

section BatteryTrajectories

/-- Uncontrolled (possibly negative) battery trajectory starting from `B₀` with per-step harvest
`R` and consumption `C`, satisfying `B (t + 1) = B t + R t - C t`. -/
def uncontrolledBattery (B₀ : ℝ) (R C : ℕ → ℝ) : ℕ → ℝ
  | 0 => B₀
  | t + 1 => uncontrolledBattery B₀ R C t + R t - C t

lemma uncontrolledBattery_def (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    uncontrolledBattery B₀ R C t =
      match t with
      | 0 => B₀
      | k + 1 => uncontrolledBattery B₀ R C k + R k - C k := by
  cases t <;> rfl

@[simp, grind =]
lemma uncontrolledBattery_zero (B₀ : ℝ) (R C : ℕ → ℝ) :
    uncontrolledBattery B₀ R C 0 = B₀ := rfl

@[simp, grind =]
lemma uncontrolledBattery_succ (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    uncontrolledBattery B₀ R C (t + 1) = uncontrolledBattery B₀ R C t + R t - C t := rfl

/-- Closed-form sum expansion of the uncontrolled battery trajectory:
`uncontrolledBattery B₀ R C t = B₀ + ∑ s ∈ Finset.range t, (R s - C s)`. -/
theorem uncontrolledBattery_eq_add_sum (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    uncontrolledBattery B₀ R C t = B₀ + ∑ s ∈ Finset.range t, (R s - C s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [uncontrolledBattery_succ, ih, Finset.sum_range_succ]
    ring

/-- Split-sum expansion of the uncontrolled battery trajectory into harvested and consumed sums. -/
theorem uncontrolledBattery_eq_add_sub_sum (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    uncontrolledBattery B₀ R C t =
      B₀ + ∑ s ∈ Finset.range t, R s - ∑ s ∈ Finset.range t, C s := by
  rw [uncontrolledBattery_eq_add_sum, Finset.sum_sub_distrib]
  ring

/-- The uncontrolled battery trajectory is monotone in its initial energy level `B₀`. -/
theorem uncontrolledBattery_mono_init {B₀ B₁ : ℝ} (R C : ℕ → ℝ) (hB : B₀ ≤ B₁) (t : ℕ) :
    uncontrolledBattery B₀ R C t ≤ uncontrolledBattery B₁ R C t := by
  rw [uncontrolledBattery_eq_add_sum, uncontrolledBattery_eq_add_sum]
  exact add_le_add_left hB _

/-- The uncontrolled battery trajectory is monotone in the harvest sequence `R` on `[0, t)`. -/
theorem uncontrolledBattery_mono_harvest (B₀ : ℝ) {R₁ R₂ : ℕ → ℝ} (C : ℕ → ℝ) {t : ℕ}
    (hR : ∀ s < t, R₁ s ≤ R₂ s) :
    uncontrolledBattery B₀ R₁ C t ≤ uncontrolledBattery B₀ R₂ C t := by
  rw [uncontrolledBattery_eq_add_sum, uncontrolledBattery_eq_add_sum]
  refine add_le_add_right (Finset.sum_le_sum fun s hs ↦ ?_) B₀
  exact sub_le_sub_right (hR s (Finset.mem_range.mp hs)) (C s)

/-- Increasing consumption on `[0, t)` lowers the uncontrolled battery level at time `t`. -/
theorem uncontrolledBattery_antitone_consumption (B₀ : ℝ) (R : ℕ → ℝ) {C₁ C₂ : ℕ → ℝ} {t : ℕ}
    (hC : ∀ s < t, C₁ s ≤ C₂ s) :
    uncontrolledBattery B₀ R C₂ t ≤ uncontrolledBattery B₀ R C₁ t := by
  rw [uncontrolledBattery_eq_add_sum, uncontrolledBattery_eq_add_sum]
  refine add_le_add_right (Finset.sum_le_sum fun s hs ↦ ?_) B₀
  exact sub_le_sub_left (hC s (Finset.mem_range.mp hs)) (R s)

/-- Controlled battery trajectory starting from `B₀` with baseline harvest `R`, consumption `C`,
and auxiliary energy injections `G`, satisfying `B̃ (t + 1) = B̃ t + R t - C t + G t`. -/
def controlledBattery (B₀ : ℝ) (R C G : ℕ → ℝ) : ℕ → ℝ
  | 0 => B₀
  | t + 1 => controlledBattery B₀ R C G t + R t - C t + G t

lemma controlledBattery_def (B₀ : ℝ) (R C G : ℕ → ℝ) (t : ℕ) :
    controlledBattery B₀ R C G t =
      match t with
      | 0 => B₀
      | k + 1 => controlledBattery B₀ R C G k + R k - C k + G k := by
  cases t <;> rfl

@[simp, grind =]
lemma controlledBattery_zero (B₀ : ℝ) (R C G : ℕ → ℝ) :
    controlledBattery B₀ R C G 0 = B₀ := rfl

@[simp, grind =]
lemma controlledBattery_succ (B₀ : ℝ) (R C G : ℕ → ℝ) (t : ℕ) :
    controlledBattery B₀ R C G (t + 1) = controlledBattery B₀ R C G t + R t - C t + G t := rfl

/-- Fundamental coupling between controlled and uncontrolled trajectories:
`controlledBattery B₀ R C G t = uncontrolledBattery B₀ R C t + ∑ s ∈ Finset.range t, G s`. -/
theorem controlledBattery_eq_uncontrolled_add_sum (B₀ : ℝ) (R C G : ℕ → ℝ) (t : ℕ) :
    controlledBattery B₀ R C G t = uncontrolledBattery B₀ R C t + ∑ s ∈ Finset.range t, G s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [controlledBattery_succ, uncontrolledBattery_succ, ih, Finset.sum_range_succ]
    ring

/-- The controlled battery trajectory is monotone in the auxiliary injection sequence `G`. -/
theorem controlledBattery_mono_injection (B₀ : ℝ) (R C : ℕ → ℝ) {G₁ G₂ : ℕ → ℝ} {t : ℕ}
    (hG : ∀ s < t, G₁ s ≤ G₂ s) :
    controlledBattery B₀ R C G₁ t ≤ controlledBattery B₀ R C G₂ t := by
  rw [controlledBattery_eq_uncontrolled_add_sum, controlledBattery_eq_uncontrolled_add_sum]
  exact add_le_add_right (Finset.sum_le_sum fun s hs ↦ hG s (Finset.mem_range.mp hs)) _

end BatteryTrajectories

/-! ### Greedy auxiliary energy injections -/

section GreedyPolicy

/-- Controlled battery trajectory under the greedy (minimal one-step) auxiliary energy policy,
clamped at `0` at every positive time step. -/
def greedyControlledBattery (B₀ : ℝ) (R C : ℕ → ℝ) : ℕ → ℝ
  | 0 => B₀
  | t + 1 => max 0 (greedyControlledBattery B₀ R C t + R t - C t)

lemma greedyControlledBattery_def (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyControlledBattery B₀ R C t =
      match t with
      | 0 => B₀
      | k + 1 => max 0 (greedyControlledBattery B₀ R C k + R k - C k) := by
  cases t <;> rfl

@[simp, grind =]
lemma greedyControlledBattery_zero (B₀ : ℝ) (R C : ℕ → ℝ) :
    greedyControlledBattery B₀ R C 0 = B₀ := rfl

@[simp, grind =]
lemma greedyControlledBattery_succ (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyControlledBattery B₀ R C (t + 1) =
      max 0 (greedyControlledBattery B₀ R C t + R t - C t) := rfl

/-- Greedy auxiliary energy injection at step `t`, chosen as the positive part of the shortfall
`-(greedyControlledBattery B₀ R C t + R t - C t)`. -/
def greedyInjection (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) : ℝ :=
  max 0 (-(greedyControlledBattery B₀ R C t + R t - C t))

lemma greedyInjection_def (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyInjection B₀ R C t = max 0 (-(greedyControlledBattery B₀ R C t + R t - C t)) := rfl

@[simp, grind =]
lemma greedyInjection_apply (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyInjection B₀ R C t = max 0 (-(greedyControlledBattery B₀ R C t + R t - C t)) := rfl

private lemma max_zero_eq_add_max_zero_neg (x : ℝ) : max 0 x = x + max 0 (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), add_zero]
  · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), add_neg_cancel]

/-- One-step evolution of `greedyControlledBattery` written as linear update plus
`greedyInjection`. -/
theorem greedyControlledBattery_succ_eq_add (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyControlledBattery B₀ R C (t + 1) =
      greedyControlledBattery B₀ R C t + R t - C t + greedyInjection B₀ R C t := by
  rw [greedyControlledBattery_succ, greedyInjection_def]
  exact max_zero_eq_add_max_zero_neg _

/-- Pointwise agreement between `greedyControlledBattery` and `controlledBattery` driven by
`greedyInjection`. -/
theorem greedyControlledBattery_eq_controlledBattery (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyControlledBattery B₀ R C t =
      controlledBattery B₀ R C (greedyInjection B₀ R C) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [greedyControlledBattery_succ_eq_add, controlledBattery_succ, ih]

/-- Function-level equality `greedyControlledBattery B₀ R C = controlledBattery B₀ R C
(greedyInjection B₀ R C)`. -/
theorem greedyControlledBattery_eq (B₀ : ℝ) (R C : ℕ → ℝ) :
    greedyControlledBattery B₀ R C = controlledBattery B₀ R C (greedyInjection B₀ R C) :=
  funext (greedyControlledBattery_eq_controlledBattery B₀ R C)

/-- Coupling between the greedy controlled battery trajectory and the uncontrolled trajectory plus
cumulative greedy injections. -/
theorem greedyControlledBattery_eq_uncontrolled_add_sum (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyControlledBattery B₀ R C t =
      uncontrolledBattery B₀ R C t + ∑ s ∈ Finset.range t, greedyInjection B₀ R C s := by
  rw [greedyControlledBattery_eq_controlledBattery, controlledBattery_eq_uncontrolled_add_sum]

/-- Every greedy auxiliary energy injection is nonnegative. -/
theorem greedyInjection_nonneg (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    0 ≤ greedyInjection B₀ R C t := by
  rw [greedyInjection_def]
  exact le_max_left _ _

/-- Starting from a nonnegative initial charge `0 ≤ B₀`, the greedy controlled battery remains
nonnegative at every time `t`. -/
theorem greedyControlledBattery_nonneg {B₀ : ℝ} (R C : ℕ → ℝ) (hB : 0 ≤ B₀) (t : ℕ) :
    0 ≤ greedyControlledBattery B₀ R C t := by
  cases t with
  | zero => simpa using hB
  | succ t => rw [greedyControlledBattery_succ]; exact le_max_left _ _

/-- One-step minimality of `greedyInjection`: it is the smallest nonnegative injection `g`
keeping the next controlled battery level `greedyControlledBattery B₀ R C t + R t - C t + g`
nonnegative. -/
theorem greedyInjection_le_of_nonneg (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (hnext : 0 ≤ greedyControlledBattery B₀ R C t + R t - C t + g) :
    greedyInjection B₀ R C t ≤ g := by
  rw [greedyInjection_def]
  exact max_le hg (by linarith)

/-- The greedy injection at step `t` vanishes if and only if the pre-injection battery level
`greedyControlledBattery B₀ R C t + R t - C t` is already nonnegative. -/
theorem greedyInjection_eq_zero_iff (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyInjection B₀ R C t = 0 ↔ 0 ≤ greedyControlledBattery B₀ R C t + R t - C t := by
  rw [greedyInjection_def, max_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- Whenever the greedy policy injects strictly positive energy at step `t`, the resulting
controlled battery level at `t + 1` drops to `0`. -/
theorem greedyControlledBattery_succ_eq_zero_of_injection_pos {B₀ : ℝ} {R C : ℕ → ℝ} {t : ℕ}
    (hpos : 0 < greedyInjection B₀ R C t) :
    greedyControlledBattery B₀ R C (t + 1) = 0 := by
  rw [greedyInjection_def, lt_max_iff] at hpos
  rcases hpos with h0 | hneg
  · exact absurd h0 (lt_irrefl 0)
  · rw [greedyControlledBattery_succ]
    exact max_eq_left (by linarith)

end GreedyPolicy

/-! ### Running minimum and cumulative deficit -/

section RunningMinDeficit

/-- Running minimum of the uncontrolled battery trajectory over indices `0 ≤ u ≤ t`. -/
def runningMinBattery (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) : ℝ :=
  (Finset.range (t + 1)).inf' Finset.nonempty_range_add_one (uncontrolledBattery B₀ R C)

lemma runningMinBattery_def (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    runningMinBattery B₀ R C t =
      (Finset.range (t + 1)).inf' Finset.nonempty_range_add_one (uncontrolledBattery B₀ R C) :=
  rfl

@[simp, grind =]
lemma runningMinBattery_zero (B₀ : ℝ) (R C : ℕ → ℝ) :
    runningMinBattery B₀ R C 0 = B₀ := by
  rw [runningMinBattery_def,
    Finset.inf'_congr Finset.nonempty_range_add_one Finset.range_one fun _ _ ↦ rfl,
    Finset.inf'_singleton, uncontrolledBattery_zero]

@[simp, grind =]
lemma runningMinBattery_succ (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    runningMinBattery B₀ R C (t + 1) =
      min (runningMinBattery B₀ R C t) (uncontrolledBattery B₀ R C (t + 1)) := by
  rw [runningMinBattery_def, runningMinBattery_def]
  have hrange : Finset.range (t + 1 + 1) = insert (t + 1) (Finset.range (t + 1)) :=
    Finset.range_add_one
  have hinf : (Finset.range (t + 1 + 1)).inf' Finset.nonempty_range_add_one
      (uncontrolledBattery B₀ R C) =
      (insert (t + 1) (Finset.range (t + 1))).inf'
        (Finset.insert_nonempty (t + 1) (Finset.range (t + 1))) (uncontrolledBattery B₀ R C) :=
    Finset.inf'_congr Finset.nonempty_range_add_one hrange fun _ _ ↦ rfl
  rw [hinf, Finset.inf'_insert (Finset.nonempty_range_add_one (n := t))]
  exact min_comm _ _

/-- The running minimum over `[0, t]` bounds every uncontrolled battery value at `k ≤ t`. -/
theorem runningMinBattery_le (B₀ : ℝ) (R C : ℕ → ℝ) {k t : ℕ} (hk : k ≤ t) :
    runningMinBattery B₀ R C t ≤ uncontrolledBattery B₀ R C k := by
  rw [runningMinBattery_def]
  exact Finset.inf'_le (uncontrolledBattery B₀ R C) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The running minimum up to `t` is at most the uncontrolled battery level at `t`. -/
theorem runningMinBattery_le_self (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    runningMinBattery B₀ R C t ≤ uncontrolledBattery B₀ R C t :=
  runningMinBattery_le B₀ R C le_rfl

/-- The running minimum up to `t` is at most the initial battery level `B₀`. -/
theorem runningMinBattery_le_init (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    runningMinBattery B₀ R C t ≤ B₀ :=
  runningMinBattery_le B₀ R C (Nat.zero_le t)

/-- Lower-bound characterization of `runningMinBattery`: `a ≤ runningMinBattery B₀ R C t` if and
only if `a ≤ uncontrolledBattery B₀ R C k` for all `k ≤ t`. -/
theorem le_runningMinBattery_iff (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) (a : ℝ) :
    a ≤ runningMinBattery B₀ R C t ↔ ∀ k ≤ t, a ≤ uncontrolledBattery B₀ R C k := by
  rw [runningMinBattery_def, Finset.le_inf'_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The running minimum of the uncontrolled battery trajectory is antitone in time `t`. -/
theorem runningMinBattery_antitone (B₀ : ℝ) (R C : ℕ → ℝ) :
    Antitone (runningMinBattery B₀ R C) := by
  intro t₁ t₂ ht
  rw [le_runningMinBattery_iff]
  intro k hk
  exact runningMinBattery_le B₀ R C (hk.trans ht)

/-- There exists an index `k ≤ t` at which the uncontrolled trajectory attains `runningMinBattery`.
-/
theorem exists_eq_runningMinBattery (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    ∃ k ≤ t, runningMinBattery B₀ R C t = uncontrolledBattery B₀ R C k := by
  rw [runningMinBattery_def]
  obtain ⟨k, hk, heq⟩ :=
    Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one (uncontrolledBattery B₀ R C)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), heq⟩

/-- Increasing consumption on `[0, T)` lowers the running minimum of the uncontrolled battery. -/
theorem runningMinBattery_antitone_consumption (B₀ : ℝ) (R : ℕ → ℝ) {C₁ C₂ : ℕ → ℝ} {T : ℕ}
    (hC : ∀ t < T, C₁ t ≤ C₂ t) :
    runningMinBattery B₀ R C₂ T ≤ runningMinBattery B₀ R C₁ T := by
  rw [le_runningMinBattery_iff]
  intro k hk
  refine (runningMinBattery_le B₀ R C₂ hk).trans ?_
  exact uncontrolledBattery_antitone_consumption B₀ R fun s hs ↦ hC s (hs.trans_le hk)

/-- Cumulative deficit of the uncontrolled trajectory over horizon `T`, defined as the positive
part `max 0 (-runningMinBattery B₀ R C T)`. -/
def cumulativeDeficit (B₀ : ℝ) (R C : ℕ → ℝ) (T : ℕ) : ℝ :=
  max 0 (-runningMinBattery B₀ R C T)

lemma cumulativeDeficit_def (B₀ : ℝ) (R C : ℕ → ℝ) (T : ℕ) :
    cumulativeDeficit B₀ R C T = max 0 (-runningMinBattery B₀ R C T) := rfl

/-- The cumulative deficit is always nonnegative. -/
theorem cumulativeDeficit_nonneg (B₀ : ℝ) (R C : ℕ → ℝ) (T : ℕ) :
    0 ≤ cumulativeDeficit B₀ R C T := by
  rw [cumulativeDeficit_def]
  exact le_max_left _ _

@[simp, grind =]
lemma cumulativeDeficit_zero {B₀ : ℝ} (R C : ℕ → ℝ) (hB : 0 ≤ B₀) :
    cumulativeDeficit B₀ R C 0 = 0 := by
  rw [cumulativeDeficit_def, runningMinBattery_zero]
  exact max_eq_left (neg_nonpos.mpr hB)

@[simp, grind =]
lemma cumulativeDeficit_succ (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    cumulativeDeficit B₀ R C (t + 1) =
      max (cumulativeDeficit B₀ R C t) (-uncontrolledBattery B₀ R C (t + 1)) := by
  rw [cumulativeDeficit_def, cumulativeDeficit_def, runningMinBattery_succ]
  rw [← max_neg_neg]
  exact (max_assoc 0 (-runningMinBattery B₀ R C t) (-uncontrolledBattery B₀ R C (t + 1))).symm

/-- Upper-bound characterization of `cumulativeDeficit`: for `0 ≤ a`, `cumulativeDeficit B₀ R C T
≤ a` if and only if `-uncontrolledBattery B₀ R C t ≤ a` for every `t ≤ T`. -/
theorem cumulativeDeficit_le_iff (B₀ : ℝ) (R C : ℕ → ℝ) (T : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    cumulativeDeficit B₀ R C T ≤ a ↔ ∀ t ≤ T, -uncontrolledBattery B₀ R C t ≤ a := by
  rw [cumulativeDeficit_def, max_le_iff, and_iff_right ha, neg_le, le_runningMinBattery_iff]
  refine forall₂_congr fun t _ ↦ ?_
  exact neg_le

/-- Every negated uncontrolled battery level at `k ≤ T` is bounded above by `cumulativeDeficit`. -/
theorem neg_uncontrolledBattery_le_cumulativeDeficit (B₀ : ℝ) (R C : ℕ → ℝ) {k T : ℕ}
    (hk : k ≤ T) :
    -uncontrolledBattery B₀ R C k ≤ cumulativeDeficit B₀ R C T :=
  (cumulativeDeficit_le_iff B₀ R C T (cumulativeDeficit_nonneg B₀ R C T)).mp le_rfl k hk

/-- The cumulative deficit is monotone nondecreasing in the horizon `T`. -/
theorem cumulativeDeficit_mono (B₀ : ℝ) (R C : ℕ → ℝ) :
    Monotone (cumulativeDeficit B₀ R C) := by
  intro T₁ T₂ hT
  rw [cumulativeDeficit_def, cumulativeDeficit_def]
  exact max_le_max_left 0 (neg_le_neg (runningMinBattery_antitone B₀ R C hT))

end RunningMinDeficit

/-! ### Cumulative-injection identity, pathwise optimality, and witness -/

section TheoremObjective

/-- Greedy injection at step `t` expressed via the uncontrolled level at `t + 1` and the
cumulative greedy injections up to `t`. -/
theorem greedyInjection_eq_max_neg_add_sum (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    greedyInjection B₀ R C t =
      max 0 (-(uncontrolledBattery B₀ R C (t + 1) +
        ∑ s ∈ Finset.range t, greedyInjection B₀ R C s)) := by
  rw [greedyInjection_def, greedyControlledBattery_eq_uncontrolled_add_sum,
    uncontrolledBattery_succ]
  congr 2
  ring

private lemma add_max_zero_neg_add_eq_max (a b : ℝ) : a + max 0 (-(b + a)) = max a (-b) := by
  rcases le_total 0 (b + a) with h | h
  · rw [max_eq_left (neg_nonpos.mpr h), add_zero, max_eq_left (by linarith)]
  · rw [max_eq_right (neg_nonneg.mpr h), max_eq_right (by linarith)]
    ring

/-- One-step recursion for cumulative greedy injections:
`∑ s ∈ Finset.range (t + 1), greedyInjection B₀ R C s =
  max (∑ s ∈ Finset.range t, greedyInjection B₀ R C s) (-uncontrolledBattery B₀ R C (t + 1))`. -/
theorem sum_greedyInjection_succ (B₀ : ℝ) (R C : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), greedyInjection B₀ R C s =
      max (∑ s ∈ Finset.range t, greedyInjection B₀ R C s)
        (-uncontrolledBattery B₀ R C (t + 1)) := by
  rw [Finset.sum_range_succ, greedyInjection_eq_max_neg_add_sum]
  exact add_max_zero_neg_add_eq_max _ _

/-- Cumulative greedy auxiliary energy injections over `[0, T)` equal the cumulative deficit of
the uncontrolled battery trajectory whenever `0 ≤ B₀`. -/
theorem sum_greedyInjection_eq_cumulativeDeficit {B₀ : ℝ} (R C : ℕ → ℝ) (hB : 0 ≤ B₀) :
    ∀ T : ℕ, ∑ t ∈ Finset.range T, greedyInjection B₀ R C t = cumulativeDeficit B₀ R C T
  | 0 => by rw [Finset.range_zero, Finset.sum_empty, cumulativeDeficit_zero R C hB]
  | t + 1 => by
    rw [sum_greedyInjection_succ, sum_greedyInjection_eq_cumulativeDeficit R C hB t,
      cumulativeDeficit_succ]

/-- Any nonnegative injection schedule `G'` maintaining `0 ≤ controlledBattery B₀ R C G' t` for
all `t ≤ T` has total injection at least `cumulativeDeficit B₀ R C T`. -/
theorem cumulativeDeficit_le_sum_of_feasible {B₀ : ℝ} {R C G' : ℕ → ℝ} {T : ℕ}
    (hG : ∀ t < T, 0 ≤ G' t) (hpos : ∀ t ≤ T, 0 ≤ controlledBattery B₀ R C G' t) :
    cumulativeDeficit B₀ R C T ≤ ∑ t ∈ Finset.range T, G' t := by
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range T, G' t :=
    Finset.sum_nonneg fun t ht ↦ hG t (Finset.mem_range.mp ht)
  rw [cumulativeDeficit_le_iff B₀ R C T hsum_nonneg]
  intro t ht
  have hctrl := hpos t ht
  rw [controlledBattery_eq_uncontrolled_add_sum] at hctrl
  have hsub_sum : ∑ s ∈ Finset.range t, G' s ≤ ∑ s ∈ Finset.range T, G' s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr ht)
      fun s hs _ ↦ hG s (Finset.mem_range.mp hs)
  linarith

/-- Pathwise optimality of the greedy injection policy: among all nonnegative auxiliary injection
schedules `G'` keeping `controlledBattery B₀ R C G' t` nonnegative on `[0, T]`, the greedy policy
minimizes the cumulative auxiliary injection `∑ t ∈ Finset.range T, G' t`. -/
theorem sum_greedyInjection_le_of_feasible {B₀ : ℝ} {R C G' : ℕ → ℝ} {T : ℕ} (hB : 0 ≤ B₀)
    (hG : ∀ t < T, 0 ≤ G' t) (hpos : ∀ t ≤ T, 0 ≤ controlledBattery B₀ R C G' t) :
    ∑ t ∈ Finset.range T, greedyInjection B₀ R C t ≤ ∑ t ∈ Finset.range T, G' t := by
  rw [sum_greedyInjection_eq_cumulativeDeficit R C hB T]
  exact cumulativeDeficit_le_sum_of_feasible hG hpos

/-- Increasing per-slot energy consumption on `[0, T)` can only increase the cumulative deficit. -/
theorem cumulativeDeficit_mono_consumption (B₀ : ℝ) (R : ℕ → ℝ) {C₁ C₂ : ℕ → ℝ} {T : ℕ}
    (hC : ∀ t < T, C₁ t ≤ C₂ t) :
    cumulativeDeficit B₀ R C₁ T ≤ cumulativeDeficit B₀ R C₂ T := by
  rw [cumulativeDeficit_def, cumulativeDeficit_def]
  exact max_le_max_left 0 (neg_le_neg (runningMinBattery_antitone_consumption B₀ R hC))

/-- Increasing per-slot harvested energy on `[0, T)` can only decrease the cumulative deficit. -/
theorem cumulativeDeficit_antitone_harvest (B₀ : ℝ) {R₁ R₂ : ℕ → ℝ} (C : ℕ → ℝ) {T : ℕ}
    (hR : ∀ t < T, R₁ t ≤ R₂ t) :
    cumulativeDeficit B₀ R₂ C T ≤ cumulativeDeficit B₀ R₁ C T := by
  refine (cumulativeDeficit_le_iff B₀ R₂ C T (cumulativeDeficit_nonneg B₀ R₁ C T)).mpr fun k hk ↦ ?_
  have hbat : uncontrolledBattery B₀ R₁ C k ≤ uncontrolledBattery B₀ R₂ C k :=
    uncontrolledBattery_mono_harvest B₀ C fun s hs ↦ hR s (hs.trans_le hk)
  exact (neg_le_neg hbat).trans (neg_uncontrolledBattery_le_cumulativeDeficit B₀ R₁ C hk)

/-- Increasing the initial battery energy can only decrease the cumulative deficit. -/
theorem cumulativeDeficit_antitone_init {B₀ B₁ : ℝ} (R C : ℕ → ℝ) (hB : B₀ ≤ B₁) (T : ℕ) :
    cumulativeDeficit B₁ R C T ≤ cumulativeDeficit B₀ R C T := by
  refine (cumulativeDeficit_le_iff B₁ R C T (cumulativeDeficit_nonneg B₀ R C T)).mpr fun k hk ↦ ?_
  have hbat := uncontrolledBattery_mono_init R C hB k
  exact (neg_le_neg hbat).trans (neg_uncontrolledBattery_le_cumulativeDeficit B₀ R C hk)

/-- Concrete non-vacuity and strict-suboptimality witness on a 3-step trajectory with nonnegative
initial charge, harvests, and consumptions: the uncontrolled trajectory achieves a strictly
positive deficit (`3`, attained at an interior step `t = 2`), the greedy injection sum equals this
deficit, and an admissible alternative injection schedule incurs strictly higher total energy (`4`).
-/
theorem exists_battery_deficit_witness :
    ∃ (B₀ : ℝ) (R C G' : ℕ → ℝ) (T : ℕ),
      0 ≤ B₀ ∧
      (∀ t, 0 ≤ R t) ∧
      (∀ t, 0 ≤ C t) ∧
      (∀ t < T, 0 ≤ G' t) ∧
      (∀ t ≤ T, 0 ≤ controlledBattery B₀ R C G' t) ∧
      0 < cumulativeDeficit B₀ R C T ∧
      ∑ t ∈ Finset.range T, greedyInjection B₀ R C t = cumulativeDeficit B₀ R C T ∧
      ∑ t ∈ Finset.range T, greedyInjection B₀ R C t < ∑ t ∈ Finset.range T, G' t := by
  let B₀ : ℝ := 1
  let R : ℕ → ℝ := fun t ↦ match t with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 0
  let C : ℕ → ℝ := fun t ↦ match t with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
  let G' : ℕ → ℝ := fun t ↦ match t with | 0 => 2 | 1 => 2 | _ => 0
  refine ⟨B₀, R, C, G', 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [B₀]
  · intro t; rcases t with _ | _ | _ | _ <;> norm_num [R]
  · intro t; rcases t with _ | _ | _ | _ <;> norm_num [C]
  · intro t ht; rcases t with _ | _ | _ | _ <;> first | omega | norm_num [G']
  · intro t ht
    rcases t with _ | _ | _ | _ | _
    · norm_num [B₀]
    · norm_num [B₀, R, C, G']
    · norm_num [B₀, R, C, G']
    · norm_num [B₀, R, C, G']
    · omega
  · simp only [cumulativeDeficit_def, runningMinBattery_succ, runningMinBattery_zero,
      uncontrolledBattery_succ, uncontrolledBattery_zero, B₀, R, C]
    norm_num
  · exact sum_greedyInjection_eq_cumulativeDeficit R C (by norm_num [B₀]) 3
  · rw [sum_greedyInjection_eq_cumulativeDeficit R C (by norm_num [B₀]) 3]
    simp only [cumulativeDeficit_def, runningMinBattery_succ, runningMinBattery_zero,
      uncontrolledBattery_succ, uncontrolledBattery_zero, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, B₀, R, C, G']
    norm_num

end TheoremObjective

end Papers.arxiv_2601_00823
