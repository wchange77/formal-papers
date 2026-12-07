module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyank Srivastava, Guido Cavraro, Jorge
   Cortes, "Agent-Supervisor Coordination for Decentralized Event-Triggered Optimization",
   arXiv:2109.05356 (v1), https://arxiv.org/abs/2109.05356, DOI:
   https://doi.org/10.1109/LCSYS.2021.3135510. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05356.Unconstrained
public import Mathlib.Order.WithBot

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Order.IsLUB
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Self-Triggered Equivalence, Trajectory Existence, and MIET Counterexample

This module complements `Papers.arxiv_2109_05356.Unconstrained` with three results for the
unconstrained decentralized event-triggered coordination scheme:

1. **Self-triggered implementation equivalence (Remark 3)**: defines `agentTriggerPred` and
   `IsFirstTriggerAfter`, and proves `remark_self_triggered_equiv` showing that the centralized
   open-stage no-trigger condition plus existence of a triggering agent at `t_next` is equivalent
   to `t_next` being the infimum over all agents `i : Fin n` of their first trigger times on
   `(t_curr, t_next]`.
2. **Constructive global trajectory existence**: constructs a global unconstrained event-triggered
   trajectory `(x, t, K)` from any initial state `x₀` by clamping the local gradient outside a
   compact ball containing `sublevelSet f g x₀`, integrating stagewise via
   `TauCeti.flowOfLipschitz`, and pasting stages at first-trigger infima
   (`exists_unconstrainedEventTriggeredTrajectory`,
   `exists_unconstrainedEventTriggeredTrajectory_of_assumptions`).
3. **Counterexample to the paper's unguarded Proposition 4.2 MIET formula**: defines
   `paperUnconstrainedMIET` (`(1 / (lam * L_f)) * log(1 + σ * lam * L_f / L_g)`) and constructs a
   1-dimensional quadratic witness (`prop_zeno_paper_formula_counterexample`) satisfying all
   standing and local assumptions with `K = none` on which every inter-event interval equals
   `(1 / 10) * log(3 / 2) < (1 / 10) * log 6 = paperUnconstrainedMIET 10 (1 / 2) 1 1`.

## Main declarations

- `agentTriggerPred`, `agentTriggerPred_def`, `agentTriggerPred_iff`: local decentralized
  triggering equality with nonzero residual.
- `IsFirstTriggerAfter`, `isFirstTriggerAfter_def`, `isFirstTriggerAfter_iff`: first hitting time
  in `WithTop ℝ` after `t_curr`.
- `remark_self_triggered_equiv`: equivalence between event-triggered stage termination and
  agent-wise self-triggered minimum hitting times (Remark 3).
- `exists_unconstrainedEventTriggeredTrajectory`,
  `exists_unconstrainedEventTriggeredTrajectory_of_assumptions`: constructive global existence of
  unconstrained event-triggered trajectories.
- `paperUnconstrainedMIET`, `paperUnconstrainedMIET_def`,
  `prop_zeno_paper_formula_counterexample`: explicit counterexample to the paper's unguarded
  Proposition 4.2 MIET formula.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.05356v1`, Section IV):

- Remark 3 (self-triggered implementation): `agentTriggerPred`, `IsFirstTriggerAfter`,
  `remark_self_triggered_equiv`.
- Section IV (``–``, well-posedness of hybrid execution):
  `exists_unconstrainedEventTriggeredTrajectory`,
  `exists_unconstrainedEventTriggeredTrajectory_of_assumptions`.
- Proposition 4.2 (``, unguarded MIET formula): `paperUnconstrainedMIET`,
  `prop_zeno_paper_formula_counterexample`.

## Formalization Notes

In `main.tex` (`arXiv:2109.05356v1`), `` states
that the minimum inter-event time is lower bounded by
$\tau_{\mathrm{paper}} = \frac{1}{\lambda H} \log(\sigma \lambda H / L_g + 1) > 0$, because eq (13)
(``) omits a factor of $\lambda$ when differentiating
$|x_i - x_i^k| / |z_i|$. Theorem
`prop_zeno_paper_formula_counterexample` constructs an explicit 1-dimensional strongly convex
quadratic instance ($n = 1$, $f_0(r) = \frac{1}{2} r^2$, $g(x) = \frac{1}{2} x_0^2$, $\lambda = 10$,
$\sigma = \frac{1}{2}$, $L_f = 1$, $L_g = 1$, $x_0 = 1$) with an infinite-horizon event-triggered
trajectory (`K = none`) whose inter-event times all equal $\frac{1}{10} \log(3/2)$, strictly
smaller than $\tau_{\mathrm{paper}} = \frac{1}{10} \log 6$ (while bounded below by
`sharpUnconstrainedMIET`).
-/

@[expose] public section

namespace Papers.arxiv_2109_05356

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section SelfTriggeredEquivalence

/-- Local decentralized triggering predicate for agent `i` at time `s` relative to reference
state `x_ref`: `L_g * |x s i - x_ref i| = σ * |deriv (f i) (x s i) + gradient g x_ref i| ≠ 0`. -/
def agentTriggerPred {n : ℕ} (f : Fin n → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ L_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (x_ref : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (s : ℝ) : Prop :=
  L_g * |x s i - x_ref i| = σ * |deriv (f i) (x s i) + gradient g x_ref i| ∧
  σ * |deriv (f i) (x s i) + gradient g x_ref i| ≠ 0

/-- Definitional unfolding of `agentTriggerPred`. -/
lemma agentTriggerPred_def {n : ℕ} (f : Fin n → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ L_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (x_ref : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (s : ℝ) :
    agentTriggerPred f g σ L_g x x_ref i s =
      (L_g * |x s i - x_ref i| = σ * |deriv (f i) (x s i) + gradient g x_ref i| ∧
       σ * |deriv (f i) (x s i) + gradient g x_ref i| ≠ 0) :=
  rfl

/-- Logical equivalence unfolding `agentTriggerPred`. -/
@[simp, grind =]
lemma agentTriggerPred_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ L_g : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {s : ℝ} :
    agentTriggerPred f g σ L_g x x_ref i s ↔
      L_g * |x s i - x_ref i| = σ * |deriv (f i) (x s i) + gradient g x_ref i| ∧
      σ * |deriv (f i) (x s i) + gradient g x_ref i| ≠ 0 :=
  Iff.rfl

/-- First hitting time `t_next ∈ WithTop ℝ` after `t_curr` for a predicate `P : ℝ → Prop`:
`(r : WithTop ℝ)` means `t_curr < r`, `P r` holds, and `¬ P s` for all `s ∈ (t_curr, r)`;
`⊤` means `¬ P s` for all `s > t_curr`. -/
def IsFirstTriggerAfter (P : ℝ → Prop) (t_curr : ℝ) (t_next : WithTop ℝ) : Prop :=
  WithTop.recTopCoe (∀ s > t_curr, ¬ P s)
    (fun r ↦ t_curr < r ∧ P r ∧ ∀ s ∈ Ioo t_curr r, ¬ P s) t_next

/-- Definitional unfolding of `IsFirstTriggerAfter`. -/
lemma isFirstTriggerAfter_def (P : ℝ → Prop) (t_curr : ℝ) (t_next : WithTop ℝ) :
    IsFirstTriggerAfter P t_curr t_next =
      WithTop.recTopCoe (∀ s > t_curr, ¬ P s)
        (fun r ↦ t_curr < r ∧ P r ∧ ∀ s ∈ Ioo t_curr r, ¬ P s) t_next :=
  rfl

/-- Logical equivalence unfolding `IsFirstTriggerAfter` at a finite time `(r : WithTop ℝ)`. -/
@[simp, grind =]
lemma isFirstTriggerAfter_coe_iff {P : ℝ → Prop} {t_curr r : ℝ} :
    IsFirstTriggerAfter P t_curr (r : WithTop ℝ) ↔
      t_curr < r ∧ P r ∧ ∀ s ∈ Ioo t_curr r, ¬ P s :=
  Iff.rfl

/-- Logical equivalence unfolding `IsFirstTriggerAfter` at `⊤`. -/
@[simp, grind =]
lemma isFirstTriggerAfter_top_iff {P : ℝ → Prop} {t_curr : ℝ} :
    IsFirstTriggerAfter P t_curr ⊤ ↔ ∀ s > t_curr, ¬ P s :=
  Iff.rfl

/-- Self-triggered implementation equivalence: for `t_curr < t_next`, the event-triggered
open-stage no-trigger condition on `(t_curr, t_next)` together with the existence of a triggering
agent at `t_next` holds if and only if `(t_next : WithTop ℝ)` is the infimum over all agents
`i : Fin n` of their first trigger times on `(t_curr, t_next]`. -/
theorem remark_self_triggered_equiv {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {σ L_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    {t_curr t_next : ℝ} (hlt : t_curr < t_next) :
    ((∀ s ∈ Ioo t_curr t_next, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g x x_ref i s) ∧
     (∃ i : Fin n, agentTriggerPred f g σ L_g x x_ref i t_next)) ↔
    ∃ t_agent : Fin n → WithTop ℝ,
      (∀ i : Fin n,
        IsFirstTriggerAfter (fun s ↦ s ≤ t_next ∧ agentTriggerPred f g σ L_g x x_ref i s)
          t_curr (t_agent i)) ∧
      (t_next : WithTop ℝ) = Finset.univ.inf t_agent := by
  classical
  constructor
  · rintro ⟨hno, i₀, htrig₀⟩
    let t_agent : Fin n → WithTop ℝ :=
      fun i ↦ if agentTriggerPred f g σ L_g x x_ref i t_next then (t_next : WithTop ℝ) else ⊤
    refine ⟨t_agent, fun i ↦ ?_, le_antisymm (Finset.le_inf fun i _ ↦ ?_) ?_⟩
    · dsimp only [t_agent]
      split_ifs with hi
      · exact ⟨hlt, ⟨le_rfl, hi⟩, fun s hs hP ↦ hno s hs i hP.2⟩
      · intro s hs hP
        rcases lt_trichotomy s t_next with hslt | rfl | hsgt
        · exact hno s ⟨hs, hslt⟩ i hP.2
        · exact hi hP.2
        · exact not_le_of_gt hsgt hP.1
    · dsimp only [t_agent]; split_ifs <;> simp
    · exact (Finset.inf_le (Finset.mem_univ i₀)).trans
        (by simp only [t_agent, ite_eq_left htrig₀, le_rfl])
  · rintro ⟨t_agent, hfirst, hinf⟩
    refine ⟨fun s hs i hP ↦ ?_, ?_⟩
    · have hfi := hfirst i
      cases hti : t_agent i with
      | top => rw [hti] at hfi; exact hfi s hs.1 ⟨hs.2.le, hP⟩
      | coe r =>
          have hle : (t_next : WithTop ℝ) ≤ (r : WithTop ℝ) :=
            hinf.trans_le (hti ▸ Finset.inf_le (Finset.mem_univ i))
          rw [hti] at hfi
          exact hfi.2.2 s ⟨hs.1, hs.2.trans_le (WithTop.coe_le_coe.mp hle)⟩ ⟨hs.2.le, hP⟩
    · by_contra hall; push Not at hall
      have hgt_all : ∀ s : Finset (Fin n), (t_next : WithTop ℝ) < s.inf t_agent := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [WithTop.coe_lt_top]
        | @insert a s _ ih =>
            rw [Finset.inf_insert]
            refine lt_min ?_ ih
            have hfa := hfirst a
            cases hta : t_agent a with
            | top => exact WithTop.coe_lt_top t_next
            | coe r =>
                rw [hta] at hfa
                have hle : (t_next : WithTop ℝ) ≤ (r : WithTop ℝ) :=
                  hinf.trans_le (hta ▸ Finset.inf_le (Finset.mem_univ a))
                rcases (WithTop.coe_le_coe.mp hle).eq_or_lt with rfl | hlt_r
                · exact absurd hfa.2.1.2 (hall a)
                · exact WithTop.coe_lt_coe.mpr hlt_r
      exact lt_irrefl _ (hinf ▸ hgt_all Finset.univ)

end SelfTriggeredEquivalence

section TrajectoryExistence

private def clampReal (M r : ℝ) : ℝ := max (-M) (min M r)

private lemma clampReal_eq_self {M r : ℝ} (hr : |r| ≤ M) : clampReal M r = r := by
  have h := abs_le.mp hr
  simp only [clampReal, min_eq_right h.2, max_eq_right h.1]

private lemma clampReal_mem_Icc {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : clampReal M r ∈ Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_max_left_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_min_left_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_right hb]

private lemma abs_clampReal_sub_le (M r s : ℝ) : |clampReal M r - clampReal M s| ≤ |r - s| :=
  (abs_max_left_le (-M) (min M r) (min M s)).trans (abs_min_left_le M r s)

private lemma norm_euclid_le_sum {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ≤ ∑ i : Fin n, |w i| := by
  have hw : w = ∑ i : Fin n, PiLp.single 2 i (w i) := by ext j; simp
  conv_lhs => rw [hw]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [PiLp.norm_single]; rfl)

private lemma validSchedule_monotone {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) : Monotone t :=
  monotone_nat_of_le_succ fun k ↦ by
    cases hK : K with
    | none => exact (ht.2.1 k (by simp [hK])).le
    | some K₀ =>
        by_cases hk : k < K₀
        · exact (ht.2.1 k (by simp [hK, hk])).le
        · have hge : K₀ ≤ k := not_lt.mp hk
          rw [ht.2.2 K₀ hK k hge, ht.2.2 K₀ hK (k + 1) (hge.trans (Nat.le_succ k))]

private lemma validSchedule_nonneg {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) (k : ℕ) : 0 ≤ t k :=
  ht.1 ▸ validSchedule_monotone ht (Nat.zero_le k)

private lemma continuousOn_Ici_of_stages {α : Type*} [TopologicalSpace α] {x : ℝ → α}
    {t : ℕ → ℝ} {K : Option ℕ} (ht : ValidTriggerSchedule t K)
    (hstage : ∀ k, stageActive K k → ContinuousOn x (Icc (t k) (t (k + 1))))
    (htail : ∀ K₀, K = some K₀ → ContinuousOn x (Ici (t K₀)))
    (hcov : ∀ s ≥ 0, (∃ k, stageActive K k ∧ s < t (k + 1)) ∨ (∃ K₀, K = some K₀)) :
    ContinuousOn x (Ici 0) := by
  classical
  have hpaste_stage : ∀ j, stageActive K (j + 1) →
      ContinuousOn x (Icc (t j) (t (j + 2))) := fun j hj1 ↦ by
    have hj : stageActive K j := by
      cases hK : K with
      | none => simp
      | some K₀ => simp only [stageActive_iff, hK] at hj1 ⊢; omega
    have hunion : Icc (t j) (t (j + 1)) ∪ Icc (t (j + 1)) (t (j + 2)) = Icc (t j) (t (j + 2)) :=
      Icc_union_Icc_eq_Icc (ht.2.1 j hj).le (ht.2.1 (j + 1) hj1).le
    rw [← hunion]
    exact (hstage j hj).union_of_isClosed (hstage (j + 1) hj1) isClosed_Icc isClosed_Icc
  have hcont_lt : ∀ s ≥ 0, ∀ M : ℕ, stageActive K M → s < t (M + 1) →
      ContinuousWithinAt x (Ici 0) s := fun s hs M hM hsM ↦ by
    have hex : ∃ k : ℕ, s < t (k + 1) := ⟨M, hsM⟩
    have hk_le : Nat.find hex ≤ M := Nat.find_min' hex hsM
    have hk_act : stageActive K (Nat.find hex) := by
      cases hK : K with
      | none => simp
      | some K₀ => simp only [stageActive_iff, hK] at hM ⊢; omega
    have hs_lt : s < t (Nat.find hex + 1) := Nat.find_spec hex
    rcases hk_eq : Nat.find hex with _ | j
    · have hs_lt1 : s < t 1 := by simpa [hk_eq] using hs_lt
      have hst0 : ContinuousOn x (Icc 0 (t 1)) := by
        simpa [hk_eq, ht.1] using hstage 0 (hk_eq ▸ hk_act)
      have hnhds : Icc 0 (t 1) ∈ nhdsWithin s (Ici 0) :=
        mem_nhdsWithin.mpr ⟨Iio (t 1), isOpen_Iio, hs_lt1, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
      exact (hst0.continuousWithinAt ⟨hs, hs_lt1.le⟩).mono_of_mem_nhdsWithin hnhds
    · have hmin_not : ¬ s < t (j + 1) := by
        have hlt_j : j < Nat.find hex := by omega
        exact Nat.find_min hex hlt_j
      have htj_le : t (j + 1) ≤ s := not_lt.mp hmin_not
      have hs_lt2 : s < t (j + 2) := by simpa [hk_eq] using hs_lt
      rcases htj_le.eq_or_lt with h_eq | hgt
      · have hj_act : stageActive K j := by
          cases hK : K with
          | none => simp
          | some K₀ => simp only [stageActive_iff, hK] at hk_act ⊢; omega
        have hnhds : Icc (t j) (t (j + 2)) ∈ nhds s :=
          Icc_mem_nhds (h_eq ▸ ht.2.1 j hj_act) hs_lt2
        exact ((hpaste_stage j (hk_eq ▸ hk_act)).continuousAt hnhds).continuousWithinAt
      · have hnhds : Icc (t (j + 1)) (t (j + 2)) ∈ nhds s := Icc_mem_nhds hgt hs_lt2
        exact ((hstage (j + 1) (hk_eq ▸ hk_act)).continuousAt hnhds).continuousWithinAt
  intro s hs
  rcases hcov s hs with ⟨k, hk, hsk⟩ | ⟨K₀, hK⟩
  · exact hcont_lt s hs k hk hsk
  · by_cases hs_lt : s < t K₀
    · have hK₀_pos : 0 < K₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; linarith [ht.1, mem_Ici.mp hs]
      exact hcont_lt s hs (K₀ - 1) (by simp only [stageActive_iff, hK]; omega)
        (by rwa [Nat.sub_add_cancel hK₀_pos])
    · push Not at hs_lt
      rcases hs_lt.eq_or_lt with h_eq | hgt
      · rcases hK₀ : K₀ with _ | j
        · have ht0 : t 0 = 0 := ht.1
          have htail0 : ContinuousOn x (Ici 0) := by
            simpa [hK₀, ht0] using htail 0 (hK₀ ▸ hK)
          exact htail0.continuousWithinAt (by simpa [h_eq, hK₀, ht0] using hs)
        · have hK' : K = some (j + 1) := hK₀ ▸ hK
          have hj_act : stageActive K j := by simp [stageActive_iff, hK']
          have hunion : Icc (t j) (t (j + 1)) ∪ Ici (t (j + 1)) = Ici (t j) :=
            Icc_union_Ici_eq_Ici (ht.2.1 j hj_act).le
          have hpaste : ContinuousOn x (Ici (t j)) := by
            rw [← hunion]
            exact (hstage j hj_act).union_of_isClosed (htail (j + 1) hK')
              isClosed_Icc isClosed_Ici
          exact (hpaste.continuousAt (Ici_mem_nhds (h_eq.symm ▸ hK₀ ▸ ht.2.1 j hj_act)))
            |>.continuousWithinAt
      · exact ((htail K₀ hK).continuousAt (Ici_mem_nhds hgt)).continuousWithinAt

private lemma local_resid_zero_persist {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam a b M : ℝ}
    (hlam : 0 < lam) (hab : a ≤ b) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {x_ref : EuclideanSpace ℝ (Fin n)} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_box : ∀ u ∈ Icc a b, ∀ j : Fin n, |γ u j| ≤ M)
    (hγ_ode : ∀ u ∈ Ioo a b, HasDerivAt γ (-lam • (separableGrad f (γ u) + gradient g x_ref)) u)
    (i : Fin n) (h0 : deriv (f i) (γ a i) + gradient g x_ref i = 0) :
    ∀ s ∈ Icc a b, deriv (f i) (γ s i) + gradient g x_ref i = 0 := by
  have h1 := (contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i)
  have h2 := (contDiff_succ_iff_deriv (n := 0)).mp h1.2.2
  have h2_cont : Continuous (deriv (deriv (f i))) := contDiff_zero.mp h2.2.2
  obtain ⟨K_i, hK_i⟩ := isCompact_Icc (a := -M) (b := M).exists_bound_of_continuousOn
    h2_cont.continuousOn
  set C := max K_i 0
  have hC : 0 ≤ C := le_max_right K_i 0
  let w : ℝ → ℝ := fun u ↦ deriv (f i) (γ u i) + gradient g x_ref i
  have hw_cont : ContinuousOn w (Icc a b) :=
    (h1.2.2.continuous.comp_continuousOn
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hγ_cont)).add continuousOn_const
  let w' : ℝ → ℝ := fun u ↦ -lam * deriv (deriv (f i)) (γ u i) * w u
  have hw'_cont : ContinuousOn w' (Icc a b) :=
    (continuousOn_const.mul (h2_cont.comp_continuousOn
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hγ_cont))).mul hw_cont
  have hstep := abs_sub_le_integral_of_hasDerivAt hw_cont
    (fun u hu ↦ by
      have hc : HasDerivAt (fun v ↦ γ v i) (-lam * (deriv (f i) (γ u i) + gradient g x_ref i)) u :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u (hγ_ode u hu)).congr_deriv
          (by simp [separableGrad_apply, mul_add])
      have hd := ((h2.1 (γ u i)).hasDerivAt.comp u hc).add_const (gradient g x_ref i)
      exact hd.congr_deriv (by dsimp only [w', w, Function.comp_def]; ring))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw'_cont.integrableOn_Icc)
    (fun u hu ↦ by
      have h2_nn : 0 ≤ deriv (deriv (f i)) (γ u i) := by
        have hmono := ConvexOn.monotoneOn_deriv (hA.1 i) fun r _ ↦ h1.1 r
        refine ge_of_tendsto
          (by simpa [smul_eq_mul] using (h2.1 (γ u i)).hasDerivAt.tendsto_slope_zero_right) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonneg (inv_nonneg.mpr ht.le)
          (sub_nonneg.mpr (hmono (Set.mem_univ _) (Set.mem_univ _) (le_add_of_nonneg_right ht.le)))
      have hbd : deriv (deriv (f i)) (γ u i) ≤ C :=
        (le_abs_self _).trans ((hK_i (γ u i)
          (abs_le.mp (hγ_box u (Ioo_subset_Icc_self hu) i))).trans (le_max_left K_i 0))
      rw [show |w' u| = lam * deriv (deriv (f i)) (γ u i) * |w u| by
        simp only [w', abs_mul, abs_neg, abs_of_pos hlam, abs_of_nonneg h2_nn]]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hlam.le) (abs_nonneg _))
  intro s hs
  have hfwd := TauCeti.le_mul_exp_of_le_add_mul_integral
    (hw_cont.mono (Icc_subset_Icc_right hs.2)).abs (mul_nonneg hlam.le hC)
    (fun u hu ↦ by
      have := abs_sub_abs_le_abs_sub (w u) (w a)
      linarith [hstep a u le_rfl hu.1 (hu.2.trans hs.2)]) s ⟨hs.1, le_rfl⟩
  exact abs_nonpos_iff.mp (by simpa [w, h0] using hfwd)

/-- Constructive global trajectory existence: under `UnconstrainedAssumptions`, for any
`lam > 0`, `σ ∈ (0, 1)`, `L_g ≥ 0`, and initial state `x₀` such that `gradient g` is
`L_g`-Lipschitz on `sublevelSet f g x₀`, there exists a global unconstrained event-triggered
trajectory `(x, t, K)` starting at `x 0 = x₀`. -/
theorem exists_unconstrainedEventTriggeredTrajectory {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g x₀)) :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) (K : Option ℕ),
      x 0 = x₀ ∧ IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K := by
  classical
  have hobj_grad : ∀ y : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun z ↦ separableCost f z + g z) (separableGrad f y + gradient g y) y := by
    intro y; rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact ((hasGradientAt_separableCost fun i ↦
      ((contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i)).1 (y i)).hasFDerivAt).add
      (hA.2.2.2.1.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt
  have hobj_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ separableCost f y + g y) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hobj_grad y).continuousAt
  have hcomp : IsCompact (sublevelSet f g x₀) :=
    isCompact_sublevel_of_convex_unique_min hobj_cont
      ((convexOn_separableCost hA.1).add hA.2.1) hA.2.2.2.2.2 (separableCost f x₀ + g x₀)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by linarith [le_max_right R 0]
  have hsub_norm : ∀ y ∈ sublevelSet f g x₀, ‖y‖ < M := fun y hy ↦
    (by simpa [dist_eq_norm] using hR hy : ‖y‖ ≤ R).trans_lt (by linarith [le_max_left R 0])
  have hsub_box : ∀ y ∈ sublevelSet f g x₀, ∀ i : Fin n, |y i| < M := fun y hy i ↦
    (PiLp.norm_apply_le y i).trans_lt (hsub_norm y hy)
  have hC_ex : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧
      LipschitzOnWith (Real.toNNReal C) (deriv (f i)) (Icc (-M) M) := fun i ↦ by
    have h1 := (contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i)
    have h2 := (contDiff_succ_iff_deriv (n := 0)).mp h1.2.2
    obtain ⟨K_i, hK_i⟩ := isCompact_Icc (a := -M) (b := M).exists_bound_of_continuousOn
      (contDiff_zero.mp h2.2.2).continuousOn
    refine ⟨max K_i 0, le_max_right K_i 0, (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_deriv_le
      (fun r _ ↦ h2.1 r) fun r hr ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right K_i 0)]
    exact (hK_i r hr).trans (le_max_left K_i 0)
  choose C hC_nn hC_lip using hC_ex
  let v_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ deriv (f i) (clampReal M (y i)))
  have hv_f_eq : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, |y i| ≤ M) → v_f y = separableGrad f y :=
    fun y hy ↦ by ext i; simp [v_f, clampReal_eq_self (hy i), separableGrad_apply]
  let L_vf : ℝ := ∑ i : Fin n, C i
  have hL_vf_nn : 0 ≤ L_vf := Finset.sum_nonneg fun i _ ↦ hC_nn i
  have hv_f_lip : LipschitzWith (Real.toNNReal L_vf) v_f :=
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [Real.coe_toNNReal L_vf hL_vf_nn, dist_eq_norm, dist_eq_norm]
      refine (norm_euclid_le_sum (v_f y - v_f z)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (hC_lip i).dist_le_mul _ (clampReal_mem_Icc hM_pos.le (y i)) _
        (clampReal_mem_Icc hM_pos.le (z i))
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (C i) (hC_nn i)] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left
        ((abs_clampReal_sub_le M (y i) (z i)).trans (PiLp.norm_apply_le (y - z) i)) (hC_nn i))
  let field : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x_ref y ↦ -lam • (v_f y + gradient g x_ref)
  have hfield_lip : ∀ x_ref, LipschitzWith (lam.toNNReal * Real.toNNReal L_vf) (field x_ref) :=
    fun x_ref ↦ LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [NNReal.coe_mul, Real.coe_toNNReal lam hlam.le, Real.coe_toNNReal L_vf hL_vf_nn,
        dist_eq_norm, dist_eq_norm]
      have hsub : field x_ref y - field x_ref z = -lam • (v_f y - v_f z) := by
        dsimp only [field]; rw [smul_add, smul_add, add_sub_add_right_eq_sub, smul_sub]
      have hv_dist : ‖v_f y - v_f z‖ ≤ L_vf * ‖y - z‖ := by
        have hd := hv_f_lip.dist_le_mul y z
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L_vf hL_vf_nn] at hd
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hlam, mul_assoc]
      exact mul_le_mul_of_nonneg_left hv_dist hlam.le
  let flow : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x_ref s ↦ TauCeti.flowOfLipschitz (field x_ref) (hfield_lip x_ref) s x_ref
  have hflow_0 : ∀ x_ref, flow x_ref 0 = x_ref := fun x_ref ↦
    congr_fun (TauCeti.flowOfLipschitz (field x_ref) (hfield_lip x_ref)).map_zero x_ref
  have hflow_cont : ∀ x_ref, Continuous (flow x_ref) :=
    fun x_ref ↦ (TauCeti.isIntegralCurve_flowOfLipschitz (hfield_lip x_ref) x_ref).continuous
  have hflow_deriv : ∀ x_ref u, HasDerivAt (flow x_ref) (field x_ref (flow x_ref u)) u :=
    fun x_ref u ↦ TauCeti.hasDerivAt_flowOfLipschitz (hfield_lip x_ref) x_ref u
  have hstage_step : ∀ x_ref ∈ sublevelSet f g x₀,
      ∃ o : Option (EuclideanSpace ℝ (Fin n) × ℝ),
        match o with
        | some (xn, Δ) =>
            0 < Δ ∧ xn = flow x_ref Δ ∧ xn ∈ sublevelSet f g x₀ ∧
            (∀ s ∈ Icc 0 Δ, flow x_ref s ∈ sublevelSet f g x₀) ∧
            (∀ u ∈ Ioo 0 Δ, HasDerivAt (flow x_ref)
              (-lam • (separableGrad f (flow x_ref u) + gradient g x_ref)) u) ∧
            (∀ u ∈ Ioo 0 Δ, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g (flow x_ref) x_ref i u) ∧
            (∃ i : Fin n, agentTriggerPred f g σ L_g (flow x_ref) x_ref i Δ)
        | none =>
            (∀ s ≥ 0, flow x_ref s ∈ sublevelSet f g x₀) ∧
            (∀ u > 0, HasDerivAt (flow x_ref)
              (-lam • (separableGrad f (flow x_ref u) + gradient g x_ref)) u) ∧
            (∀ u > 0, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g (flow x_ref) x_ref i u) := by
    intro x_ref hx_ref_sub
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := flow x_ref
    have hγ0 : γ 0 = x_ref := hflow_0 x_ref
    have h_in_sub : ∀ T > 0,
        (∀ u ∈ Ioo 0 T, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g γ x_ref i u) →
        ∀ s ∈ Icc 0 T, γ s ∈ sublevelSet f g x₀ := fun T hT hno ↦ by
      let B : Set ℝ := {b ∈ Icc 0 T | ∀ u ∈ Icc 0 b, γ u ∈ sublevelSet f g x₀}
      have h0B : (0 : ℝ) ∈ B := ⟨⟨le_rfl, hT.le⟩, fun u hu ↦ by
        rw [le_antisymm hu.2 hu.1, hγ0]; exact hx_ref_sub⟩
      have hB_bdd : BddAbove B := ⟨T, fun _ h ↦ h.1.2⟩
      set b := sSup B
      have hb_nn : 0 ≤ b := le_csSup hB_bdd h0B
      have hb_le : b ≤ T := csSup_le ⟨0, h0B⟩ fun _ h ↦ h.1.2
      have hsub_cl : IsClosed (γ ⁻¹' sublevelSet f g x₀) :=
        (isClosed_le hobj_cont continuous_const).preimage (hflow_cont x_ref)
      have hb_in : ∀ u ∈ Icc 0 b, γ u ∈ sublevelSet f g x₀ := fun u hu ↦
        hu.2.eq_or_lt.elim (fun heq ↦ heq ▸ hsub_cl.closure_subset_iff.mpr
          (fun b' (hb' : b' ∈ B) ↦ hb'.2 b' ⟨hb'.1.1, le_rfl⟩)
          (Metric.mem_closure_iff.mpr fun ε hε ↦ by
            obtain ⟨b', hb'B, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0B⟩ (by linarith : b - ε < b)
            exact ⟨b', hb'B, by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_csSup hB_bdd hb'B))]; linarith⟩))
          fun hlt ↦ by
            obtain ⟨b', hb'B, hub'⟩ := exists_lt_of_lt_csSup ⟨0, h0B⟩ hlt
            exact hb'B.2 u ⟨hu.1, hub'.le⟩
      by_contra hnot
      have hb_lt : b < T := lt_of_le_of_ne hb_le fun heq ↦ hnot (by simpa [heq] using hb_in)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hflow_cont x_ref).continuousAt
        (M - ‖γ b‖) (sub_pos.mpr (hsub_norm (γ b) (hb_in b ⟨hb_nn, le_rfl⟩)))
      let δ := min ((T - b) / 2) (δ₁ / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hδ₁_pos)
      have hδ_le_T : b + δ ≤ T := by
        have := min_le_left ((T - b) / 2) (δ₁ / 2); dsimp only [δ]; linarith
      have hbox_ext : ∀ u ∈ Icc 0 (b + δ), ∀ i : Fin n, |γ u i| ≤ M := fun u hu i ↦ by
        rcases le_or_gt u b with hub | hub
        · exact (hsub_box (γ u) (hb_in u ⟨hu.1, hub⟩) i).le
        · have hd := hδ₁ (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hub)]
            have := min_le_right ((T - b) / 2) (δ₁ / 2); dsimp only [δ] at hu; linarith [hu.2])
          rw [dist_eq_norm] at hd
          have hnorm_le : ‖γ u‖ ≤ ‖γ u - γ b‖ + ‖γ b‖ := by
            simpa [sub_add_cancel] using norm_add_le (γ u - γ b) (γ b)
          exact (PiLp.norm_apply_le (γ u) i).trans (hnorm_le.trans (by linarith))
      have hseg := (stage_segment_sublevel_invariant hA hlam hσ_pos hσ_lt hLg
        (by linarith : (0 : ℝ) < b + δ) hx_ref_sub hLg_lip hγ0
        (hflow_cont x_ref).continuousOn
        (fun u hu ↦ by
          have heq := hv_f_eq (γ u) (hbox_ext u (Ioo_subset_Icc_self hu))
          simpa [γ, field, heq] using hflow_deriv x_ref u)
        (fun u hu i ↦ hno u ⟨hu.1, hu.2.trans_le hδ_le_T⟩ i)).1
      linarith [le_csSup hB_bdd (a := b + δ) ⟨⟨by linarith, hδ_le_T⟩, hseg⟩]
    let trigSet : Set ℝ := {s : ℝ | 0 < s ∧ ∃ i : Fin n, agentTriggerPred f g σ L_g γ x_ref i s}
    by_cases hne : trigSet.Nonempty
    · have hbdd : BddBelow trigSet := ⟨0, fun _ h ↦ h.1.le⟩
      set Δ := sInf trigSet
      have hΔ_nn : 0 ≤ Δ := le_csInf hne fun _ h ↦ h.1.le
      obtain ⟨seq, _, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sInf hne hbdd
      have hex_i : ∀ m : ℕ, ∃ i : Fin n, agentTriggerPred f g σ L_g γ x_ref i (seq m) :=
        fun m ↦ (hseq_mem m).2
      choose i_seq hi_seq using hex_i
      obtain ⟨i₁, hi₁_inf⟩ := Finite.exists_infinite_fiber i_seq
      have hi₁_set : (Set.ofPred (fun m ↦ i_seq m = i₁)).Infinite :=
        Set.infinite_coe_iff.mp hi₁_inf
      let φ : ℕ → ℕ := Nat.nth (fun m ↦ i_seq m = i₁)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hi₁_set
      have hφ_eq : ∀ m, i_seq (φ m) = i₁ := fun m ↦ Nat.nth_mem_of_infinite hi₁_set m
      let s' : ℕ → ℝ := fun m ↦ seq (φ m)
      have hs'_lim : Tendsto s' atTop (nhds Δ) := hseq_lim.comp hφ_mono.tendsto_atTop
      have hs'_ge : ∀ m, Δ ≤ s' m := fun m ↦ csInf_le hbdd (hseq_mem (φ m))
      have hs'_trig : ∀ m, agentTriggerPred f g σ L_g γ x_ref i₁ (s' m) := fun m ↦ by
        simpa [s', hφ_eq m] using hi_seq (φ m)
      have h1 := (contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i₁)
      have hlim_eq : L_g * |γ Δ i₁ - x_ref i₁| =
          σ * |deriv (f i₁) (γ Δ i₁) + gradient g x_ref i₁| := by
        have h_lhs : Tendsto (fun m ↦ L_g * |γ (s' m) i₁ - x_ref i₁|) atTop
            (nhds (L_g * |γ Δ i₁ - x_ref i₁|)) :=
          (continuous_const.mul ((PiLp.continuous_apply 2 _ i₁).comp (hflow_cont x_ref)
            |>.sub continuous_const).abs).continuousAt.tendsto.comp hs'_lim
        have h_rhs : Tendsto (fun m ↦ σ * |deriv (f i₁) (γ (s' m) i₁) + gradient g x_ref i₁|) atTop
            (nhds (σ * |deriv (f i₁) (γ Δ i₁) + gradient g x_ref i₁|)) :=
          (continuous_const.mul ((h1.2.2.continuous.comp
            ((PiLp.continuous_apply 2 _ i₁).comp (hflow_cont x_ref))).add
            continuous_const).abs).continuousAt.tendsto.comp hs'_lim
        exact tendsto_nhds_unique (h_lhs.congr fun m ↦ (hs'_trig m).1) h_rhs
      have hΔ_pos : 0 < Δ := by
        refine lt_of_le_of_ne hΔ_nn fun h0 ↦ ?_
        have hΔ0 : Δ = 0 := h0.symm
        by_cases hres0 : deriv (f i₁) (x_ref i₁) + gradient g x_ref i₁ = 0
        · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hflow_cont x_ref).continuousAt
            (M - ‖γ 0‖) (sub_pos.mpr (hsub_norm (γ 0) (by simpa [hγ0] using hx_ref_sub)))
          have hbox0 : ∀ u ∈ Icc 0 (δ₀ / 2), ∀ j : Fin n, |γ u j| ≤ M := fun u hu j ↦ by
            have hd := hδ₀ (by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])
            rw [dist_eq_norm] at hd
            have hnorm_le : ‖γ u‖ ≤ ‖γ u - γ 0‖ + ‖γ 0‖ := by
              simpa [sub_add_cancel] using norm_add_le (γ u - γ 0) (γ 0)
            exact (PiLp.norm_apply_le (γ u) j).trans (hnorm_le.trans (by linarith))
          have hpersist := local_resid_zero_persist hA hlam (half_pos hδ₀_pos).le
            (hflow_cont x_ref).continuousOn hbox0 (fun u hu ↦ by
              have heq := hv_f_eq (γ u) (hbox0 u (Ioo_subset_Icc_self hu))
              simpa [γ, field, heq] using hflow_deriv x_ref u)
            i₁ (by rw [hflow_0 x_ref]; exact hres0)
          obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (hΔ0 ▸ hs'_lim) (δ₀ / 2) (half_pos hδ₀_pos)
          have hsm_mem : s' m ∈ Icc 0 (δ₀ / 2) := ⟨hΔ0 ▸ hs'_ge m, by
            have := hm m le_rfl
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ0 ▸ hs'_ge m)] at this; exact this.le⟩
          exact (hs'_trig m).2 (by rw [hpersist (s' m) hsm_mem, abs_zero, mul_zero])
        · rw [hΔ0, hγ0, sub_self, abs_zero, mul_zero] at hlim_eq
          exact (mul_pos hσ_pos (abs_pos.mpr hres0)).ne' hlim_eq.symm
      have hno_Δ : ∀ u ∈ Ioo 0 Δ, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g γ x_ref i u :=
        fun u hu i ht ↦ not_lt_of_ge (csInf_le hbdd ⟨hu.1, i, ht⟩) hu.2
      have hsub_Δ := h_in_sub Δ hΔ_pos hno_Δ
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp (hflow_cont x_ref).continuousAt
        (M - ‖γ Δ‖) (sub_pos.mpr (hsub_norm (γ Δ) (hsub_Δ Δ (right_mem_Icc.mpr hΔ_pos.le))))
      have hbox_Δ : ∀ u ∈ Icc 0 (Δ + δ' / 2), ∀ j : Fin n, |γ u j| ≤ M := fun u hu j ↦ by
        rcases le_or_gt u Δ with huΔ | huΔ
        · exact (hsub_box (γ u) (hsub_Δ u ⟨hu.1, huΔ⟩) j).le
        · have hd := hδ' (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huΔ)]; linarith [hu.2])
          rw [dist_eq_norm] at hd
          have hnorm_le : ‖γ u‖ ≤ ‖γ u - γ Δ‖ + ‖γ Δ‖ := by
            simpa [sub_add_cancel] using norm_add_le (γ u - γ Δ) (γ Δ)
          exact (PiLp.norm_apply_le (γ u) j).trans (hnorm_le.trans (by linarith))
      have hres_Δ : deriv (f i₁) (γ Δ i₁) + gradient g x_ref i₁ ≠ 0 := fun h0 ↦ by
        have hpersist := local_resid_zero_persist hA hlam (a := Δ) (b := Δ + δ' / 2)
          (by linarith) (hflow_cont x_ref).continuousOn
          (fun u hu ↦ hbox_Δ u ⟨hΔ_pos.le.trans hu.1, hu.2⟩)
          (fun u hu ↦ by
            have heq := hv_f_eq (γ u) (hbox_Δ u ⟨hΔ_pos.le.trans hu.1.le, hu.2.le⟩)
            simpa [γ, field, heq] using hflow_deriv x_ref u) i₁ h0
        obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hs'_lim (δ' / 2) (half_pos hδ'_pos)
        have hsm_mem : s' m ∈ Icc Δ (Δ + δ' / 2) := ⟨hs'_ge m, by
          have := hm m le_rfl
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hs'_ge m))] at this; linarith⟩
        exact (hs'_trig m).2 (by rw [hpersist (s' m) hsm_mem, abs_zero, mul_zero])
      refine ⟨some (γ Δ, Δ), hΔ_pos, rfl, hsub_Δ Δ (right_mem_Icc.mpr hΔ_pos.le), hsub_Δ,
        fun u hu ↦ by
          have heq := hv_f_eq (γ u) fun j ↦
            (hsub_box (γ u) (hsub_Δ u (Ioo_subset_Icc_self hu)) j).le
          simpa [γ, field, heq] using hflow_deriv x_ref u,
        hno_Δ, ⟨i₁, hlim_eq, mul_ne_zero hσ_pos.ne' (abs_ne_zero.mpr hres_Δ)⟩⟩
    · have hno_all : ∀ u > 0, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g γ x_ref i u :=
        fun u hu i ht ↦ hne ⟨u, hu, i, ht⟩
      have hsub_all : ∀ s ≥ 0, γ s ∈ sublevelSet f g x₀ := fun s hs ↦
        h_in_sub (s + 1) (by linarith) (fun u hu ↦ hno_all u hu.1) s ⟨hs, by linarith⟩
      exact ⟨none, hsub_all, fun u hu ↦ by
        have heq := hv_f_eq (γ u) fun j ↦ (hsub_box (γ u) (hsub_all u hu.le) j).le
        simpa [γ, field, heq] using hflow_deriv x_ref u, hno_all⟩
  let stepFn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun x_ref ↦ if h : x_ref ∈ sublevelSet f g x₀ then Classical.choose (hstage_step x_ref h)
      else none
  have hstepFn : ∀ x_ref (hx : x_ref ∈ sublevelSet f g x₀),
      match stepFn x_ref with
      | some (xn, Δ) =>
          0 < Δ ∧ xn = flow x_ref Δ ∧ xn ∈ sublevelSet f g x₀ ∧
          (∀ s ∈ Icc 0 Δ, flow x_ref s ∈ sublevelSet f g x₀) ∧
          (∀ u ∈ Ioo 0 Δ, HasDerivAt (flow x_ref)
            (-lam • (separableGrad f (flow x_ref u) + gradient g x_ref)) u) ∧
          (∀ u ∈ Ioo 0 Δ, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g (flow x_ref) x_ref i u) ∧
          (∃ i : Fin n, agentTriggerPred f g σ L_g (flow x_ref) x_ref i Δ)
      | none =>
          (∀ s ≥ 0, flow x_ref s ∈ sublevelSet f g x₀) ∧
          (∀ u > 0, HasDerivAt (flow x_ref)
            (-lam • (separableGrad f (flow x_ref u) + gradient g x_ref)) u) ∧
          (∀ u > 0, ∀ i : Fin n, ¬ agentTriggerPred f g σ L_g (flow x_ref) x_ref i u) :=
    fun x_ref hx ↦ by
      have heq : stepFn x_ref = Classical.choose (hstage_step x_ref hx) := dite_eq_left hx
      rw [heq]; exact Classical.choose_spec (hstage_step x_ref hx)
  let stepRec : EuclideanSpace ℝ (Fin n) × ℝ × Bool → EuclideanSpace ℝ (Fin n) × ℝ × Bool :=
    fun st ↦ if st.2.2 then
      match stepFn st.1 with
      | some (xn, Δ) => (xn, st.2.1 + Δ, true)
      | none => (st.1, st.2.1, false)
    else (st.1, st.2.1, false)
  let state : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × Bool :=
    Nat.rec (x₀, 0, true) fun _ st ↦ stepRec st
  have hstate_sub : ∀ k : ℕ, (state k).1 ∈ sublevelSet f g x₀ := by
    intro k; induction k with
    | zero => exact mem_sublevelSet_iff.mpr le_rfl
    | succ k ih =>
        change (stepRec (state k)).1 ∈ sublevelSet f g x₀
        dsimp only [stepRec]
        split_ifs with hb
        · have hsp := hstepFn (state k).1 ih
          cases ho : stepFn (state k).1 with
          | none => exact ih
          | some p => rcases p with ⟨xn, Δ⟩; rw [ho] at hsp; exact hsp.2.2.1
        · exact ih
  let t : ℕ → ℝ := fun k ↦ (state k).2.1
  let K : Option ℕ :=
    if h : ∃ k : ℕ, (state (k + 1)).2.2 = false then some (Nat.find h) else none
  have hact_iff : ∀ k : ℕ, stageActive K k ↔ (state (k + 1)).2.2 = true := fun k ↦ by
    dsimp only [K]; split_ifs with hex
    · simp only [stageActive_iff]
      constructor
      · intro hk; by_contra hne; exact Nat.find_min hex hk (Bool.eq_false_iff.mpr hne)
      · intro htrue; by_contra hle; push Not at hle
        have hfalse : ∀ m ≥ Nat.find hex, (state (m + 1)).2.2 = false := fun m hm ↦ by
          induction hm with
          | refl => exact Nat.find_spec hex
          | @step j hj ih =>
              change (stepRec (state (j + 1))).2.2 = false
              simp [stepRec, ih]
        rw [hfalse k hle] at htrue; exact Bool.false_ne_true htrue
    · push Not at hex; simp [hex k]
  have hflag_act : ∀ k : ℕ, stageActive K k → (state k).2.2 = true := fun k hk ↦ by
    rcases k with _ | j
    · rfl
    · exact (hact_iff j).mp (by
        cases hK : K with
        | none => simp
        | some K₀ => simp only [stageActive_iff, hK] at hk ⊢; omega)
  have ht_sched : ValidTriggerSchedule t K := by
    refine ⟨rfl, fun k hk ↦ ?_, fun K₀ hK k hk_ge ↦ ?_⟩
    · have h1 := hflag_act k hk
      have h2 := (hact_iff k).mp hk
      have hsp := hstepFn (state k).1 (hstate_sub k)
      change (state k).2.1 < (stepRec (state k)).2.1
      dsimp only [stepRec]; rw [ite_eq_left h1]
      cases ho : stepFn (state k).1 with
      | none =>
          exfalso; change (stepRec (state k)).2.2 = true at h2
          simp [stepRec, h1, ho] at h2
      | some p =>
          rcases p with ⟨xn, Δ⟩; rw [ho] at hsp; simp [hsp.1]
    · have hex : ∃ m : ℕ, (state (m + 1)).2.2 = false := by
        by_contra hno; dsimp only [K] at hK; rw [dite_eq_right hno] at hK; cases hK
      have hK₀_eq : Nat.find hex = K₀ := by
        dsimp only [K] at hK; rw [dite_eq_left hex] at hK; injection hK
      have hfalse : ∀ m ≥ K₀, (state (m + 1)).2.2 = false := fun m hm ↦ by
        induction hm with
        | refl => rw [← hK₀_eq]; exact Nat.find_spec hex
        | @step j hj ih =>
            change (stepRec (state (j + 1))).2.2 = false
            simp [stepRec, ih]
      induction hk_ge with
      | refl => rfl
      | @step j hj ih =>
          change (stepRec (state j)).2.1 = t K₀
          rcases Nat.eq_or_lt_of_le hj with rfl | hgt
          · have hspec : (state (K₀ + 1)).2.2 = false := hK₀_eq ▸ Nat.find_spec hex
            change (stepRec (state K₀)).2.2 = false at hspec
            by_cases hfl : (state K₀).2.2
            · dsimp only [stepRec] at hspec ⊢
              rw [ite_eq_left hfl] at hspec ⊢
              cases ho : stepFn (state K₀).1 with
              | none => simp [t]
              | some p =>
                  rcases p with ⟨xn, Δ⟩; rw [ho] at hspec; dsimp only at hspec; cases hspec
            · simp [stepRec, hfl, t]
          · have hj_ge : K₀ ≤ j - 1 := by omega
            have hj_eq : j = (j - 1) + 1 := by omega
            have hfl : (state j).2.2 = false := by rw [hj_eq]; exact hfalse (j - 1) hj_ge
            simpa [stepRec, hfl] using ih
  have hact_step : ∀ k : ℕ, stageActive K k →
      ∃ Δ > 0, t (k + 1) = t k + Δ ∧ (state (k + 1)).1 = flow (state k).1 Δ ∧
        stepFn (state k).1 = some ((state (k + 1)).1, Δ) := fun k hk ↦ by
    have h1 := hflag_act k hk
    have h2 := (hact_iff k).mp hk
    have hsp := hstepFn (state k).1 (hstate_sub k)
    cases ho : stepFn (state k).1 with
    | none =>
        exfalso; change (stepRec (state k)).2.2 = true at h2
        simp [stepRec, h1, ho] at h2
    | some p =>
        rcases p with ⟨xn, Δ⟩; rw [ho] at hsp
        have hst : state (k + 1) = (xn, t k + Δ, true) := by
          change stepRec (state k) = _; simp [stepRec, h1, ho, t]
        exact ⟨Δ, hsp.1, by simp [t, hst], by simp [hst, hsp.2.1], by simp [hst]⟩
  have hterm_step : ∀ K₀ : ℕ, K = some K₀ → stepFn (state K₀).1 = none := fun K₀ hK ↦ by
    have hex : ∃ m : ℕ, (state (m + 1)).2.2 = false := by
      by_contra hno; dsimp only [K] at hK; rw [dite_eq_right hno] at hK; cases hK
    have hK₀_eq : Nat.find hex = K₀ := by
      dsimp only [K] at hK; rw [dite_eq_left hex] at hK; injection hK
    have h1 : (state K₀).2.2 = true := by
      rcases hK₀ : K₀ with _ | j
      · rfl
      · exact (hact_iff j).mp (by simp [stageActive_iff, hK, hK₀])
    have hfalse : (state (K₀ + 1)).2.2 = false := hK₀_eq ▸ Nat.find_spec hex
    change (stepRec (state K₀)).2.2 = false at hfalse
    dsimp only [stepRec] at hfalse; rw [ite_eq_left h1] at hfalse
    cases ho : stepFn (state K₀).1 with
    | none => rfl
    | some p =>
        rcases p with ⟨xn, Δ⟩; rw [ho] at hfalse; dsimp only at hfalse; cases hfalse
  obtain ⟨L_f, hLf⟩ := exists_unconstrainedHessBound_sublevel hA x₀
  set τ := sharpUnconstrainedMIET lam σ L_f L_g
  have hτ_pos : 0 < τ := sharpUnconstrainedMIET_pos hlam hσ_pos
  have hmiet_act : ∀ k : ℕ, stageActive K k → τ ≤ t (k + 1) - t k := fun k hk ↦ by
    obtain ⟨Δ, hΔ, ht_eq, _, ho⟩ := hact_step k hk
    have hsp := hstepFn (state k).1 (hstate_sub k)
    rw [ho] at hsp
    obtain ⟨i₀, htrig_eq, htrig_ne⟩ := hsp.2.2.2.2.2.2
    have hseg := stage_segment_miet hA hlam hσ_pos hLg hΔ hLf (hflow_0 (state k).1)
      (hflow_cont (state k).1).continuousOn hsp.2.2.2.1 hsp.2.2.2.2.1 htrig_eq htrig_ne
    linarith
  have hcov : ∀ s ≥ 0, (∃ k, stageActive K k ∧ s < t (k + 1)) ∨ (∃ K₀, K = some K₀) := by
    intro s hs
    cases hK : K with
    | some K₀ => exact Or.inr ⟨K₀, rfl⟩
    | none =>
        have hk_ge : ∀ k : ℕ, (k : ℝ) * τ ≤ t k := Nat.rec (by simp [ht_sched.1]) fun k ih ↦ by
          have := hmiet_act k (by simp [hK]); push_cast; linarith
        obtain ⟨N, hN⟩ := exists_nat_gt (s / τ)
        exact Or.inl ⟨N, by simp, ((div_lt_iff₀ hτ_pos).mp hN).trans_le
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ_pos.le).trans
            (hk_ge (N + 1)))⟩
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    if s < 0 then x₀
    else if h : ∃ k : ℕ, stageActive K k ∧ s ≤ t (k + 1) then
      flow (state (Nat.find h)).1 (s - t (Nat.find h))
    else if hK : ∃ K₀ : ℕ, K = some K₀ then
      flow (state (Classical.choose hK)).1 (s - t (Classical.choose hK))
    else x₀
  have hx_0 : x 0 = x₀ := by
    have h0_nn : ¬ ((0 : ℝ) < 0) := lt_irrefl 0
    by_cases hex : ∃ k : ℕ, stageActive K k ∧ (0 : ℝ) ≤ t (k + 1)
    · have hk0 : Nat.find hex = 0 := by
        rcases hk_eq : Nat.find hex with _ | j
        · rfl
        · exfalso; refine Nat.find_min hex (m := j) (hk_eq ▸ Nat.lt_succ_self j) ⟨?_, ?_⟩
          · have hact : stageActive K (Nat.find hex) := (Nat.find_spec hex).1
            rw [hk_eq] at hact
            cases hK : K with
            | none => simp
            | some K₀ => simp only [stageActive_iff, hK] at hact ⊢; omega
          · exact validSchedule_nonneg ht_sched (j + 1)
      simp only [x, ite_eq_right h0_nn, dite_eq_left hex, hk0, ht_sched.1, sub_zero,
        hflow_0]; rfl
    · obtain ⟨K₀, hK⟩ := (hcov 0 le_rfl).resolve_left fun ⟨k, hk, hlt⟩ ↦ hex ⟨k, hk, hlt.le⟩
      have hK₀_zero : K₀ = 0 := by
        rcases hK₀_eq : K₀ with _ | j
        · rfl
        · exfalso; exact hex ⟨0, by simp [stageActive_iff, hK, hK₀_eq],
            (ht_sched.2.1 0 (by simp [stageActive_iff, hK, hK₀_eq])).le⟩
      have hexK : ∃ K', K = some K' := ⟨K₀, hK⟩
      have hch : Classical.choose hexK = 0 :=
        (Option.some.inj ((Classical.choose_spec hexK).symm.trans hK)).trans hK₀_zero
      simp only [x, ite_eq_right h0_nn, dite_eq_right hex, dite_eq_left hexK,
        hch, ht_sched.1, sub_zero, hflow_0]; rfl
  have hx_stage : ∀ k : ℕ, stageActive K k → ∀ s ∈ Icc (t k) (t (k + 1)),
      x s = flow (state k).1 (s - t k) := fun k hk s hs ↦ by
    have hs_nn : ¬ s < 0 := not_lt.mpr ((validSchedule_nonneg ht_sched k).trans hs.1)
    have hex : ∃ m : ℕ, stageActive K m ∧ s ≤ t (m + 1) := ⟨k, hk, hs.2⟩
    have hm_le : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk, hs.2⟩
    simp only [x, ite_eq_right hs_nn, dite_eq_left hex]
    rcases hm_le.eq_or_lt with heq | hlt
    · rw [heq]
    · have hact_succ : ∀ j ≤ k, stageActive K j := fun j hj ↦ by
        cases hK : K with
        | none => simp
        | some K₀ => simp only [stageActive_iff, hK] at hk ⊢; omega
      have hmono_strict : ∀ a b : ℕ, a < b → b ≤ k → t a < t b := fun a b hab hbk ↦ by
        induction hab with
        | refl => exact ht_sched.2.1 a (hact_succ a (Nat.le_of_lt_succ (by omega)))
        | @step m hm ih =>
            exact (ih (Nat.le_of_succ_le hbk)).trans
              (ht_sched.2.1 m (hact_succ m (Nat.le_of_succ_le hbk)))
      have hm1_eq : Nat.find hex + 1 = k := by
        by_contra hne
        have hlt' : Nat.find hex + 1 < k := lt_of_le_of_ne hlt hne
        linarith [hmono_strict (Nat.find hex + 1) k hlt' le_rfl, (Nat.find_spec hex).2, hs.1]
      have hs_eq : s = t k := le_antisymm (hm1_eq ▸ (Nat.find_spec hex).2) hs.1
      obtain ⟨Δ, _, ht_eq, hxn, _⟩ := hact_step (Nat.find hex) (Nat.find_spec hex).1
      rw [hm1_eq] at ht_eq
      have hsub_eq : s - t (Nat.find hex) = Δ := by linarith [hs_eq, ht_eq]
      rw [hsub_eq, ← hxn, hm1_eq, hs_eq, sub_self, hflow_0]
  have hx_tail : ∀ K₀ : ℕ, K = some K₀ → ∀ s ∈ Ici (t K₀),
      x s = flow (state K₀).1 (s - t K₀) := fun K₀ hK s hs ↦ by
    have hs_nn : ¬ s < 0 := not_lt.mpr ((validSchedule_nonneg ht_sched K₀).trans hs)
    simp only [x, ite_eq_right hs_nn]
    by_cases hex : ∃ m : ℕ, stageActive K m ∧ s ≤ t (m + 1)
    · rw [dite_eq_left hex]
      have hm_lt : Nat.find hex < K₀ := by simpa [stageActive_iff, hK] using (Nat.find_spec hex).1
      have hmono_strict : ∀ a b : ℕ, a < b → b ≤ K₀ → t a < t b := fun a b hab hbK ↦ by
        induction hab with
        | refl => exact ht_sched.2.1 a (by simp only [stageActive_iff, hK]; omega)
        | @step m hm ih =>
            exact (ih (Nat.le_of_succ_le hbK)).trans
              (ht_sched.2.1 m (by simp only [stageActive_iff, hK]; omega))
      have hm1_eq : Nat.find hex + 1 = K₀ := by
        by_contra hne
        have hlt' : Nat.find hex + 1 < K₀ := lt_of_le_of_ne hm_lt hne
        linarith [hmono_strict (Nat.find hex + 1) K₀ hlt' le_rfl, (Nat.find_spec hex).2,
          mem_Ici.mp hs]
      have hs_eq : s = t K₀ := le_antisymm (hm1_eq ▸ (Nat.find_spec hex).2) hs
      obtain ⟨Δ, _, ht_eq, hxn, _⟩ := hact_step (Nat.find hex) (Nat.find_spec hex).1
      rw [hm1_eq] at ht_eq
      have hsub_eq : s - t (Nat.find hex) = Δ := by linarith [hs_eq, ht_eq]
      rw [hsub_eq, ← hxn, hm1_eq, hs_eq, sub_self, hflow_0]
    · have hexK : ∃ K', K = some K' := ⟨K₀, hK⟩
      have hch : Classical.choose hexK = K₀ :=
        Option.some.inj ((Classical.choose_spec hexK).symm.trans hK)
      rw [dite_eq_right hex, dite_eq_left hexK, hch]
  refine ⟨x, t, K, hx_0, ?_, ht_sched, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_Ici_of_stages ht_sched (fun k hk ↦ ?_) (fun K₀ hK ↦ ?_) hcov
    · exact ((hflow_cont (state k).1).comp (continuous_id.sub continuous_const)).continuousOn.congr
        (fun s hs ↦ hx_stage k hk s hs)
    · exact ((hflow_cont (state K₀).1).comp (continuous_id.sub continuous_const)).continuousOn.congr
        (fun s hs ↦ hx_tail K₀ hK s hs)
  · intro k hk s hs
    obtain ⟨Δ, _, ht_eq, _, ho⟩ := hact_step k hk
    have hsp := hstepFn (state k).1 (hstate_sub k); rw [ho] at hsp
    have hxtk : x (t k) = (state k).1 := by
      rw [hx_stage k hk (t k) (left_mem_Icc.mpr (ht_sched.2.1 k hk).le), sub_self, hflow_0]
    rw [hxtk]
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t k) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (t k)
    have hd := HasDerivAt.scomp s
      (hsp.2.2.2.2.1 (s - t k) ⟨sub_pos.mpr hs.1, by linarith [hs.2, ht_eq]⟩) hsub
    have hev : (fun u ↦ flow (state k).1 (u - t k)) =ᶠ[nhds s] x :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
        (fun u hu ↦ (hx_stage k hk u (Ioo_subset_Icc_self hu)).symm)
    simpa [Function.comp_def, (hx_stage k hk s (Ioo_subset_Icc_self hs))] using
      hd.congr_of_eventuallyEq hev.symm
  · intro K₀ hK s hs
    have hsp := hstepFn (state K₀).1 (hstate_sub K₀); rw [hterm_step K₀ hK] at hsp
    have hxtk : x (t K₀) = (state K₀).1 := by
      rw [hx_tail K₀ hK (t K₀) le_rfl, sub_self, hflow_0]
    rw [hxtk]
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t K₀) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (t K₀)
    have hd := HasDerivAt.scomp s (hsp.2.1 (s - t K₀) (sub_pos.mpr hs)) hsub
    have hev : (fun u ↦ flow (state K₀).1 (u - t K₀)) =ᶠ[nhds s] x :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs)
        (fun u hu ↦ (hx_tail K₀ hK u (Ioi_subset_Ici_self hu)).symm)
    simpa [Function.comp_def, (hx_tail K₀ hK s (Ioi_subset_Ici_self hs))] using
      hd.congr_of_eventuallyEq hev.symm
  · intro k hk s hs i
    obtain ⟨Δ, _, ht_eq, _, ho⟩ := hact_step k hk
    have hsp := hstepFn (state k).1 (hstate_sub k); rw [ho] at hsp
    have hxtk : x (t k) = (state k).1 := by
      rw [hx_stage k hk (t k) (left_mem_Icc.mpr (ht_sched.2.1 k hk).le), sub_self, hflow_0]
    rw [hxtk, hx_stage k hk s (Ioo_subset_Icc_self hs)]
    exact hsp.2.2.2.2.2.1 (s - t k) ⟨sub_pos.mpr hs.1, by linarith [hs.2, ht_eq]⟩ i
  · intro k hk
    obtain ⟨Δ, _, ht_eq, _, ho⟩ := hact_step k hk
    have hsp := hstepFn (state k).1 (hstate_sub k); rw [ho] at hsp
    have hxtk : x (t k) = (state k).1 := by
      rw [hx_stage k hk (t k) (left_mem_Icc.mpr (ht_sched.2.1 k hk).le), sub_self, hflow_0]
    have hxtk1 : x (t (k + 1)) = flow (state k).1 Δ := by
      rw [hx_stage k hk (t (k + 1)) (right_mem_Icc.mpr (ht_sched.2.1 k hk).le), ht_eq,
        add_sub_cancel_left]
    rw [hxtk, hxtk1]; exact hsp.2.2.2.2.2.2
  · intro K₀ hK s hs i
    have hsp := hstepFn (state K₀).1 (hstate_sub K₀); rw [hterm_step K₀ hK] at hsp
    have hxtk : x (t K₀) = (state K₀).1 := by
      rw [hx_tail K₀ hK (t K₀) le_rfl, sub_self, hflow_0]
    rw [hxtk, hx_tail K₀ hK s (Ioi_subset_Ici_self hs)]
    exact hsp.2.2 (s - t K₀) (sub_pos.mpr hs) i

/-- Constructive global trajectory existence directly from `UnconstrainedAssumptions` (extracting
`L_g > 0` via `exists_lipschitz_const_sublevel`). -/
theorem exists_unconstrainedEventTriggeredTrajectory_of_assumptions {n : ℕ}
    {f : Fin n → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hA : UnconstrainedAssumptions f g xStar)
    {lam σ : ℝ} (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ (L_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) (K : Option ℕ),
      0 < L_g ∧ LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g x₀) ∧
      x 0 = x₀ ∧ IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K := by
  obtain ⟨L_g, hLg, hLg_lip⟩ := exists_lipschitz_const_sublevel hA x₀
  obtain ⟨x, t, K, hx₀, htraj⟩ :=
    exists_unconstrainedEventTriggeredTrajectory hA hlam hσ_pos hσ_lt hLg.le x₀ hLg_lip
  exact ⟨L_g, x, t, K, hLg, hLg_lip, hx₀, htraj⟩

end TrajectoryExistence

section Counterexample

/-- Unguarded minimum inter-event time expression `(1 / (lam * L_f)) * log(1 + σ * lam * L_f / L_g)`
obtained by omitting the step-size factor `lam` in the derivative bound. -/
noncomputable def paperUnconstrainedMIET (lam σ L_f L_g : ℝ) : ℝ :=
  (1 / (lam * L_f)) * Real.log (1 + σ * lam * L_f / L_g)

/-- Definitional unfolding of `paperUnconstrainedMIET`. -/
lemma paperUnconstrainedMIET_def (lam σ L_f L_g : ℝ) :
    paperUnconstrainedMIET lam σ L_f L_g =
      (1 / (lam * L_f)) * Real.log (1 + σ * lam * L_f / L_g) :=
  rfl

/-- Counterexample to the unguarded MIET formula `paperUnconstrainedMIET`: there exist a
1-dimensional strongly convex quadratic instance `(f, g, xStar)` satisfying
`UnconstrainedAssumptions`, parameters `lam = 10 > 0`, `σ = 1 / 2 ∈ (0, 1)`, `L_f = 1`,
`L_g = 1`, and an infinite-horizon unconstrained event-triggered trajectory `(x, t, none)`
satisfying `LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0))` and
`unconstrainedHessBound f (sublevelSet f g (x 0)) L_f` on which every inter-event interval
satisfies `t (k + 1) - t k < paperUnconstrainedMIET lam σ L_f L_g` (while remaining bounded
below by `sharpUnconstrainedMIET lam σ L_f L_g`). -/
theorem prop_zeno_paper_formula_counterexample :
    ∃ (f : Fin 1 → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)) (lam σ L_f L_g : ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℕ → ℝ),
      UnconstrainedAssumptions f g xStar ∧
      0 < lam ∧ 0 < σ ∧ σ < 1 ∧ 0 ≤ L_g ∧
      LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)) ∧
      unconstrainedHessBound f (sublevelSet f g (x 0)) L_f ∧
      IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t none ∧
      (∀ k : ℕ, t (k + 1) - t k < paperUnconstrainedMIET lam σ L_f L_g) ∧
      (∀ k : ℕ, sharpUnconstrainedMIET lam σ L_f L_g ≤ t (k + 1) - t k) := by
  let f : Fin 1 → ℝ → ℝ := fun _ r ↦ (1 / 2) * r ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2) * (y 0) ^ 2
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  have hf_deriv : ∀ i : Fin 1, ∀ r : ℝ, HasDerivAt (f i) r r := fun _ r ↦ by
    change HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2) r r
    simpa using ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ))
  have hf_deriv_eq : ∀ i : Fin 1, deriv (f i) = id := fun i ↦ funext fun r ↦ (hf_deriv i r).deriv
  have hg_grad : ∀ y : EuclideanSpace ℝ (Fin 1), HasGradientAt g y y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) y =
        y 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]
    rw [hdual]
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * (z 0) ^ 2) _ y
    simpa [Function.comp_def, smul_eq_mul] using
      ((hasDerivAt_pow 2 (y 0)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hg_grad_eq : gradient g = id := funext fun y ↦ (hg_grad y).gradient
  have hconv_quad : ConvexOn ℝ Set.univ (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      dsimp only
      have h0 : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : (1 / 2 : ℝ) * (a * u + b * v) ^ 2 =
          (1 / 2) * (a + b) * (a * u ^ 2 + b * v ^ 2) - (1 / 2) * (a * b * (u - v) ^ 2) := by ring
      simp only [smul_eq_mul]; rw [hid, hab]; linarith⟩
  have hA : UnconstrainedAssumptions f g xStar := by
    refine ⟨fun _ ↦ hconv_quad, ?_, fun _ ↦ ?_, ?_, fun z ↦ ⟨1, zero_lt_one, 1, ?_⟩, fun y hy ↦ ?_⟩
    · exact hconv_quad.comp_linearMap (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
    · exact ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ))
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2).const_smul (1 / 2 : ℝ))
    · rw [hg_grad_eq]; simpa using (LipschitzWith.id.lipschitzOnWith (s := Metric.ball z 1))
    · have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (by ext i; fin_cases i; exact h0)
      have hpos : 0 < (y 0) ^ 2 := sq_pos_of_ne_zero hy0
      simp only [separableCost_def, Fin.sum_univ_one, f, g, xStar, PiLp.zero_apply]
      linarith
  let τ₁ : ℝ := (1 / 10) * Real.log (3 / 2)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hτ₁_pos : 0 < τ₁ := by positivity
  have hexp_τ₁ : Real.exp (-10 * τ₁) = 2 / 3 := by
    have heq : -10 * τ₁ = -Real.log (3 / 2) := by dsimp only [τ₁]; ring
    rw [heq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ₁
  have ht_sched : ValidTriggerSchedule t none :=
    ⟨by simp [t], fun k _ ↦ by simp only [t, Nat.cast_succ]; linarith,
      fun _ hK ↦ by nomatch hK⟩
  let stageVal : ℕ → ℝ → ℝ := fun k u ↦ (1 / 3 : ℝ) ^ k * (2 * Real.exp (-10 * u) - 1)
  have hstage_end : ∀ k : ℕ, stageVal k τ₁ = stageVal (k + 1) 0 := fun k ↦ by
    simp only [stageVal, hexp_τ₁, mul_zero, Real.exp_zero, pow_succ]; ring
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦
    WithLp.toLp 2 (fun _ ↦
      if s < 0 then 1 else stageVal ⌊s / τ₁⌋₊ (s - (⌊s / τ₁⌋₊ : ℝ) * τ₁))
  have hx_stage : ∀ k : ℕ, ∀ s ∈ Icc (t k) (t (k + 1)),
      x s = WithLp.toLp 2 (fun _ ↦ stageVal k (s - t k)) := fun k s hs ↦ by
    have hs_nn : ¬ s < 0 := not_lt.mpr ((by positivity : (0 : ℝ) ≤ (k : ℝ) * τ₁).trans hs.1)
    refine congrArg (WithLp.toLp 2) (funext fun _ ↦ ?_)
    dsimp only; rw [ite_eq_right hs_nn]
    rcases hs.2.eq_or_lt with rfl | hslt
    · have hfl : ⌊t (k + 1) / τ₁⌋₊ = k + 1 := by
        rw [Nat.floor_eq_iff (by positivity)]
        simp only [t, Nat.cast_succ, mul_div_cancel_right₀ _ hτ₁_pos.ne']; constructor <;> linarith
      have hdiff : t (k + 1) - t k = τ₁ := by simp only [t, Nat.cast_succ]; ring
      rw [hfl, show t (k + 1) - ((k + 1 : ℕ) : ℝ) * τ₁ = 0 by simp [t], hdiff, hstage_end k]
    · have hfl : ⌊s / τ₁⌋₊ = k := by
        rw [Nat.floor_eq_iff (div_nonneg (not_lt.mp hs_nn) hτ₁_pos.le)]
        exact ⟨(le_div_iff₀ hτ₁_pos).mpr hs.1, (div_lt_iff₀ hτ₁_pos).mpr
          (by simpa [t, Nat.cast_succ] using hslt)⟩
      rw [hfl]
  have hxtk : ∀ k : ℕ, x (t k) = WithLp.toLp 2 (fun _ ↦ (1 / 3 : ℝ) ^ k) := fun k ↦ by
    rw [hx_stage k (t k) (left_mem_Icc.mpr (ht_sched.2.1 k trivial).le)]
    refine congrArg (WithLp.toLp 2) (funext fun _ ↦ ?_)
    simp only [stageVal, sub_self, mul_zero, Real.exp_zero]; norm_num
  have hLg_lip : LipschitzOnWith (1 : ℝ).toNNReal (gradient g) (sublevelSet f g (x 0)) := by
    rw [hg_grad_eq]; simpa using (LipschitzWith.id.lipschitzOnWith (s := sublevelSet f g (x 0)))
  have hLf : unconstrainedHessBound f (sublevelSet f g (x 0)) 1 :=
    ⟨zero_le_one, fun i y _ ↦ by rw [hf_deriv_eq i]; simp⟩
  have htraj : IsUnconstrainedEventTriggeredTrajectory f g 10 (1 / 2) 1 x t none := by
    have hcov : ∀ s ≥ 0, (∃ k, stageActive none k ∧ s < t (k + 1)) ∨
        (∃ K₀, (none : Option ℕ) = some K₀) := fun s _ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (s / τ₁)
      exact Or.inl ⟨N, trivial,
        (div_lt_iff₀ hτ₁_pos).mp (hN.trans_le (by exact_mod_cast Nat.le_succ N))⟩
    refine ⟨?_, ht_sched, ?_, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_Ici_of_stages ht_sched (fun k _ ↦ ?_) ?_ hcov
      · refine ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
          continuous_const.mul ((continuous_const.mul
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const)))).sub
            continuous_const))).continuousOn.congr (fun s hs ↦ hx_stage k s hs)
      · intro _ hK; cases hK
    · intro k _ s hs
      have hd1 : HasDerivAt (fun u ↦ stageVal k (u - t k))
          (-10 * (stageVal k (s - t k) + (1 / 3 : ℝ) ^ k)) s := by
        have h1 : HasDerivAt (fun u ↦ -10 * (u - t k)) (-10) s := by
          simpa using ((hasDerivAt_id s).sub_const (t k)).const_mul (-10 : ℝ)
        exact ((h1.exp.const_mul 2).sub_const 1).const_mul ((1 / 3 : ℝ) ^ k)
          |>.congr_deriv (by dsimp only [stageVal]; ring)
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
      have hvec : HasDerivAt (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ stageVal k (u - t k)))
          ((-10 : ℝ) • (separableGrad f (x s) + gradient g (x (t k)))) s := by
        refine (L.hasFDerivAt.comp_hasDerivAt s hd1).congr_deriv ?_
        apply PiLp.ext; intro i; fin_cases i
        dsimp only [L, PiLp.continuousLinearEquiv, ContinuousLinearEquiv.symm]
        simp [separableGrad_apply, hf_deriv_eq 0, hg_grad_eq, hxtk k,
          hx_stage k s (Ioo_subset_Icc_self hs)]
        ring
      have hev : (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ stageVal k (u - t k))) =ᶠ[nhds s] x :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
          (fun u hu ↦ (hx_stage k u (Ioo_subset_Icc_self hu)).symm)
      exact hvec.congr_of_eventuallyEq hev.symm
    · intro _ hK; cases hK
    · intro k _ s hs i
      rw [hx_stage k s (Ioo_subset_Icc_self hs), hxtk k, hf_deriv_eq i, hg_grad_eq]
      dsimp only; simp only [id_eq, one_mul]
      have h1 : 0 < s - t k := sub_pos.mpr hs.1
      have h2 : s - t k < τ₁ := by simp only [t, Nat.cast_succ] at hs; linarith [hs.2]
      have hexp_gt : 2 / 3 < Real.exp (-10 * (s - t k)) :=
        hexp_τ₁ ▸ Real.exp_lt_exp.mpr (by linarith)
      have hexp_lt : Real.exp (-10 * (s - t k)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hc_pos : (0 : ℝ) < (1 / 3) ^ k := by positivity
      have ha1 : |stageVal k (s - t k) - (1 / 3 : ℝ) ^ k| =
          (1 / 3 : ℝ) ^ k * (2 * (1 - Real.exp (-10 * (s - t k)))) := by
        rw [show stageVal k (s - t k) - (1 / 3 : ℝ) ^ k =
            -((1 / 3 : ℝ) ^ k * (2 * (1 - Real.exp (-10 * (s - t k))))) by
              dsimp only [stageVal]; ring,
          abs_neg, abs_of_pos (mul_pos hc_pos (by linarith))]
      have ha2 : |stageVal k (s - t k) + (1 / 3 : ℝ) ^ k| =
          (1 / 3 : ℝ) ^ k * (2 * Real.exp (-10 * (s - t k))) := by
        rw [show stageVal k (s - t k) + (1 / 3 : ℝ) ^ k =
          (1 / 3 : ℝ) ^ k * (2 * Real.exp (-10 * (s - t k))) by dsimp only [stageVal]; ring,
          abs_of_pos (by positivity)]
      rintro ⟨heq, _⟩; rw [ha1, ha2] at heq; nlinarith
    · intro k _
      refine ⟨(0 : Fin 1), ?_⟩
      rw [hx_stage k (t (k + 1)) (right_mem_Icc.mpr (ht_sched.2.1 k trivial).le),
        hxtk k, hf_deriv_eq 0, hg_grad_eq]
      have hdiff : t (k + 1) - t k = τ₁ := by simp [t, Nat.cast_succ]; ring
      have hc_pos : (0 : ℝ) < (1 / 3) ^ k := by positivity
      dsimp only; simp only [hdiff, id_eq, one_mul, stageVal, hexp_τ₁]
      rw [show (1 / 3 : ℝ) ^ k * (2 * (2 / 3) - 1) - (1 / 3 : ℝ) ^ k =
          -((2 / 3) * (1 / 3) ^ k) by ring,
        show (1 / 3 : ℝ) ^ k * (2 * (2 / 3) - 1) + (1 / 3 : ℝ) ^ k =
          (4 / 3) * (1 / 3) ^ k by ring,
        abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact ⟨by ring, by positivity⟩
    · intro _ hK; cases hK
  refine ⟨f, g, xStar, 10, 1 / 2, 1, 1, x, t, hA, by norm_num, by norm_num, by norm_num,
    by norm_num, hLg_lip, hLf, htraj, fun k ↦ ?_,
    fun k ↦ prop_zeno_miet hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hLg_lip hLf htraj (k := k) trivial⟩
  have hdt : t (k + 1) - t k = (1 / 10) * Real.log (3 / 2) := by
    simp only [t, Nat.cast_succ]; ring
  rw [hdt, paperUnconstrainedMIET_def]
  have hsimp : (1 / ((10 : ℝ) * 1)) * Real.log (1 + (1 / 2) * 10 * 1 / 1) =
      (1 / 10) * Real.log 6 := by norm_num
  rw [hsimp]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)

end Counterexample

end Papers.arxiv_2109_05356
