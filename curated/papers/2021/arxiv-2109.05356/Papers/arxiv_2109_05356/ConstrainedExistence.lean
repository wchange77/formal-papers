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

public import Papers.arxiv_2109_05356.Constrained
public import Papers.arxiv_2109_05356.UnconstrainedExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IsLUB
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Constrained Self-Triggered Equivalence, Unconditional Convergence, and Trajectory Existence

This module complements `Papers.arxiv_2109_05356.Constrained` with three results for the
constrained decentralized event-triggered coordination mechanism:

1. **Self-triggered implementation equivalence**: defines `constrainedAgentTriggerPred` and proves
   `remark_constrained_self_triggered_equiv` (reusing `IsFirstTriggerAfter` from
   `Papers.arxiv_2109_05356.UnconstrainedExistence`) showing that the open-stage no-trigger
   condition on `(t_curr, t_next)` together with existence of a triggering agent at `t_next` is
   equivalent to `t_next` being the infimum over all agents `i : Fin n` of their first trigger
   times on `(t_curr, t_next]`.
2. **Unconditional Zeno-freeness and convergence for arbitrary step sizes `lam > 0`**: proves
   `constrained_unconditional_miet` and `constrained_unconditional_convergence`, establishing a
   strictly positive uniform minimum inter-event time lower bound (or finite-trigger collapse
   `K = some 0` when `barL_g = 0` or `n = 0`), global anytime feasibility, and asymptotic
   convergence to `xStar` for every positive step size `lam > 0` without requiring
   `lam * constrainedHessBound f X_i < 1`, formalizing the conservativeness remark in Section V.
3. **Constructive global trajectory existence**: constructs a global constrained event-triggered
   trajectory `(x, t, K)` from any feasible initial state `x₀ ∈ Optimization.productSet X_i` by
   clamping the local derivatives outside a box containing `Optimization.productSet X_i`,
   integrating stagewise via `TauCeti.flowOfLipschitz`, proving forward invariance of
   `Optimization.productSet X_i` via `thm_invariant_part_i`, and pasting stages at first-trigger
   infima (`exists_constrainedEventTriggeredTrajectory`,
   `exists_constrainedEventTriggeredTrajectory_of_assumptions`).

## Main declarations

- `constrainedAgentTriggerPred`, `constrainedAgentTriggerPred_def`,
  `constrainedAgentTriggerPred_iff`: local decentralized triggering equality with nonzero
  projected step residual.
- `remark_constrained_self_triggered_equiv`: equivalence between constrained event-triggered stage
  termination and agent-wise minimum hitting times.
- `constrained_unconditional_miet`, `constrained_unconditional_convergence`: Zeno-freeness, uniform
  positive inter-event time lower bound, anytime feasibility, and asymptotic convergence for
  arbitrary positive step sizes `lam > 0`.
- `exists_constrainedEventTriggeredTrajectory`,
  `exists_constrainedEventTriggeredTrajectory_of_assumptions`: constructive global existence of
  constrained event-triggered trajectories from any `x₀ ∈ Optimization.productSet X_i`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.05356v1`, Section V,
``):

- Equation (15) (``, decentralized minimum hitting-time trigger):
  `constrainedAgentTriggerPred`, `remark_constrained_self_triggered_equiv`.
- Section V (``–``, well-posedness of
  constrained hybrid execution): `exists_constrainedEventTriggeredTrajectory`,
  `exists_constrainedEventTriggeredTrajectory_of_assumptions`.
- Section V remark following `` (Zeno-freeness and convergence
  without `lam < 1 / HBar`): `constrained_unconditional_miet`,
  `constrained_unconditional_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_05356

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ConstrainedSelfTriggeredEquivalence

/-- Local decentralized triggering predicate for agent `i` at time `s` relative to reference
state `x_ref`: `lam * barL_g * |x s i - x_ref i| =
σ * |constrainedAgentStep f g X_i lam x_ref i (x s i)| ≠ 0`. -/
def constrainedAgentTriggerPred {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam σ barL_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (x_ref : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) : Prop :=
  lam * barL_g * |x s i - x_ref i| =
    σ * |constrainedAgentStep f g X_i lam x_ref i (x s i)| ∧
  σ * |constrainedAgentStep f g X_i lam x_ref i (x s i)| ≠ 0

/-- Definitional unfolding of `constrainedAgentTriggerPred`. -/
lemma constrainedAgentTriggerPred_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam σ barL_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (x_ref : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    constrainedAgentTriggerPred f g X_i lam σ barL_g x x_ref i s =
      (lam * barL_g * |x s i - x_ref i| =
        σ * |constrainedAgentStep f g X_i lam x_ref i (x s i)| ∧
       σ * |constrainedAgentStep f g X_i lam x_ref i (x s i)| ≠ 0) :=
  rfl

/-- Logical equivalence unfolding `constrainedAgentTriggerPred`. -/
@[simp, grind =]
lemma constrainedAgentTriggerPred_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {lam σ barL_g : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {x_ref : EuclideanSpace ℝ (Fin n)} {i : Fin n} {s : ℝ} :
    constrainedAgentTriggerPred f g X_i lam σ barL_g x x_ref i s ↔
      lam * barL_g * |x s i - x_ref i| =
        σ * |constrainedAgentStep f g X_i lam x_ref i (x s i)| ∧
      σ * |constrainedAgentStep f g X_i lam x_ref i (x s i)| ≠ 0 :=
  Iff.rfl

/-- Self-triggered equivalence for the constrained triggering criterion: for `t_curr < t_next`,
the open-stage no-trigger condition on `(t_curr, t_next)` together with existence of a triggering
agent at `t_next` holds if and only if `(t_next : WithTop ℝ)` is the infimum over all agents
`i : Fin n` of their first trigger times on `(t_curr, t_next]`. -/
theorem remark_constrained_self_triggered_equiv {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {lam σ barL_g : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {x_ref : EuclideanSpace ℝ (Fin n)} {t_curr t_next : ℝ} (hlt : t_curr < t_next) :
    ((∀ s ∈ Ioo t_curr t_next, ∀ i : Fin n,
        ¬ constrainedAgentTriggerPred f g X_i lam σ barL_g x x_ref i s) ∧
     (∃ i : Fin n, constrainedAgentTriggerPred f g X_i lam σ barL_g x x_ref i t_next)) ↔
    ∃ t_agent : Fin n → WithTop ℝ,
      (∀ i : Fin n,
        IsFirstTriggerAfter
          (fun s ↦ s ≤ t_next ∧
            constrainedAgentTriggerPred f g X_i lam σ barL_g x x_ref i s)
          t_curr (t_agent i)) ∧
      (t_next : WithTop ℝ) = Finset.univ.inf t_agent := by
  classical
  constructor
  · rintro ⟨hno, i₀, htrig₀⟩
    let t_agent : Fin n → WithTop ℝ := fun i ↦
      if constrainedAgentTriggerPred f g X_i lam σ barL_g x x_ref i t_next then
        (t_next : WithTop ℝ)
      else ⊤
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

end ConstrainedSelfTriggeredEquivalence

section PrivateHelpers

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

private lemma validTriggerSchedule_monotone {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) : Monotone t :=
  monotone_nat_of_le_succ fun k ↦ by
    cases hK : K with
    | none => exact (ht.2.1 k (by simp [hK])).le
    | some K₀ =>
        by_cases hk : k < K₀
        · exact (ht.2.1 k (by simp [hK, hk])).le
        · have hge : K₀ ≤ k := not_lt.mp hk
          rw [ht.2.2 K₀ hK k hge, ht.2.2 K₀ hK (k + 1) (hge.trans (Nat.le_succ k))]

private lemma validTriggerSchedule_nonneg' {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) (k : ℕ) : 0 ≤ t k :=
  ht.1 ▸ validTriggerSchedule_monotone ht (Nat.zero_le k)

private lemma continuousOn_Ici_of_constrainedStages {α : Type*} [TopologicalSpace α]
    {x : ℝ → α} {t : ℕ → ℝ} {K : Option ℕ} (ht : ValidTriggerSchedule t K)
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

private lemma lipschitzOnWith_deriv_of_contDiff_two_set {φ : ℝ → ℝ} {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hφ : ContDiff ℝ 2 φ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (deriv φ) S := by
  have hd1 := ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨0, by simp⟩
  · obtain ⟨M, hM⟩ := hS_comp.bddAbove_image
      ((contDiff_succ_iff_deriv (n := 0)).mp hd1).2.2.continuous.norm.continuousOn
    exact ⟨⟨max M 0, le_max_right M 0⟩, hS_conv.lipschitzOnWith_of_nnNorm_deriv_le
      (fun r _ ↦ (hd1.differentiable one_ne_zero).differentiableAt)
      fun r hr ↦ (hM (mem_image_of_mem _ hr)).trans (le_max_left M 0)⟩

private lemma constrainedAgentStep_lipschitz {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin n) :
    ∃ C : ℝ≥0, (0 : ℝ) < C ∧
      ∀ xk, LipschitzOnWith C (constrainedAgentStep f g X_i lam xk i) (X_i i) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_deriv_of_contDiff_two_set (hX i).2.1 (hX i).2.2 (hf_c2 i)
  refine ⟨2 + lam.toNNReal * L, by positivity, fun xk ↦ ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
  simp only [constrainedAgentStep_def, Real.dist_eq, NNReal.coe_add, NNReal.coe_ofNat,
    NNReal.coe_mul, Real.coe_toNNReal lam hlam]
  set p := Optimization.metricProj (X_i i)
  set p_a := p (a - lam * (deriv (f i) a + gradient g xk i))
  set p_b := p (b - lam * (deriv (f i) b + gradient g xk i))
  have hp : |p_a - p_b| ≤ |(a - lam * (deriv (f i) a + gradient g xk i)) -
      (b - lam * (deriv (f i) b + gradient g xk i))| := by
    simpa [p_a, p_b, Real.dist_eq] using
      (Optimization.lipschitzWith_one_metricProj (X_i i)).dist_le_mul _ _
  have hd : |deriv (f i) a - deriv (f i) b| ≤ (L : ℝ) * |a - b| := by
    simpa [Real.dist_eq] using hL.dist_le_mul a ha b hb
  have harg : |(a - lam * (deriv (f i) a + gradient g xk i)) -
      (b - lam * (deriv (f i) b + gradient g xk i))| ≤ (1 + lam * (L : ℝ)) * |a - b| := by
    rw [show (a - lam * (deriv (f i) a + gradient g xk i)) -
        (b - lam * (deriv (f i) b + gradient g xk i)) =
      (a - b) - lam * (deriv (f i) a - deriv (f i) b) by ring]
    have htri := abs_sub (a - b) (lam * (deriv (f i) a - deriv (f i) b))
    rw [abs_mul, abs_of_nonneg hlam] at htri; nlinarith
  rw [show (p_a - a) - (p_b - b) = (p_a - p_b) - (a - b) by ring]
  have htri := abs_sub (p_a - p_b) (a - b); linarith

private lemma productSet_invariant_on_Icc_uncond {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_diff : ∀ i, Differentiable ℝ (f i))
    {lam a b : ℝ} (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a b)) (hxa : x a ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s) :
    ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro s hs; rw [Icc_self, mem_singleton_iff] at hs; rwa [hs]
  · let Ω := Optimization.productSet X_i
    have hne : Ω.Nonempty := Optimization.nonempty_productSet_iff.mpr fun i ↦ (hX i).1
    have hclosed : IsClosed Ω := (productSet_isCompact fun i ↦ (hX i).2.1).isClosed
    have hconv : Convex ℝ Ω := Optimization.convex_productSet fun i ↦ (hX i).2.2
    let h_obj : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ separableCost f y + inner ℝ (gradient g (x a)) y
    have hgrad_eq : ∀ y, projGradField Ω hne hclosed hconv h_obj lam y =
        constrainedStageField f g X_i lam (x a) y := fun y ↦ by
      have hgrad : HasGradientAt h_obj (separableGrad f y + gradient g (x a)) y := by
        rw [hasGradientAt_iff_hasFDerivAt, map_add]
        refine (hasGradientAt_separableCost fun i ↦
          (hf_diff i).differentiableAt).hasFDerivAt.add ?_
        have heq : (innerSL ℝ (gradient g (x a)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradient g (x a)) := by
          ext z; simp
        rw [← heq]; exact (innerSL ℝ (gradient g (x a))).hasFDerivAt
      rw [projGradField_def, constrainedStageField_def, hgrad.gradient,
        Optimization.metricProj_eq_hilbertProjection hne hclosed hconv]
    have hoo : ∀ s ∈ Ioo a b, x s ∈ Ω := fun s hs ↦ by
      have hev : ∀ᶠ a' in 𝓝[>] a,
          Metric.infDist (x s) Ω ≤ Real.exp (-(s - a')) * Metric.infDist (x a') Ω := by
        filter_upwards [Ioo_mem_nhdsGT hs.1] with a' ha'
        have hz_ode : ∀ τ ∈ Icc 0 (s - a'),
            HasDerivAt (fun r ↦ x (a' + r)) (projGradField Ω hne hclosed hconv h_obj lam
              (x (a' + τ))) τ := fun τ hτ ↦ by
          have hc := (hx_ode (a' + τ) ⟨ha'.1.trans_le (by linarith [hτ.1]),
            (by linarith [hτ.2] : a' + τ ≤ s).trans_lt hs.2⟩).scomp τ
              (by simpa using (hasDerivAt_id τ).const_add a')
          rw [one_smul] at hc; rw [hgrad_eq]; exact hc
        simpa [add_sub_cancel] using (thm_invariant_part_i hne hclosed hconv lam
          (T := s - a') hz_ode).1 (s - a') ⟨sub_nonneg.mpr ha'.2.le, le_rfl⟩
      have hx_tend : Tendsto x (𝓝[>] a) (𝓝 (x a)) :=
        (hx_cont a (left_mem_Icc.mpr hab_lt.le)).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hs.1) fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hs.2.le⟩)
      have hlim : Tendsto (fun a' ↦ Real.exp (-(s - a')) * Metric.infDist (x a') Ω)
          (𝓝[>] a) (𝓝 0) := by
        have hexp : Continuous (fun a' : ℝ ↦ Real.exp (-(s - a'))) := by fun_prop
        have hmul := ((hexp.tendsto a).mono_left nhdsWithin_le_nhds).mul
          (((Metric.continuous_infDist_pt Ω).tendsto (x a)).comp hx_tend)
        rwa [Metric.infDist_zero_of_mem hxa, mul_zero] at hmul
      exact (hclosed.mem_iff_infDist_zero hne).mpr
        (le_antisymm (ge_of_tendsto hlim hev) Metric.infDist_nonneg)
    have hxb : x b ∈ Ω := hclosed.mem_of_tendsto
      ((hx_cont b (right_mem_Icc.mpr hab_lt.le)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT hab_lt) fun u hu ↦ ⟨hu.1.le, hu.2.le⟩))
      (eventually_of_mem (Ioo_mem_nhdsLT hab_lt) hoo)
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hsa
    · exact hxa
    · rcases hs.2.eq_or_lt with rfl | hsb
      · exact hxb
      · exact hoo s ⟨hsa, hsb⟩

private lemma constrained_coord_zero_persist {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam a b : ℝ} (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_mem : ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam x_ref (x s)) s)
    (i : Fin n) {C : ℝ≥0}
    (hC_lip : LipschitzOnWith C (constrainedAgentStep f g X_i lam x_ref i) (X_i i))
    (h0 : constrainedAgentStep f g X_i lam x_ref i (x a i) = 0) :
    ∀ s ∈ Icc a b, x s i = x a i := by
  let φ : ℝ → ℝ := constrainedAgentStep f g X_i lam x_ref i
  have hx_i_cont : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont
  have hx_i_ode : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ x r i) (φ (x s i)) s := fun s hs ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hx_ode s hs)
    dsimp only [φ]
    rw [← constrainedStageField_apply f g (fun j ↦ (hX j).1) (fun j ↦ (hX j).2.1.isClosed)
      (fun j ↦ (hX j).2.2) lam x_ref (x s) i]
    exact hd
  have hφ_cont : ContinuousOn (fun s ↦ φ (x s i)) (Icc a b) :=
    hC_lip.continuousOn.comp hx_i_cont (fun s hs ↦ hx_mem s hs i)
  have hint_ab : IntervalIntegrable (fun u ↦ φ (x u i)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hφ_cont.integrableOn_Icc
  let u : ℝ → ℝ := fun r ↦ x r i - x a i
  have hu_cont : ContinuousOn u (Icc a b) := hx_i_cont.sub continuousOn_const
  have hstep := abs_sub_le_integral_of_hasDerivAt hu_cont
    (fun r hr ↦ (hx_i_ode r hr).sub_const (x a i)) hint_ab (fun r hr ↦ by
      have hlip := hC_lip.dist_le_mul (x r i) (hx_mem r (Ioo_subset_Icc_self hr) i)
        (x a i) (hx_mem a (left_mem_Icc.mpr hab) i)
      simpa [Real.dist_eq, h0, u, φ] using hlip)
  let ψ : ℝ → ℝ := fun τ ↦ |u (a + τ)|
  have hshift : ContinuousOn (fun τ : ℝ ↦ a + τ) (Icc 0 (b - a)) :=
    (continuous_const.add continuous_id).continuousOn
  have hψ_cont : ContinuousOn ψ (Icc 0 (b - a)) :=
    (hu_cont.comp hshift (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).abs
  intro s hs
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (c := 0) hψ_cont C.2
    (fun τ hτ ↦ by
      have h1 := hstep a (a + τ) le_rfl (by linarith [hτ.1]) (by linarith [hτ.2])
      simp only [u, sub_self, sub_zero] at h1
      have hc := intervalIntegral.integral_comp_add_left (fun r ↦ |x r i - x a i|) a
        (a := 0) (b := τ)
      rw [add_zero] at hc; dsimp only [ψ, u]; rw [zero_add, hc]; exact h1)
    (s - a) ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 a⟩
  simp only [ψ, u, add_sub_cancel, zero_mul, abs_nonpos_iff] at hgr; exact sub_eq_zero.mp hgr

private lemma constrained_segment_gronwall_bound {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam a b : ℝ} (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_mem : ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s)
    (i : Fin n) {C : ℝ≥0} (hC_pos : (0 : ℝ) < C)
    (hC_lip : LipschitzOnWith C (constrainedAgentStep f g X_i lam (x a) i) (X_i i))
    {σ barL_g : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hbarL_nn : 0 ≤ barL_g)
    (htrig : constrainedAgentTriggerPred f g X_i lam σ barL_g x (x a) i b) :
    0 < barL_g ∧
      (1 / (C : ℝ)) * Real.log (1 + (C : ℝ) * σ / (lam * barL_g)) ≤ b - a := by
  let φ : ℝ → ℝ := constrainedAgentStep f g X_i lam (x a) i
  let c : ℝ := C
  have hc_pos : 0 < c := hC_pos
  have hx_i_cont : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont
  have hx_i_ode : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ x r i) (φ (x s i)) s := fun s hs ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hx_ode s hs)
    dsimp only [φ]
    rw [← constrainedStageField_apply f g (fun j ↦ (hX j).1) (fun j ↦ (hX j).2.1.isClosed)
      (fun j ↦ (hX j).2.2) lam (x a) (x s) i]
    exact hd
  have hφ_cont : ContinuousOn (fun s ↦ φ (x s i)) (Icc a b) :=
    hC_lip.continuousOn.comp hx_i_cont (fun s hs ↦ hx_mem s hs i)
  have hint_ab : IntervalIntegrable (fun u ↦ φ (x u i)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hφ_cont.integrableOn_Icc
  have hφ_b_nz : φ (x b i) ≠ 0 := abs_ne_zero.mp (right_ne_zero_of_mul htrig.2)
  have hφ_a_nz : φ (x a i) ≠ 0 := fun h0 ↦ hφ_b_nz (by
    dsimp only [φ]
    rw [constrained_coord_zero_persist hX hab hx_cont hx_mem hx_ode i hC_lip h0 b
      (right_mem_Icc.mpr hab)]
    exact h0)
  have hbg := backward_gronwall_abs_bound hφ_cont hc_pos.le fun r s har hrs hsb ↦ by
    have hsub_rs : Icc r s ⊆ Icc a b := fun τ hτ ↦ ⟨har.trans hτ.1, hτ.2.trans hsb⟩
    have hftc : ∫ τ in r..s, φ (x τ i) = x s i - x r i :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs (hx_i_cont.mono hsub_rs)
        (fun τ hτ ↦ hx_i_ode τ ⟨har.trans_lt hτ.1, hτ.2.trans_le hsb⟩)
        (hint_ab.mono_set (by rwa [uIcc_of_le hab, uIcc_of_le hrs]))
    have hlip := hC_lip.dist_le_mul (x s i) (hx_mem s (hsub_rs (right_mem_Icc.mpr hrs)) i)
      (x r i) (hx_mem r (hsub_rs (left_mem_Icc.mpr hrs)) i)
    simp only [Real.dist_eq] at hlip
    calc |φ (x s i) - φ (x r i)| ≤ c * |x s i - x r i| := hlip
      _ = c * |∫ τ in r..s, φ (x τ i)| := by rw [hftc]
      _ ≤ c * ∫ τ in r..s, |φ (x τ i)| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hrs) hc_pos.le
  have hgr := hbg.2.2 b (right_mem_Icc.mpr hab)
  have hint_eq := integral_exp_mul_sub_eq_of_ne_zero hc_pos.ne' a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hx_i_cont hx_i_ode hint_ab,
    hint_eq] at hgr
  have hmul := mul_le_mul_of_nonneg_left hgr (mul_nonneg hlam.le hbarL_nn)
  rw [← mul_assoc, htrig.1] at hmul
  have hineq : σ ≤ lam * barL_g * ((Real.exp (c * (b - a)) - 1) / c) :=
    le_of_mul_le_mul_right (by
      linarith [show lam * barL_g * (|φ (x b i)| * ((Real.exp (c * (b - a)) - 1) / c)) =
        (lam * barL_g * ((Real.exp (c * (b - a)) - 1) / c)) * |φ (x b i)| by ring])
      (abs_pos.mpr hφ_b_nz)
  have hbar_pos : 0 < barL_g := hbarL_nn.lt_of_ne' fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at hineq; linarith
  refine ⟨hbar_pos, ?_⟩
  have h1 : σ / (lam * barL_g) ≤ (Real.exp (c * (b - a)) - 1) / c :=
    (div_le_iff₀' (mul_pos hlam hbar_pos)).mpr hineq
  have h2 : c * σ / (lam * barL_g) ≤ Real.exp (c * (b - a)) - 1 := by
    have := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rw [mul_div_cancel₀ _ hc_pos.ne'] at this; convert this using 1; ring
  have h3 : 1 + c * σ / (lam * barL_g) ≤ Real.exp (c * (b - a)) := by linarith
  have hlog := Real.log_le_log (by positivity) h3
  rw [Real.log_exp] at hlog
  rw [one_div, inv_mul_eq_div]; exact (div_le_iff₀' hc_pos).mpr hlog

end PrivateHelpers

section UnconditionalMIETAndConvergence

/-- Unconditional Zeno-freeness for arbitrary positive step sizes `lam > 0`: without requiring
`lam * constrainedHessBound f X_i < 1`, if `barL_g = 0` or `n = 0` then no trigger ever occurs
(`K = some 0`), and if `0 < barL_g` and `0 < n` then there exists a uniform positive minimum
inter-event time `τ > 0` lower-bounding every active stage interval `t (k + 1) - t k`. -/
theorem constrained_unconditional_miet {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam σ barL_g : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hbarL_nn : 0 ≤ barL_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K) :
    ((barL_g = 0 ∨ n = 0) → K = some 0) ∧
    (0 < barL_g → 0 < n →
      ∃ τ > 0, ∀ k, stageActive K k → τ ≤ t (k + 1) - t k) := by
  have hf_diff : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hf_c2 i).differentiable two_ne_zero
  have hfeas : ∀ k, stageActive K k →
      ∀ s ∈ Icc (t k) (t (k + 1)), x s ∈ Optimization.productSet X_i := by
    intro k; induction k with
    | zero =>
        intro hk
        exact productSet_invariant_on_Icc_uncond hX hf_diff (htraj.2.1.2.1 0 hk).le
          (htraj.1.mono fun s hs ↦ (validTriggerSchedule_nonneg' htraj.2.1 0).trans hs.1)
          (by simpa [htraj.2.1.1] using hx₀) (htraj.2.2.1 0 hk)
    | succ k ih =>
        intro hk1
        have hk : stageActive K k := by
          cases hK : K with
          | none => trivial
          | some K₀ =>
              rw [hK, stageActive_iff] at hk1
              rw [stageActive_iff]; omega
        exact productSet_invariant_on_Icc_uncond hX hf_diff (htraj.2.1.2.1 (k + 1) hk1).le
          (htraj.1.mono fun s hs ↦
            (validTriggerSchedule_nonneg' htraj.2.1 (k + 1)).trans hs.1)
          (ih hk (t (k + 1)) (right_mem_Icc.mpr (htraj.2.1.2.1 k hk).le))
          (htraj.2.2.1 (k + 1) hk1)
  choose C hC_pos hC_lip using fun i ↦ constrainedAgentStep_lipschitz (g := g) hX hf_c2 hlam.le i
  have hstage : ∀ k, stageActive K k → ∃ i : Fin n,
      0 < barL_g ∧
      (1 / (C i : ℝ)) * Real.log (1 + (C i : ℝ) * σ / (lam * barL_g)) ≤ t (k + 1) - t k := by
    intro k hk
    obtain ⟨i, htrig_eq, htrig_nz⟩ := htraj.2.2.2.2.2.1 k hk
    obtain ⟨hbar, hlb⟩ := constrained_segment_gronwall_bound hX (htraj.2.1.2.1 k hk).le
      (htraj.1.mono fun s hs ↦ (validTriggerSchedule_nonneg' htraj.2.1 k).trans hs.1)
      (hfeas k hk) (htraj.2.2.1 k hk) i (hC_pos i) (hC_lip i (x (t k)))
      hlam hσ hbarL_nn ⟨htrig_eq, htrig_nz⟩
    exact ⟨i, hbar, hlb⟩
  refine ⟨fun hor ↦ ?_, fun hbar_pos hn_pos ↦ ?_⟩
  · cases hK : K with
    | none =>
        obtain ⟨i, hbar, _⟩ := hstage 0 (by rw [hK]; trivial)
        rcases hor with hbar0 | hn0
        · linarith
        · subst hn0; exact Fin.elim0 i
    | some K₀ =>
        rcases Nat.eq_zero_or_pos K₀ with rfl | hpos
        · rfl
        · obtain ⟨i, hbar, _⟩ := hstage 0 (by rw [hK, stageActive_iff]; exact hpos)
          rcases hor with hbar0 | hn0
          · linarith
          · subst hn0; exact Fin.elim0 i
  · let τ_i : Fin n → ℝ := fun i ↦
      (1 / (C i : ℝ)) * Real.log (1 + (C i : ℝ) * σ / (lam * barL_g))
    have hτ_pos : ∀ i : Fin n, 0 < τ_i i := fun i ↦
      mul_pos (one_div_pos.mpr (hC_pos i))
        (Real.log_pos (lt_add_of_pos_right 1
          (div_pos (mul_pos (hC_pos i) hσ) (mul_pos hlam hbar_pos))))
    let τ := Finset.univ.inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ τ_i
    refine ⟨τ, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hτ_pos i, fun k hk ↦ ?_⟩
    obtain ⟨i, _, hlb⟩ := hstage k hk
    exact (Finset.inf'_le τ_i (Finset.mem_univ i)).trans hlb

/-- Unconditional anytime feasibility and asymptotic convergence `x(t) → xStar` for arbitrary
positive step sizes `lam > 0`, without requiring `lam * constrainedHessBound f X_i < 1`. -/
theorem constrained_unconditional_convergence {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam_pos : 0 < lam) (hσ : 0 < σ ∧ σ < 1)
    (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K) :
    (∀ s ≥ 0, x s ∈ Optimization.productSet X_i) ∧ Tendsto x atTop (nhds xStar) := by
  obtain ⟨hcol, hm⟩ := constrained_unconditional_miet hass.2.2.1 hass.2.2.2.2.2.1
    hlam_pos hσ.1 hbarL_nn hx₀ htraj
  have hcov : (∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop := by
    rcases hbarL_nn.eq_or_lt with hbar0 | hbar_pos
    · exact Or.inl ⟨0, hcol (Or.inl hbar0.symm)⟩
    · rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · exact Or.inl ⟨0, hcol (Or.inr hn0)⟩
      · cases hK : K with
        | some K₀ => exact Or.inl ⟨K₀, rfl⟩
        | none =>
            right
            obtain ⟨τ, hτ_pos, hτ_lb⟩ := hm hbar_pos hn_pos
            refine tendsto_atTop_mono (fun k ↦ ?_)
              (tendsto_natCast_atTop_atTop.atTop_mul_const hτ_pos)
            induction k with
            | zero => simp [htraj.2.1.1]
            | succ k ih =>
                have hstep := hτ_lb k (by rw [hK]; trivial); push_cast; linarith
  exact constrained_convergence_of_cover hass hbarL_nn hbarL_lip hlam_pos hσ hx₀ htraj hcov

end UnconditionalMIETAndConvergence

section ConstrainedTrajectoryExistence

private lemma exists_clamped_constrained_flow {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ flow : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ x_ref, flow x_ref 0 = x_ref) ∧
      (∀ x_ref, Continuous (flow x_ref)) ∧
      (∀ x_ref ∈ Optimization.productSet X_i, ∀ s ≥ 0,
        flow x_ref s ∈ Optimization.productSet X_i) ∧
      (∀ x_ref ∈ Optimization.productSet X_i, ∀ s ≥ 0,
        HasDerivAt (flow x_ref) (constrainedStageField f g X_i lam x_ref (flow x_ref s)) s) := by
  classical
  have hne : (Optimization.productSet X_i).Nonempty :=
    Optimization.nonempty_productSet_iff.mpr fun i ↦ (hX i).1
  have hclosed : IsClosed (Optimization.productSet X_i) :=
    (productSet_isCompact fun i ↦ (hX i).2.1).isClosed
  have hconv : Convex ℝ (Optimization.productSet X_i) :=
    Optimization.convex_productSet fun i ↦ (hX i).2.2
  obtain ⟨R, hR⟩ := (productSet_isCompact fun i ↦ (hX i).2.1).isBounded.subset_closedBall 0
  set M : ℝ := max R 0
  have hM_nn : 0 ≤ M := le_max_right R 0
  have hbox_coord : ∀ y ∈ Optimization.productSet X_i, ∀ i : Fin n, |y i| ≤ M := fun y hy i ↦
    (PiLp.norm_apply_le y i).trans ((by simpa [dist_eq_norm] using hR hy : ‖y‖ ≤ R).trans
      (le_max_left R 0))
  have hC_ex : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧
      LipschitzOnWith (Real.toNNReal C) (deriv (f i)) (Icc (-M) M) := fun i ↦ by
    obtain ⟨L, hL⟩ := lipschitzOnWith_deriv_of_contDiff_two_set
      (isCompact_Icc (a := -M) (b := M)) (convex_Icc (-M) M) (hf_c2 i)
    exact ⟨L, L.2, by simpa using hL⟩
  choose C hC_nn hC_lip using hC_ex
  let f_clamped : Fin n → ℝ → ℝ := fun i r ↦ ∫ s in (0 : ℝ)..r, deriv (f i) (clampReal M s)
  have hf_clamped_deriv : ∀ i r, HasDerivAt (f_clamped i) (deriv (f i) (clampReal M r)) r :=
    fun i r ↦ by
      have hd_cont : Continuous (fun s ↦ deriv (f i) (clampReal M s)) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp (hf_c2 i)).2.2.continuous.comp
          (continuous_const.max (continuous_const.min continuous_id))
      exact intervalIntegral.integral_hasDerivAt_right (hd_cont.intervalIntegrable 0 r)
        hd_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hd_cont.continuousAt
  let v_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ deriv (f i) (clampReal M (y i)))
  have hv_f_eq : ∀ y ∈ Optimization.productSet X_i, v_f y = separableGrad f y := fun y hy ↦ by
    ext i; simp [v_f, clampReal_eq_self (hbox_coord y hy i), separableGrad_apply]
  let L_vf : ℝ := ∑ i : Fin n, C i
  have hL_vf_nn : 0 ≤ L_vf := Finset.sum_nonneg fun i _ ↦ hC_nn i
  have hv_f_lip : LipschitzWith (Real.toNNReal L_vf) v_f :=
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [Real.coe_toNNReal L_vf hL_vf_nn, dist_eq_norm, dist_eq_norm]
      refine (norm_euclid_le_sum (v_f y - v_f z)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (hC_lip i).dist_le_mul _ (clampReal_mem_Icc hM_nn (y i)) _
        (clampReal_mem_Icc hM_nn (z i))
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (C i) (hC_nn i)] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left
        ((abs_clampReal_sub_le M (y i) (z i)).trans (PiLp.norm_apply_le (y - z) i)) (hC_nn i))
  let h_clamped : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x_ref y ↦ separableCost f_clamped y + inner ℝ (gradient g x_ref) y
  have hh_clamped_grad : ∀ x_ref y, HasGradientAt (h_clamped x_ref) (v_f y + gradient g x_ref) y :=
    fun x_ref y ↦ by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      have h1 : HasGradientAt (separableCost f_clamped) (v_f y) y := by
        have h := hasGradientAt_separableCost (f := f_clamped) (x := y)
          fun i ↦ (hf_clamped_deriv i (y i)).differentiableAt
        have hv : separableGrad f_clamped y = v_f y := by
          ext i; simp [separableGrad_apply, v_f, (hf_clamped_deriv i (y i)).deriv]
        rwa [hv] at h
      have heq : (innerSL ℝ (gradient g x_ref) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradient g x_ref) := by
        ext z; simp
      exact h1.hasFDerivAt.add (by rw [← heq]; exact (innerSL ℝ (gradient g x_ref)).hasFDerivAt)
  let field : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x_ref y ↦
      projGradField (Optimization.productSet X_i) hne hclosed hconv (h_clamped x_ref) lam y
  have hfield_lip : ∀ x_ref,
      LipschitzWith (2 + lam.toNNReal * Real.toNNReal L_vf) (field x_ref) := fun x_ref ↦ by
    refine lipschitzWith_projGradField hne hclosed hconv hlam.le ?_
    have hgrad_eq : gradient (h_clamped x_ref) = fun y ↦ v_f y + gradient g x_ref :=
      funext fun y ↦ (hh_clamped_grad x_ref y).gradient
    rw [hgrad_eq]
    exact LipschitzWith.of_dist_le_mul fun y z ↦ by
      simpa [dist_eq_norm] using hv_f_lip.dist_le_mul y z
  have hfield_box : ∀ x_ref, ∀ y ∈ Optimization.productSet X_i,
      field x_ref y = constrainedStageField f g X_i lam x_ref y := fun x_ref y hy ↦ by
    dsimp only [field]
    rw [projGradField_def, constrainedStageField_def, (hh_clamped_grad x_ref y).gradient,
      hv_f_eq y hy, Optimization.metricProj_eq_hilbertProjection hne hclosed hconv]
  let flow : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x_ref s ↦ TauCeti.flowOfLipschitz (field x_ref) (hfield_lip x_ref) s x_ref
  have hflow_0 : ∀ x_ref, flow x_ref 0 = x_ref := fun x_ref ↦
    congr_fun (TauCeti.flowOfLipschitz (field x_ref) (hfield_lip x_ref)).map_zero x_ref
  have hflow_box : ∀ x_ref ∈ Optimization.productSet X_i,
      ∀ s ≥ 0, flow x_ref s ∈ Optimization.productSet X_i :=
    fun x_ref hx_ref s hs ↦
      (thm_invariant_part_i hne hclosed hconv lam (T := s)
        (fun τ _ ↦ TauCeti.hasDerivAt_flowOfLipschitz (hfield_lip x_ref) x_ref τ)).2
        (by simpa [flow, hflow_0] using hx_ref) s ⟨hs, le_rfl⟩
  refine ⟨flow, hflow_0,
    fun x_ref ↦ (TauCeti.isIntegralCurve_flowOfLipschitz (hfield_lip x_ref) x_ref).continuous,
    hflow_box, fun x_ref hx_ref s hs ↦ ?_⟩
  rw [← hfield_box x_ref (flow x_ref s) (hflow_box x_ref hx_ref s hs)]
  exact TauCeti.hasDerivAt_flowOfLipschitz (hfield_lip x_ref) x_ref s

private lemma exists_constrained_stage_step {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam σ barL_g : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    {flow : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hflow_0 : ∀ x_ref, flow x_ref 0 = x_ref)
    (hflow_cont : ∀ x_ref, Continuous (flow x_ref))
    (hflow_box : ∀ x_ref ∈ Optimization.productSet X_i,
      ∀ s ≥ 0, flow x_ref s ∈ Optimization.productSet X_i)
    (hflow_deriv : ∀ x_ref ∈ Optimization.productSet X_i, ∀ s ≥ 0,
      HasDerivAt (flow x_ref) (constrainedStageField f g X_i lam x_ref (flow x_ref s)) s)
    (x_ref : EuclideanSpace ℝ (Fin n)) (hx_ref : x_ref ∈ Optimization.productSet X_i) :
    ∃ o : Option (EuclideanSpace ℝ (Fin n) × ℝ),
      match o with
      | some (xn, Δ) =>
          0 < Δ ∧ xn = flow x_ref Δ ∧ xn ∈ Optimization.productSet X_i ∧
          (∀ s ∈ Icc 0 Δ, flow x_ref s ∈ Optimization.productSet X_i) ∧
          (∀ u ∈ Ioo 0 Δ, HasDerivAt (flow x_ref)
            (constrainedStageField f g X_i lam x_ref (flow x_ref u)) u) ∧
          (∀ u ∈ Ioo 0 Δ, ∀ i : Fin n,
            ¬ constrainedAgentTriggerPred f g X_i lam σ barL_g (flow x_ref) x_ref i u) ∧
          (∃ i : Fin n,
            constrainedAgentTriggerPred f g X_i lam σ barL_g (flow x_ref) x_ref i Δ)
      | none =>
          (∀ s ≥ 0, flow x_ref s ∈ Optimization.productSet X_i) ∧
          (∀ u > 0, HasDerivAt (flow x_ref)
            (constrainedStageField f g X_i lam x_ref (flow x_ref u)) u) ∧
          (∀ u > 0, ∀ i : Fin n,
            ¬ constrainedAgentTriggerPred f g X_i lam σ barL_g (flow x_ref) x_ref i u) := by
  classical
  choose C_step _ hC_step_lip using
    fun i ↦ constrainedAgentStep_lipschitz (g := g) hX hf_c2 hlam.le i
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := flow x_ref
  have hγ0 : γ 0 = x_ref := hflow_0 x_ref
  let trigSet : Set ℝ :=
    {s : ℝ | 0 < s ∧ ∃ i : Fin n, constrainedAgentTriggerPred f g X_i lam σ barL_g γ x_ref i s}
  by_cases hne_trig : trigSet.Nonempty
  · have hbdd : BddBelow trigSet := ⟨0, fun _ h ↦ h.1.le⟩
    set Δ := sInf trigSet
    have hΔ_nn : 0 ≤ Δ := le_csInf hne_trig fun _ h ↦ h.1.le
    obtain ⟨seq, _, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sInf hne_trig hbdd
    choose i_seq hi_seq using fun m : ℕ ↦ (hseq_mem m).2
    obtain ⟨i₁, hi₁_inf⟩ := Finite.exists_infinite_fiber i_seq
    have hi₁_set : (Set.ofPred (fun m ↦ i_seq m = i₁)).Infinite :=
      Set.infinite_coe_iff.mp hi₁_inf
    let φ : ℕ → ℕ := Nat.nth (fun m ↦ i_seq m = i₁)
    have hφ_mono : StrictMono φ := Nat.nth_strictMono hi₁_set
    have hφ_eq : ∀ m, i_seq (φ m) = i₁ := fun m ↦ Nat.nth_mem_of_infinite hi₁_set m
    let s' : ℕ → ℝ := fun m ↦ seq (φ m)
    have hs'_lim : Tendsto s' atTop (nhds Δ) := hseq_lim.comp hφ_mono.tendsto_atTop
    have hs'_ge : ∀ m, Δ ≤ s' m := fun m ↦ csInf_le hbdd (hseq_mem (φ m))
    have hs'_trig : ∀ m, constrainedAgentTriggerPred f g X_i lam σ barL_g γ x_ref i₁ (s' m) :=
      fun m ↦ by simpa [s', hφ_eq m] using hi_seq (φ m)
    have hstep_cont : Continuous (constrainedAgentStep f g X_i lam x_ref i₁) := by
      have hd1 := ((contDiff_succ_iff_deriv (n := 1)).mp (hf_c2 i₁)).2.2.continuous
      exact ((Optimization.continuous_metricProj (X_i i₁)).comp
        (continuous_id.sub (continuous_const.mul (hd1.add continuous_const)))).sub continuous_id
    have hlim_eq : lam * barL_g * |γ Δ i₁ - x_ref i₁| =
        σ * |constrainedAgentStep f g X_i lam x_ref i₁ (γ Δ i₁)| := by
      have h_lhs : Tendsto (fun m ↦ lam * barL_g * |γ (s' m) i₁ - x_ref i₁|) atTop
          (nhds (lam * barL_g * |γ Δ i₁ - x_ref i₁|)) :=
        (continuous_const.mul ((PiLp.continuous_apply 2 _ i₁).comp (hflow_cont x_ref)
          |>.sub continuous_const).abs).continuousAt.tendsto.comp hs'_lim
      have h_rhs : Tendsto
          (fun m ↦ σ * |constrainedAgentStep f g X_i lam x_ref i₁ (γ (s' m) i₁)|) atTop
          (nhds (σ * |constrainedAgentStep f g X_i lam x_ref i₁ (γ Δ i₁)|)) :=
        (continuous_const.mul (hstep_cont.comp
          ((PiLp.continuous_apply 2 _ i₁).comp (hflow_cont x_ref))).abs).continuousAt.tendsto.comp
          hs'_lim
      exact tendsto_nhds_unique (h_lhs.congr fun m ↦ (hs'_trig m).1) h_rhs
    have hs0_pos : 0 < s' 0 := (hseq_mem (φ 0)).1
    have hΔ_pos : 0 < Δ := by
      refine lt_of_le_of_ne hΔ_nn fun h0 ↦ ?_
      have hΔ0 : Δ = 0 := h0.symm
      have hres0 : constrainedAgentStep f g X_i lam x_ref i₁ (x_ref i₁) ≠ 0 := fun hres ↦ by
        have hpers := constrained_coord_zero_persist hX hs0_pos.le
          (hflow_cont x_ref).continuousOn (fun s hs ↦ hflow_box x_ref hx_ref s hs.1)
          (fun s hs ↦ hflow_deriv x_ref hx_ref s hs.1.le) i₁ (hC_step_lip i₁ x_ref)
          (by dsimp only [γ]; rw [hflow_0]; exact hres) (s' 0) ⟨hs0_pos.le, le_rfl⟩
        rw [hflow_0] at hpers
        exact (hs'_trig 0).2 (by dsimp only [γ]; rw [hpers, hres, abs_zero, mul_zero])
      rw [hΔ0, hγ0, sub_self, abs_zero, mul_zero] at hlim_eq
      exact (mul_pos hσ (abs_pos.mpr hres0)).ne' hlim_eq.symm
    have hno_Δ : ∀ u ∈ Ioo 0 Δ, ∀ i : Fin n,
        ¬ constrainedAgentTriggerPred f g X_i lam σ barL_g γ x_ref i u :=
      fun u hu i ht ↦ not_lt_of_ge (csInf_le hbdd ⟨hu.1, i, ht⟩) hu.2
    have hres_Δ : constrainedAgentTriggerPred f g X_i lam σ barL_g γ x_ref i₁ Δ := by
      refine ⟨hlim_eq, mul_ne_zero hσ.ne' (abs_ne_zero.mpr fun h0 ↦ ?_)⟩
      have hpers := constrained_coord_zero_persist hX (hs'_ge 0)
        (hflow_cont x_ref).continuousOn
        (fun s hs ↦ hflow_box x_ref hx_ref s (hΔ_pos.le.trans hs.1))
        (fun s hs ↦ hflow_deriv x_ref hx_ref s (hΔ_pos.le.trans hs.1.le)) i₁
        (hC_step_lip i₁ x_ref) h0 (s' 0) ⟨hs'_ge 0, le_rfl⟩
      exact (hs'_trig 0).2 (by dsimp only [γ]; rw [hpers, h0, abs_zero, mul_zero])
    exact ⟨some (γ Δ, Δ), hΔ_pos, rfl, hflow_box x_ref hx_ref Δ hΔ_pos.le,
      fun s hs ↦ hflow_box x_ref hx_ref s hs.1,
      fun u hu ↦ hflow_deriv x_ref hx_ref u hu.1.le, hno_Δ, ⟨i₁, hres_Δ⟩⟩
  · exact ⟨none, hflow_box x_ref hx_ref,
      fun u hu ↦ hflow_deriv x_ref hx_ref u hu.le,
      fun u hu i ht ↦ hne_trig ⟨u, hu, i, ht⟩⟩

private lemma stage_step_miet_bound {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam σ barL_g : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hbarL_nn : 0 ≤ barL_g)
    {flow : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hflow_0 : ∀ x_ref, flow x_ref 0 = x_ref)
    (hflow_cont : ∀ x_ref, Continuous (flow x_ref))
    (x_ref : EuclideanSpace ℝ (Fin n)) (i : Fin n) {C : ℝ≥0} (hC_pos : (0 : ℝ) < C)
    (hC_lip : LipschitzOnWith C (constrainedAgentStep f g X_i lam x_ref i) (X_i i))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hbox : ∀ s ∈ Icc 0 Δ, flow x_ref s ∈ Optimization.productSet X_i)
    (hderiv : ∀ u ∈ Ioo 0 Δ, HasDerivAt (flow x_ref)
      (constrainedStageField f g X_i lam x_ref (flow x_ref u)) u)
    (htrig : constrainedAgentTriggerPred f g X_i lam σ barL_g (flow x_ref) x_ref i Δ) :
    0 < barL_g ∧
      (1 / (C : ℝ)) * Real.log (1 + (C : ℝ) * σ / (lam * barL_g)) ≤ Δ := by
  simpa [hflow_0] using constrained_segment_gronwall_bound hX hΔ.le
    (hflow_cont x_ref).continuousOn hbox
    (by simpa [hflow_0] using hderiv) i hC_pos
    (by simpa [hflow_0] using hC_lip) hlam hσ hbarL_nn
    (by simpa [hflow_0] using htrig)

/-- Constructive global trajectory existence: for any `C^2` local costs `f`, arbitrary coupling
cost `g`, nonempty compact convex local constraint sets `X_i`, positive step size `lam > 0`,
trigger threshold `σ > 0`, Lipschitz parameter `barL_g ≥ 0`, and feasible initial state
`x₀ ∈ Optimization.productSet X_i`, there exists a global constrained event-triggered trajectory
`(x, t, K)` starting at `x 0 = x₀`. -/
theorem exists_constrainedEventTriggeredTrajectory {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam σ barL_g : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hbarL_nn : 0 ≤ barL_g)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ Optimization.productSet X_i) :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) (K : Option ℕ),
      x 0 = x₀ ∧ IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K := by
  classical
  obtain ⟨flow, hflow_0, hflow_cont, hflow_box, hflow_deriv⟩ :=
    exists_clamped_constrained_flow hf_c2 hX hlam
  choose C_step hC_step_pos hC_step_lip using
    fun i ↦ constrainedAgentStep_lipschitz (g := g) hX hf_c2 hlam.le i
  have hstage_step := fun x_ref hx_ref ↦
    exists_constrained_stage_step (barL_g := barL_g) hf_c2 hX hlam hσ
      hflow_0 hflow_cont hflow_box hflow_deriv x_ref hx_ref
  let stepFn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun x_ref ↦
      if h : x_ref ∈ Optimization.productSet X_i then Classical.choose (hstage_step x_ref h)
      else none
  have hstepFn : ∀ x_ref (hx : x_ref ∈ Optimization.productSet X_i),
      match stepFn x_ref with
      | some (xn, Δ) =>
          0 < Δ ∧ xn = flow x_ref Δ ∧ xn ∈ Optimization.productSet X_i ∧
          (∀ s ∈ Icc 0 Δ, flow x_ref s ∈ Optimization.productSet X_i) ∧
          (∀ u ∈ Ioo 0 Δ, HasDerivAt (flow x_ref)
            (constrainedStageField f g X_i lam x_ref (flow x_ref u)) u) ∧
          (∀ u ∈ Ioo 0 Δ, ∀ i : Fin n,
            ¬ constrainedAgentTriggerPred f g X_i lam σ barL_g (flow x_ref) x_ref i u) ∧
          (∃ i : Fin n,
            constrainedAgentTriggerPred f g X_i lam σ barL_g (flow x_ref) x_ref i Δ)
      | none =>
          (∀ s ≥ 0, flow x_ref s ∈ Optimization.productSet X_i) ∧
          (∀ u > 0, HasDerivAt (flow x_ref)
            (constrainedStageField f g X_i lam x_ref (flow x_ref u)) u) ∧
          (∀ u > 0, ∀ i : Fin n,
            ¬ constrainedAgentTriggerPred f g X_i lam σ barL_g (flow x_ref) x_ref i u) :=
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
  have hstate_box : ∀ k : ℕ, (state k).1 ∈ Optimization.productSet X_i := by
    intro k; induction k with
    | zero => exact hx₀
    | succ k ih =>
        change (stepRec (state k)).1 ∈ Optimization.productSet X_i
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
      · intro hk; by_contra hne_b; exact Nat.find_min hex hk (Bool.eq_false_iff.mpr hne_b)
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
        | some K₀ =>
            rw [hK, stageActive_iff] at hk
            rw [stageActive_iff]; omega)
  have ht_sched : ValidTriggerSchedule t K := by
    refine ⟨rfl, fun k hk ↦ ?_, fun K₀ hK k hk_ge ↦ ?_⟩
    · have h1 := hflag_act k hk
      have h2 := (hact_iff k).mp hk
      have hsp := hstepFn (state k).1 (hstate_box k)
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
              | some p => rcases p with ⟨xn, Δ⟩; rw [ho] at hspec; cases hspec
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
    have hsp := hstepFn (state k).1 (hstate_box k)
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
    | some p => rcases p with ⟨xn, Δ⟩; rw [ho] at hfalse; cases hfalse
  have hcov : ∀ s ≥ 0, (∃ k, stageActive K k ∧ s < t (k + 1)) ∨ (∃ K₀, K = some K₀) := by
    intro s _
    cases hK : K with
    | some K₀ => exact Or.inr ⟨K₀, rfl⟩
    | none =>
        rcases eq_or_ne barL_g 0 with rfl | hbar_ne
        · obtain ⟨Δ, hΔ, _, _, ho⟩ := hact_step 0 (by rw [hK]; trivial)
          have hsp := hstepFn (state 0).1 (hstate_box 0); rw [ho] at hsp
          obtain ⟨i, htrig⟩ := hsp.2.2.2.2.2.2
          have := (stage_step_miet_bound hX hlam hσ le_rfl hflow_0 hflow_cont
            (state 0).1 i (hC_step_pos i) (hC_step_lip i (state 0).1)
            hΔ hsp.2.2.2.1 hsp.2.2.2.2.1 htrig).1
          linarith
        · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · obtain ⟨Δ, _, _, _, ho⟩ := hact_step 0 (by rw [hK]; trivial)
            have hsp := hstepFn (state 0).1 (hstate_box 0); rw [ho] at hsp
            obtain ⟨i, _⟩ := hsp.2.2.2.2.2.2
            exact Fin.elim0 i
          · have hbar_pos : 0 < barL_g := hbarL_nn.lt_of_ne' hbar_ne
            let τ_i : Fin n → ℝ := fun i ↦
              (1 / (C_step i : ℝ)) * Real.log (1 + (C_step i : ℝ) * σ / (lam * barL_g))
            have hτ_pos_i : ∀ i : Fin n, 0 < τ_i i := fun i ↦
              mul_pos (one_div_pos.mpr (hC_step_pos i))
                (Real.log_pos (lt_add_of_pos_right 1
                  (div_pos (mul_pos (hC_step_pos i) hσ) (mul_pos hlam hbar_pos))))
            let τ := Finset.univ.inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ τ_i
            have hτ_pos : 0 < τ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hτ_pos_i i
            have hk_ge : ∀ k : ℕ, (k : ℝ) * τ ≤ t k := Nat.rec (by simp [ht_sched.1]) fun k ih ↦ by
              obtain ⟨Δ, hΔ, ht_eq, _, ho⟩ := hact_step k (by rw [hK]; trivial)
              have hsp := hstepFn (state k).1 (hstate_box k); rw [ho] at hsp
              obtain ⟨i, htrig⟩ := hsp.2.2.2.2.2.2
              have hlb := (stage_step_miet_bound hX hlam hσ hbarL_nn hflow_0 hflow_cont
                (state k).1 i (hC_step_pos i) (hC_step_lip i (state k).1)
                hΔ hsp.2.2.2.1 hsp.2.2.2.2.1 htrig).2
              have hτ_le : τ ≤ Δ := (Finset.inf'_le τ_i (Finset.mem_univ i)).trans hlb
              push_cast; linarith
            obtain ⟨N, hN⟩ := exists_nat_gt (s / τ)
            exact Or.inl ⟨N, trivial, ((div_lt_iff₀ hτ_pos).mp hN).trans_le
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
        · exfalso
          refine Nat.find_min hex (m := j) (by rw [hk_eq]; exact Nat.lt_succ_self j) ⟨?_, ?_⟩
          · have hact : stageActive K (j + 1) := by
              have h := (Nat.find_spec hex).1; rwa [hk_eq] at h
            cases hK : K with
            | none => simp
            | some K₀ =>
                rw [hK, stageActive_iff] at hact
                rw [stageActive_iff]; omega
          · exact validTriggerSchedule_nonneg' ht_sched (j + 1)
      simp only [x, ite_eq_right h0_nn, dite_eq_left hex, hk0, ht_sched.1, sub_zero,
        hflow_0]; rfl
    · obtain ⟨K₀, hK⟩ := (hcov 0 le_rfl).resolve_left fun ⟨k, hk, hlt⟩ ↦ hex ⟨k, hk, hlt.le⟩
      have hK₀_zero : K₀ = 0 := by
        rcases hK₀_eq : K₀ with _ | j
        · rfl
        · exfalso; exact hex ⟨0, by simp [stageActive_iff, hK, hK₀_eq],
            (ht_sched.2.1 0 (by simp [stageActive_iff, hK, hK₀_eq])).le⟩
      have hexK : ∃ K', K = some K' := ⟨K₀, hK⟩
      have hch : Classical.choose hexK = 0 := by
        have h := Option.some.inj ((Classical.choose_spec hexK).symm.trans hK)
        rwa [hK₀_zero] at h
      simp only [x, ite_eq_right h0_nn, dite_eq_right hex, dite_eq_left hexK,
        hch, ht_sched.1, sub_zero, hflow_0]; rfl
  have hx_stage : ∀ k : ℕ, stageActive K k → ∀ s ∈ Icc (t k) (t (k + 1)),
      x s = flow (state k).1 (s - t k) := fun k hk s hs ↦ by
    have hs_nn : ¬ s < 0 := not_lt.mpr ((validTriggerSchedule_nonneg' ht_sched k).trans hs.1)
    have hex : ∃ m : ℕ, stageActive K m ∧ s ≤ t (m + 1) := ⟨k, hk, hs.2⟩
    have hm_le : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk, hs.2⟩
    simp only [x, ite_eq_right hs_nn, dite_eq_left hex]
    rcases hm_le.eq_or_lt with heq | hlt
    · rw [heq]
    · have hact_succ : ∀ j ≤ k, stageActive K j := fun j hj ↦ by
        cases hK : K with
        | none => simp
        | some K₀ =>
            rw [hK, stageActive_iff] at hk
            rw [stageActive_iff]; omega
      have hmono_strict : ∀ a b : ℕ, a < b → b ≤ k → t a < t b := fun a b hab hbk ↦ by
        induction hab with
        | refl => exact ht_sched.2.1 a (hact_succ a (Nat.le_of_lt_succ (by omega)))
        | @step m hm ih =>
            exact (ih (Nat.le_of_succ_le hbk)).trans
              (ht_sched.2.1 m (hact_succ m (Nat.le_of_succ_le hbk)))
      have hm1_eq : Nat.find hex + 1 = k := by
        by_contra hne_m
        have hlt' : Nat.find hex + 1 < k := lt_of_le_of_ne hlt hne_m
        linarith [hmono_strict (Nat.find hex + 1) k hlt' le_rfl, (Nat.find_spec hex).2, hs.1]
      have hs_eq : s = t k := le_antisymm (hm1_eq ▸ (Nat.find_spec hex).2) hs.1
      obtain ⟨Δ, _, ht_eq, hxn, _⟩ := hact_step (Nat.find hex) (Nat.find_spec hex).1
      have hsub_eq : s - t (Nat.find hex) = Δ := by
        have h1 : t (Nat.find hex + 1) = s := hm1_eq ▸ hs_eq.symm
        linarith [h1, ht_eq]
      rw [hsub_eq, ← hxn, hm1_eq, hs_eq, sub_self, hflow_0]
  have hx_tail : ∀ K₀ : ℕ, K = some K₀ → ∀ s ∈ Ici (t K₀),
      x s = flow (state K₀).1 (s - t K₀) := fun K₀ hK s hs ↦ by
    have hs_nn : ¬ s < 0 := not_lt.mpr ((validTriggerSchedule_nonneg' ht_sched K₀).trans hs)
    simp only [x, ite_eq_right hs_nn]
    by_cases hex : ∃ m : ℕ, stageActive K m ∧ s ≤ t (m + 1)
    · rw [dite_eq_left hex]
      have hm_lt : Nat.find hex < K₀ := by
        simpa [stageActive_iff, hK] using (Nat.find_spec hex).1
      have hmono_strict : ∀ a b : ℕ, a < b → b ≤ K₀ → t a < t b := fun a b hab hbK ↦ by
        induction hab with
        | refl => exact ht_sched.2.1 a (by simp only [stageActive_iff, hK]; omega)
        | @step m hm ih =>
            exact (ih (Nat.le_of_succ_le hbK)).trans
              (ht_sched.2.1 m (by simp only [stageActive_iff, hK]; omega))
      have hm1_eq : Nat.find hex + 1 = K₀ := by
        by_contra hne_m
        have hlt' : Nat.find hex + 1 < K₀ := lt_of_le_of_ne hm_lt hne_m
        linarith [hmono_strict (Nat.find hex + 1) K₀ hlt' le_rfl, (Nat.find_spec hex).2,
          mem_Ici.mp hs]
      have hs_eq : s = t K₀ := le_antisymm (hm1_eq ▸ (Nat.find_spec hex).2) hs
      obtain ⟨Δ, _, ht_eq, hxn, _⟩ := hact_step (Nat.find hex) (Nat.find_spec hex).1
      have hsub_eq : s - t (Nat.find hex) = Δ := by
        have h1 : t (Nat.find hex + 1) = s := hm1_eq ▸ hs_eq.symm
        linarith [h1, ht_eq]
      rw [hsub_eq, ← hxn, hm1_eq, hs_eq, sub_self, hflow_0]
    · have hexK : ∃ K', K = some K' := ⟨K₀, hK⟩
      have hch : Classical.choose hexK = K₀ :=
        Option.some.inj ((Classical.choose_spec hexK).symm.trans hK)
      rw [dite_eq_right hex, dite_eq_left hexK, hch]
  refine ⟨x, t, K, hx_0, ?_, ht_sched, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_Ici_of_constrainedStages ht_sched (fun k hk ↦ ?_) (fun K₀ hK ↦ ?_) hcov
    · exact ((hflow_cont (state k).1).comp (continuous_id.sub continuous_const)).continuousOn.congr
        (fun s hs ↦ hx_stage k hk s hs)
    · exact ((hflow_cont (state K₀).1).comp (continuous_id.sub continuous_const)).continuousOn.congr
        (fun s hs ↦ hx_tail K₀ hK s hs)
  · intro k hk s hs
    obtain ⟨Δ, _, ht_eq, _, ho⟩ := hact_step k hk
    have hsp := hstepFn (state k).1 (hstate_box k); rw [ho] at hsp
    have hxtk : x (t k) = (state k).1 := by
      rw [hx_stage k hk (t k) (left_mem_Icc.mpr (ht_sched.2.1 k hk).le), sub_self, hflow_0]
    rw [hxtk]
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t k) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (t k)
    have hd := (hsp.2.2.2.2.1 (s - t k)
      ⟨sub_pos.mpr hs.1, by linarith [hs.2, ht_eq]⟩).scomp s hsub
    rw [one_smul] at hd
    have hev : (fun u ↦ flow (state k).1 (u - t k)) =ᶠ[nhds s] x :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
        (fun u hu ↦ (hx_stage k hk u (Ioo_subset_Icc_self hu)).symm)
    simpa [Function.comp_def, (hx_stage k hk s (Ioo_subset_Icc_self hs))] using
      hd.congr_of_eventuallyEq hev.symm
  · intro K₀ hK s hs
    have hsp := hstepFn (state K₀).1 (hstate_box K₀); rw [hterm_step K₀ hK] at hsp
    have hxtk : x (t K₀) = (state K₀).1 := by
      rw [hx_tail K₀ hK (t K₀) le_rfl, sub_self, hflow_0]
    rw [hxtk]
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t K₀) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (t K₀)
    have hd := (hsp.2.1 (s - t K₀) (sub_pos.mpr hs)).scomp s hsub
    rw [one_smul] at hd
    have hev : (fun u ↦ flow (state K₀).1 (u - t K₀)) =ᶠ[nhds s] x :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs)
        (fun u hu ↦ (hx_tail K₀ hK u (Ioi_subset_Ici_self hu)).symm)
    simpa [Function.comp_def, (hx_tail K₀ hK s (Ioi_subset_Ici_self hs))] using
      hd.congr_of_eventuallyEq hev.symm
  · intro k hk s hs i
    obtain ⟨Δ, _, ht_eq, _, ho⟩ := hact_step k hk
    have hsp := hstepFn (state k).1 (hstate_box k); rw [ho] at hsp
    have hxtk : x (t k) = (state k).1 := by
      rw [hx_stage k hk (t k) (left_mem_Icc.mpr (ht_sched.2.1 k hk).le), sub_self, hflow_0]
    rw [hxtk, hx_stage k hk s (Ioo_subset_Icc_self hs)]
    exact hsp.2.2.2.2.2.1 (s - t k) ⟨sub_pos.mpr hs.1, by linarith [hs.2, ht_eq]⟩ i
  · intro k hk
    obtain ⟨Δ, _, ht_eq, _, ho⟩ := hact_step k hk
    have hsp := hstepFn (state k).1 (hstate_box k); rw [ho] at hsp
    have hxtk : x (t k) = (state k).1 := by
      rw [hx_stage k hk (t k) (left_mem_Icc.mpr (ht_sched.2.1 k hk).le), sub_self, hflow_0]
    have hxtk1 : x (t (k + 1)) = flow (state k).1 Δ := by
      rw [hx_stage k hk (t (k + 1)) (right_mem_Icc.mpr (ht_sched.2.1 k hk).le), ht_eq,
        add_sub_cancel_left]
    rw [hxtk, hxtk1]; exact hsp.2.2.2.2.2.2
  · intro K₀ hK s hs i
    have hsp := hstepFn (state K₀).1 (hstate_box K₀); rw [hterm_step K₀ hK] at hsp
    have hxtk : x (t K₀) = (state K₀).1 := by
      rw [hx_tail K₀ hK (t K₀) le_rfl, sub_self, hflow_0]
    rw [hxtk, hx_tail K₀ hK s (Ioi_subset_Ici_self hs)]
    exact hsp.2.2 (s - t K₀) (sub_pos.mpr hs) i

/-- Constructive global trajectory existence directly from `ConstrainedAssumptions` (extracting
`barL_g > 0` via `exists_lipschitz_const_productSet`). -/
theorem exists_constrainedEventTriggeredTrajectory_of_assumptions {n : ℕ}
    {f : Fin n → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {X_i : Fin n → Set ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hass : ConstrainedAssumptions f g X_i xStar)
    {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ Optimization.productSet X_i) :
    ∃ (barL_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) (K : Option ℕ),
      0 < barL_g ∧ LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i) ∧
      x 0 = x₀ ∧
      IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K := by
  obtain ⟨barL_g, hbarL, hbarL_lip⟩ :=
    exists_lipschitz_const_productSet (fun i ↦ (hass.2.2.2.2.2.1 i).2.1) hass.2.2.2.2.1
  obtain ⟨x, t, K, hx₀', htraj⟩ :=
    exists_constrainedEventTriggeredTrajectory hass.2.2.1 hass.2.2.2.2.2.1
      hlam hσ hbarL.le x₀ hx₀
  exact ⟨barL_g, x, t, K, hbarL, hbarL_lip, hx₀', htraj⟩

end ConstrainedTrajectoryExistence

end Papers.arxiv_2109_05356
