module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Vin, Kyle A. Miller, Daniel J.
   Fremont, "LeanLTL: A unifying framework for linear temporal logics in Lean",
   arXiv:2507.01780, https://arxiv.org/abs/2507.01780. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_01780.TraceFun
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# LeanLTL Examples: Nonlinear Arithmetic, Distance-to-Car, and Traffic Lights

Formalizes the verification examples from Sections 1 and 4 (Figures 1 and 3) of Eric Vin, Kyle
A. Miller, and
Daniel J. Fremont, *LeanLTL: A unifying framework for linear temporal logics in Lean*
(`arXiv:2507.01780`).

## Main definitions

* `Papers.arxiv_2507_01780.teaserFormula`: the nonlinear-arithmetic temporal formula
  `((← n) = 5 ∧ G ((X (← n)) = (← n) ^ 2)) → G (5 ≤ (← n))` from Figure 1.
* `Papers.arxiv_2507_01780.distanceToCarFormula`: the real-arithmetic temporal formula
  `G ((← d) = 0 ∨ (X (← d)) ≤ (← d) - 1) → F ((← d) < 100)` from Section 1.
* `Papers.arxiv_2507_01780.TrafficLight.ExState`: the 8-field intersection state structure from
  Figure 3 (`TL1Green`, `TL2Green`, `TL1Arrives`, `TL1Departs`, `TL1Queue`, `TL2Arrives`,
  `TL2Departs`, `TL2Queue`).
* `Papers.arxiv_2507_01780.TrafficLight`: the assumed system properties (both TL1 properties
  shown in Figure 3 and the symmetric TL2 properties completing the abbreviated example) and the
  desired safety and liveness properties `globallyOneLightGreen` (`G_OneLightGreen`) and
  `globallyFinallyGreen` (`G_F_Green`).

## Main results

* `Papers.arxiv_2507_01780.teaser_nonlinear_arith`: proof of Figure 1 over all infinite traces
  via `TraceSet.globally_induction` and `nlinarith`.
* `Papers.arxiv_2507_01780.distanceToCar_eventually_lt_100`: proof of the Section 1 real-valued
  distance-to-car liveness property over all infinite traces.
* `Papers.arxiv_2507_01780.TrafficLight.trafficLight_infinite_and_oneLightGreen`: proof that the
  initial and transition axioms force the trace to be infinite and to satisfy `G_OneLightGreen`.
* `Papers.arxiv_2507_01780.TrafficLight.trafficLight_globallyFinallyGreen`: proof of the
  fairness/liveness property `G_F_Green` under `maxArrives < maxDeparts`.
* `Papers.arxiv_2507_01780.TrafficLight.trafficLight_nonvacuous`: concrete 4-periodic trace
  witnessing joint satisfiability of all traffic-light assumptions.
-/

public section

namespace Papers.arxiv_2507_01780

/-! ### Figure 1: Nonlinear Arithmetic Teaser Example -/

/-- The LeanLTL formula from Figure 1 of `arXiv:2507.01780`:
`((← n) = 5 ∧ G ((X (← n)) = (← n) ^ 2)) → G (5 ≤ (← n))`. -/
def teaserFormula {σ : Type*} (n : σ → ℕ) : TraceSet σ :=
  let init : TraceSet σ :=
    (TraceFun.of n).sget fun x ↦ TraceSet.const (x = 5)
  let step : TraceSet σ :=
    ((TraceFun.of n).next.sget fun x' ↦
      (TraceFun.of n).sget fun x ↦ TraceSet.const (x' = x ^ 2)).globally
  let concl : TraceSet σ :=
    ((TraceFun.of n).sget fun x ↦ TraceSet.const (5 ≤ x)).globally
  (init.and step).imp concl

/-- Proof of Figure 1: for every infinite trace with a natural
number variable `n`, `n = 5 ∧ G (X n = n^2) → G (5 ≤ n)`. -/
theorem teaser_nonlinear_arith {σ : Type*} (n : σ → ℕ) : (teaserFormula n).entailInf := by
  rw [TraceSet.sem_entail_inf_iff]
  intro t hinf
  unfold teaserFormula
  rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff]
  rintro ⟨h1, h2⟩
  apply TraceSet.globally_induction
  · rw [TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff] at h1 ⊢
    omega
  · rw [TraceSet.sat_globally_of_infinite_iff hinf] at h2 ⊢
    intro k
    have hk := h2 k
    have hkinf : (t.shift k (t.lt_length_of_infinite hinf k)).Infinite :=
      (Trace.shift_infinite_iff t k _).mpr hinf
    rw [TraceFun.sat_sget_next_of_infinite_iff hkinf, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff] at hk
    rw [TraceSet.sat_imp_iff, TraceSet.sat_wnext_of_infinite_iff hkinf,
      TraceFun.sat_sget_of_iff, TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
      TraceSet.sat_const_iff]
    intro hle
    have hshift :
        ((t.shift k (t.lt_length_of_infinite hinf k)).shift 1
          ((t.shift k (t.lt_length_of_infinite hinf k)).lt_length_of_infinite hkinf 1)).head =
        (t.shift k (t.lt_length_of_infinite hinf k)).toFun 1
          ((t.shift k (t.lt_length_of_infinite hinf k)).lt_length_of_infinite hkinf 1) :=
      Trace.shift_head _ 1 _
    rw [hshift, hk]
    nlinarith

/-- Non-vacuity witness for Figure 1: the infinite trace `k ↦ 5 ^ (2 ^ k)` satisfies the
antecedent of `teaserFormula id`. -/
theorem teaser_antecedent_nonvacuous :
    let t : Trace ℕ := Trace.ofFn fun k ↦ 5 ^ (2 ^ k)
    t.Infinite ∧
      (t ⊨ ((TraceFun.of id).sget fun x ↦ TraceSet.const (x = 5)).and
        (((TraceFun.of id).next.sget fun x' ↦
          (TraceFun.of id).sget fun x ↦ TraceSet.const (x' = x ^ 2)).globally)) := by
  dsimp only
  have hinf : (Trace.ofFn fun k : ℕ ↦ 5 ^ (2 ^ k)).Infinite := Trace.ofFn_infinite _
  refine ⟨hinf, ?_⟩
  rw [TraceSet.sat_and_iff]
  constructor
  · rw [TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, Trace.ofFn_head]
    rfl
  · rw [TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    have hklt := (Trace.ofFn fun k : ℕ ↦ 5 ^ (2 ^ k)).lt_length_of_infinite hinf k
    have hkinf : ((Trace.ofFn fun k : ℕ ↦ 5 ^ (2 ^ k)).shift k hklt).Infinite :=
      (Trace.shift_infinite_iff _ k hklt).mpr hinf
    rw [TraceFun.sat_sget_next_of_infinite_iff hkinf, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff]
    rw [Trace.shift_toFun, Trace.shift_head, Trace.ofFn_toFun, Trace.ofFn_toFun]
    change 5 ^ (2 ^ (k + 1)) = (5 ^ (2 ^ k)) ^ 2
    rw [pow_succ, pow_mul]

/-! ### Section 1: Distance-to-Car Real Arithmetic Example -/

/-- The LTLMT motivating formula from Section 1 of `arXiv:2507.01780`:
`G ((← d) = 0 ∨ (X (← d)) ≤ (← d) - 1) → F ((← d) < 100)`. -/
def distanceToCarFormula {σ : Type*} (d : σ → ℝ) : TraceSet σ :=
  let step : TraceSet σ :=
    (((TraceFun.of d).sget fun x ↦ TraceSet.const (x = 0)).or
      ((TraceFun.of d).next.sget fun x' ↦
        (TraceFun.of d).sget fun x ↦ TraceSet.const (x' ≤ x - 1))).globally
  let goal : TraceSet σ :=
    ((TraceFun.of d).sget fun x ↦ TraceSet.const (x < 100)).eventually
  step.imp goal

/-- Proof of the Section 1 real-valued distance-to-car example on all infinite traces. -/
theorem distanceToCar_eventually_lt_100 {σ : Type*} (d : σ → ℝ) :
    (distanceToCarFormula d).entailInf := by
  rw [TraceSet.sem_entail_inf_iff]
  intro t hinf
  unfold distanceToCarFormula
  rw [TraceSet.sat_imp_iff]
  intro hstep
  rw [TraceSet.sat_globally_of_infinite_iff hinf] at hstep
  rw [TraceSet.sat_eventually_of_infinite_iff hinf]
  by_contra hnot
  have hge : ∀ k : ℕ, (100 : ℝ) ≤ d (t.toFun k (t.lt_length_of_infinite hinf k)) := by
    intro k
    by_contra hlt
    apply hnot
    refine ⟨k, ?_⟩
    rw [TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, Trace.shift_head]
    linarith
  have hdec : ∀ k : ℕ,
      d (t.toFun k (t.lt_length_of_infinite hinf k)) ≤
        d (t.toFun 0 (t.lt_length_of_infinite hinf 0)) - (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ m ih =>
      have hm := hstep m
      have hminf : (t.shift m (t.lt_length_of_infinite hinf m)).Infinite :=
        (Trace.shift_infinite_iff t m _).mpr hinf
      rw [TraceSet.sat_or_iff, TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
        TraceFun.sat_sget_next_of_infinite_iff hminf, TraceFun.sat_sget_of_iff,
        TraceSet.sat_const_iff, Trace.shift_head, Trace.shift_toFun] at hm
      rcases hm with hzero | hdrop
      · have hgeM := hge m
        linarith
      · have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (d (t.toFun 0 (t.lt_length_of_infinite hinf 0)))
  have h1 := hge N
  have h2 := hdec N
  linarith

/-- Non-vacuity witness for `distanceToCar_eventually_lt_100` starting above `100` (`d 0 = 150`). -/
theorem distanceToCar_nonvacuous :
    let f : ℕ → ℝ := fun k ↦ if k ≤ 150 then (150 - k : ℝ) else 0
    let t : Trace ℝ := Trace.ofFn f
    t.Infinite ∧
      (t ⊨ (((TraceFun.of id).sget fun x ↦ TraceSet.const (x = 0)).or
        ((TraceFun.of id).next.sget fun x' ↦
          (TraceFun.of id).sget fun x ↦ TraceSet.const (x' ≤ x - 1))).globally) := by
  dsimp only
  let t : Trace ℝ := Trace.ofFn fun k : ℕ ↦ if k ≤ 150 then (150 - (k : ℝ)) else 0
  have hinf : t.Infinite := Trace.ofFn_infinite _
  refine ⟨hinf, ?_⟩
  rw [TraceSet.sat_globally_of_infinite_iff hinf]
  intro k
  have hkinf : (t.shift k (t.lt_length_of_infinite hinf k)).Infinite :=
    (Trace.shift_infinite_iff t k _).mpr hinf
  rw [TraceSet.sat_or_iff, TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
    TraceFun.sat_sget_next_of_infinite_iff hkinf, TraceFun.sat_sget_of_iff,
    TraceSet.sat_const_iff, Trace.shift_head, Trace.shift_toFun]
  dsimp only [t]
  rw [Trace.ofFn_toFun, Trace.ofFn_toFun]
  dsimp only [id]
  by_cases hk : k < 150
  · right
    have hk1 : k ≤ 150 := Nat.le_of_lt hk
    have hk2 : k + 1 ≤ 150 := hk
    simp only [hk1, hk2, ↓reduceIte]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  · left
    by_cases heq : k = 150
    · subst heq
      simp
    · have hgt : ¬ k ≤ 150 := by omega
      simp only [hgt, ↓reduceIte]

/-! ### Section 4, Figure 3: Two-Traffic-Light Intersection Example -/

namespace TrafficLight

/-- State structure at each discrete timestep for the two-traffic-light intersection example.

Matches `structure ExState` from Figure 3 of `arXiv:2507.01780`:
`tl1Green`/`tl2Green` (`TL1Green`/`TL2Green`), `tl1Arrives`/`tl1Departs`/`tl1Queue`
(`TL1Arrives`/`TL1Departs`/`TL1Queue`), and `tl2Arrives`/`tl2Departs`/`tl2Queue`
(`TL2Arrives`/`TL2Departs`/`TL2Queue`). -/
structure ExState where
  /-- Whether traffic light 1 is green (`TL1Green`). -/
  tl1Green : Prop
  /-- Whether traffic light 2 is green (`TL2Green`). -/
  tl2Green : Prop
  /-- Number of cars arriving at light 1 (`TL1Arrives`). -/
  tl1Arrives : ℕ
  /-- Number of cars departing from light 1 (`TL1Departs`). -/
  tl1Departs : ℕ
  /-- Number of cars queued at light 1 (`TL1Queue`). -/
  tl1Queue : ℕ
  /-- Number of cars arriving at light 2 (`TL2Arrives`). -/
  tl2Arrives : ℕ
  /-- Number of cars departing from light 2 (`TL2Departs`). -/
  tl2Departs : ℕ
  /-- Number of cars queued at light 2 (`TL2Queue`). -/
  tl2Queue : ℕ

/-- Initial assumption `TL1StartGreen`: light 1 starts green (Figure 3). -/
def tl1StartGreen : TraceSet ExState :=
  TraceSet.of ExState.tl1Green

/-- Initial assumption `TL2StartRed`: light 2 starts red (completing Figure 3's selection). -/
def tl2StartRed : TraceSet ExState :=
  (TraceSet.of ExState.tl2Green).not

/-- Transition `TL1ToTL2Green`: when light 1 is green with an empty queue, at the next step
light 1 turns red and light 2 turns green (Figure 3). -/
def tl1ToTl2Green : TraceSet ExState :=
  ((((TraceSet.of ExState.tl1Green).and
      ((TraceFun.of ExState.tl1Queue).sget fun q ↦ TraceSet.const (q = 0))).imp
    (((TraceSet.of ExState.tl1Green).not.and (TraceSet.of ExState.tl2Green)).snext))).globally

/-- Transition `TL1StayGreen`: when light 1 is green with a nonempty queue, at the next step
light 1 remains green and light 2 remains red (Figure 3). -/
def tl1StayGreen : TraceSet ExState :=
  ((((TraceSet.of ExState.tl1Green).and
      ((TraceFun.of ExState.tl1Queue).sget fun q ↦ TraceSet.const (q ≠ 0))).imp
    (((TraceSet.of ExState.tl1Green).and (TraceSet.of ExState.tl2Green).not).snext))).globally

/-- Symmetric transition `TL2ToTL1Green`: when light 2 is green with an empty queue, at the next
step light 1 turns green and light 2 turns red. -/
def tl2ToTl1Green : TraceSet ExState :=
  ((((TraceSet.of ExState.tl2Green).and
      ((TraceFun.of ExState.tl2Queue).sget fun q ↦ TraceSet.const (q = 0))).imp
    (((TraceSet.of ExState.tl1Green).and (TraceSet.of ExState.tl2Green).not).snext))).globally

/-- Symmetric transition `TL2StayGreen`: when light 2 is green with a nonempty queue, at the next
step light 1 remains red and light 2 remains green. -/
def tl2StayGreen : TraceSet ExState :=
  ((((TraceSet.of ExState.tl2Green).and
      ((TraceFun.of ExState.tl2Queue).sget fun q ↦ TraceSet.const (q ≠ 0))).imp
    (((TraceSet.of ExState.tl1Green).not.and (TraceSet.of ExState.tl2Green)).snext))).globally

/-- Assumption `TL1GreenDeparts`: when light 1 is green, `maxDeparts` cars depart (Figure 3). -/
def tl1GreenDeparts (maxDeparts : ℕ) : TraceSet ExState :=
  ((TraceSet.of ExState.tl1Green).imp
    ((TraceFun.of ExState.tl1Departs).sget fun d ↦ TraceSet.const (d = maxDeparts))).globally

/-- Assumption `TL1RedDeparts`: when light 1 is red, `0` cars depart (Figure 3). -/
def tl1RedDeparts : TraceSet ExState :=
  ((TraceSet.of ExState.tl1Green).not.imp
    ((TraceFun.of ExState.tl1Departs).sget fun d ↦ TraceSet.const (d = 0))).globally

/-- Assumption `TL1ArrivesBounds`: arrivals at light 1 are bounded by `maxArrives` (Figure 3). -/
def tl1ArrivesBounds (maxArrives : ℕ) : TraceSet ExState :=
  ((TraceFun.of ExState.tl1Arrives).sget fun a ↦
    TraceSet.const (0 ≤ a ∧ a ≤ maxArrives)).globally

/-- Assumption `TL1QueueNext`: queue dynamics at light 1 (Figure 3). -/
def tl1QueueNext : TraceSet ExState :=
  ((TraceFun.of ExState.tl1Queue).next.sget fun q' ↦
    (TraceFun.of ExState.tl1Queue).sget fun q ↦
      (TraceFun.of ExState.tl1Arrives).sget fun a ↦
        (TraceFun.of ExState.tl1Departs).sget fun d ↦
          TraceSet.const (q' = q + a - d)).globally

/-- Symmetric assumption `TL2GreenDeparts`: when light 2 is green, `maxDeparts` cars depart. -/
def tl2GreenDeparts (maxDeparts : ℕ) : TraceSet ExState :=
  ((TraceSet.of ExState.tl2Green).imp
    ((TraceFun.of ExState.tl2Departs).sget fun d ↦ TraceSet.const (d = maxDeparts))).globally

/-- Symmetric assumption `TL2RedDeparts`: when light 2 is red, `0` cars depart. -/
def tl2RedDeparts : TraceSet ExState :=
  ((TraceSet.of ExState.tl2Green).not.imp
    ((TraceFun.of ExState.tl2Departs).sget fun d ↦ TraceSet.const (d = 0))).globally

/-- Symmetric assumption `TL2ArrivesBounds`: arrivals at light 2 are bounded by `maxArrives`. -/
def tl2ArrivesBounds (maxArrives : ℕ) : TraceSet ExState :=
  ((TraceFun.of ExState.tl2Arrives).sget fun a ↦
    TraceSet.const (0 ≤ a ∧ a ≤ maxArrives)).globally

/-- Symmetric assumption `TL2QueueNext`: queue dynamics at light 2. -/
def tl2QueueNext : TraceSet ExState :=
  ((TraceFun.of ExState.tl2Queue).next.sget fun q' ↦
    (TraceFun.of ExState.tl2Queue).sget fun q ↦
      (TraceFun.of ExState.tl2Arrives).sget fun a ↦
        (TraceFun.of ExState.tl2Departs).sget fun d ↦
          TraceSet.const (q' = q + a - d)).globally

/-- Desired safety property `G_OneLightGreen` from Figure 3: at every timestep, exactly one
traffic light is green. -/
def globallyOneLightGreen : TraceSet ExState :=
  ((TraceSet.of ExState.tl1Green).iff (TraceSet.of ExState.tl2Green).not).globally

/-- Desired liveness property `G_F_Green` from Figure 3: each traffic light turns green infinitely
often. -/
def globallyFinallyGreen : TraceSet ExState :=
  (TraceSet.of ExState.tl1Green).eventually.globally.and
    (TraceSet.of ExState.tl2Green).eventually.globally

/-- Safety and infinitude theorem for Figure 3: the initial and strong-next transition axioms
guarantee both that the trace is infinite and that `G_OneLightGreen` holds. -/
theorem trafficLight_infinite_and_oneLightGreen {t : Trace ExState}
    (hStart1 : t ⊨ tl1StartGreen) (hStart2 : t ⊨ tl2StartRed)
    (h12 : t ⊨ tl1ToTl2Green) (h11 : t ⊨ tl1StayGreen)
    (h21 : t ⊨ tl2ToTl1Green) (h22 : t ⊨ tl2StayGreen) :
    t.Infinite ∧ (t ⊨ globallyOneLightGreen) := by
  apply TraceSet.globally_of_snext_step
  · rw [TraceSet.sat_iff_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff]
    rw [tl1StartGreen, TraceSet.sat_of_iff] at hStart1
    rw [tl2StartRed, TraceSet.sat_not_iff, TraceSet.sat_of_iff] at hStart2
    exact ⟨fun _ ↦ hStart2, fun _ ↦ hStart1⟩
  · rw [TraceSet.sat_globally_iff]
    intro k hk
    rw [TraceSet.sat_imp_iff, TraceSet.sat_iff_iff, TraceSet.sat_not_iff,
      TraceSet.sat_of_iff, TraceSet.sat_of_iff]
    intro hone
    classical
    by_cases hg1 : (t.shift k hk).head.tl1Green
    · by_cases hq1 : (t.shift k hk).head.tl1Queue = 0
      · rw [tl1ToTl2Green, TraceSet.sat_globally_iff] at h12
        have hstep := h12 k hk
        rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
          TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, TraceSet.sat_snext_iff] at hstep
        rcases hstep ⟨hg1, hq1⟩ with ⟨h1, hnext⟩
        rw [TraceSet.sat_and_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff,
          TraceSet.sat_of_iff] at hnext
        rw [TraceSet.sat_snext_iff]
        refine ⟨h1, ?_⟩
        rw [TraceSet.sat_iff_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff]
        exact ⟨fun h ↦ False.elim (hnext.1 h), fun h ↦ False.elim (h hnext.2)⟩
      · rw [tl1StayGreen, TraceSet.sat_globally_iff] at h11
        have hstep := h11 k hk
        rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
          TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, TraceSet.sat_snext_iff] at hstep
        rcases hstep ⟨hg1, hq1⟩ with ⟨h1, hnext⟩
        rw [TraceSet.sat_and_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff,
          TraceSet.sat_of_iff] at hnext
        rw [TraceSet.sat_snext_iff]
        refine ⟨h1, ?_⟩
        rw [TraceSet.sat_iff_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff]
        exact ⟨fun _ ↦ hnext.2, fun _ ↦ hnext.1⟩
    · have hg2 : (t.shift k hk).head.tl2Green := by
        by_contra hng2
        exact hg1 (hone.mpr hng2)
      by_cases hq2 : (t.shift k hk).head.tl2Queue = 0
      · rw [tl2ToTl1Green, TraceSet.sat_globally_iff] at h21
        have hstep := h21 k hk
        rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
          TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, TraceSet.sat_snext_iff] at hstep
        rcases hstep ⟨hg2, hq2⟩ with ⟨h1, hnext⟩
        rw [TraceSet.sat_and_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff,
          TraceSet.sat_of_iff] at hnext
        rw [TraceSet.sat_snext_iff]
        refine ⟨h1, ?_⟩
        rw [TraceSet.sat_iff_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff]
        exact ⟨fun _ ↦ hnext.2, fun _ ↦ hnext.1⟩
      · rw [tl2StayGreen, TraceSet.sat_globally_iff] at h22
        have hstep := h22 k hk
        rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
          TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, TraceSet.sat_snext_iff] at hstep
        rcases hstep ⟨hg2, hq2⟩ with ⟨h1, hnext⟩
        rw [TraceSet.sat_and_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff,
          TraceSet.sat_of_iff] at hnext
        rw [TraceSet.sat_snext_iff]
        refine ⟨h1, ?_⟩
        rw [TraceSet.sat_iff_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff]
        exact ⟨fun h ↦ False.elim (hnext.1 h), fun h ↦ False.elim (h hnext.2)⟩

/-- Safety property `G_OneLightGreen` from Figure 3 of `arXiv:2507.01780`. -/
theorem trafficLight_oneLightGreen {t : Trace ExState}
    (hStart1 : t ⊨ tl1StartGreen) (hStart2 : t ⊨ tl2StartRed)
    (h12 : t ⊨ tl1ToTl2Green) (h11 : t ⊨ tl1StayGreen)
    (h21 : t ⊨ tl2ToTl1Green) (h22 : t ⊨ tl2StayGreen) :
    t ⊨ globallyOneLightGreen :=
  (trafficLight_infinite_and_oneLightGreen hStart1 hStart2 h12 h11 h21 h22).2

private lemma exists_tl2Green_of_tl1Green {t : Trace ExState} {maxArrives maxDeparts : ℕ}
    (hinf : t.Infinite) (hlt : maxArrives < maxDeparts)
    (h12 : t ⊨ tl1ToTl2Green) (h11 : t ⊨ tl1StayGreen)
    (hDep1 : t ⊨ tl1GreenDeparts maxDeparts) (hArr1 : t ⊨ tl1ArrivesBounds maxArrives)
    (hQueue1 : t ⊨ tl1QueueNext) :
    ∀ (q k : ℕ),
      (t.toFun k (t.lt_length_of_infinite hinf k)).tl1Queue = q →
      (t.toFun k (t.lt_length_of_infinite hinf k)).tl1Green →
      ∃ m : ℕ, k ≤ m ∧ (t.toFun m (t.lt_length_of_infinite hinf m)).tl2Green := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro k hq hg1
    have hkinf : (t.shift k (t.lt_length_of_infinite hinf k)).Infinite :=
      (Trace.shift_infinite_iff t k _).mpr hinf
    by_cases hq0 : q = 0
    · rw [tl1ToTl2Green, TraceSet.sat_globally_of_infinite_iff hinf] at h12
      have hstep := h12 k
      rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
        TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
        TraceSet.sat_snext_of_infinite_iff hkinf, TraceSet.sat_and_iff,
        TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
        Trace.shift_head, Trace.shift_head, Trace.shift_toFun] at hstep
      have hnext := hstep ⟨hg1, hq.trans hq0⟩
      exact ⟨k + 1, Nat.le_succ k, hnext.2⟩
    · rw [tl1StayGreen, TraceSet.sat_globally_of_infinite_iff hinf] at h11
      have hstep := h11 k
      rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
        TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
        TraceSet.sat_snext_of_infinite_iff hkinf, TraceSet.sat_and_iff,
        TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
        Trace.shift_head, Trace.shift_head, Trace.shift_toFun] at hstep
      have hg1' : (t.toFun (k + 1) (t.lt_length_of_infinite hinf (k + 1))).tl1Green :=
        (hstep ⟨hg1, by omega⟩).1
      rw [tl1GreenDeparts, TraceSet.sat_globally_of_infinite_iff hinf] at hDep1
      have hdep := hDep1 k
      rw [TraceSet.sat_imp_iff, TraceSet.sat_of_iff, TraceFun.sat_sget_of_iff,
        TraceSet.sat_const_iff, Trace.shift_head] at hdep
      have hdepEq : (t.toFun k (t.lt_length_of_infinite hinf k)).tl1Departs = maxDeparts :=
        hdep hg1
      rw [tl1ArrivesBounds, TraceSet.sat_globally_of_infinite_iff hinf] at hArr1
      have harr := hArr1 k
      rw [TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, Trace.shift_head] at harr
      rw [tl1QueueNext, TraceSet.sat_globally_of_infinite_iff hinf] at hQueue1
      have hqn := hQueue1 k
      rw [TraceFun.sat_sget_next_of_infinite_iff hkinf, TraceFun.sat_sget_of_iff,
        TraceFun.sat_sget_of_iff, TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
        Trace.shift_head, Trace.shift_toFun] at hqn
      have hqlt : (t.toFun (k + 1) (t.lt_length_of_infinite hinf (k + 1))).tl1Queue < q := by
        omega
      obtain ⟨m, hkm, hm⟩ := ih _ hqlt (k + 1) rfl hg1'
      exact ⟨m, Nat.le_trans (Nat.le_succ k) hkm, hm⟩

private lemma exists_tl1Green_of_tl2Green {t : Trace ExState} {maxArrives maxDeparts : ℕ}
    (hinf : t.Infinite) (hlt : maxArrives < maxDeparts)
    (h21 : t ⊨ tl2ToTl1Green) (h22 : t ⊨ tl2StayGreen)
    (hDep2 : t ⊨ tl2GreenDeparts maxDeparts) (hArr2 : t ⊨ tl2ArrivesBounds maxArrives)
    (hQueue2 : t ⊨ tl2QueueNext) :
    ∀ (q k : ℕ),
      (t.toFun k (t.lt_length_of_infinite hinf k)).tl2Queue = q →
      (t.toFun k (t.lt_length_of_infinite hinf k)).tl2Green →
      ∃ m : ℕ, k ≤ m ∧ (t.toFun m (t.lt_length_of_infinite hinf m)).tl1Green := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro k hq hg2
    have hkinf : (t.shift k (t.lt_length_of_infinite hinf k)).Infinite :=
      (Trace.shift_infinite_iff t k _).mpr hinf
    by_cases hq0 : q = 0
    · rw [tl2ToTl1Green, TraceSet.sat_globally_of_infinite_iff hinf] at h21
      have hstep := h21 k
      rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
        TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
        TraceSet.sat_snext_of_infinite_iff hkinf, TraceSet.sat_and_iff,
        TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
        Trace.shift_head, Trace.shift_head, Trace.shift_toFun] at hstep
      have hnext := hstep ⟨hg2, hq.trans hq0⟩
      exact ⟨k + 1, Nat.le_succ k, hnext.1⟩
    · rw [tl2StayGreen, TraceSet.sat_globally_of_infinite_iff hinf] at h22
      have hstep := h22 k
      rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
        TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
        TraceSet.sat_snext_of_infinite_iff hkinf, TraceSet.sat_and_iff,
        TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
        Trace.shift_head, Trace.shift_head, Trace.shift_toFun] at hstep
      have hg2' : (t.toFun (k + 1) (t.lt_length_of_infinite hinf (k + 1))).tl2Green :=
        (hstep ⟨hg2, by omega⟩).2
      rw [tl2GreenDeparts, TraceSet.sat_globally_of_infinite_iff hinf] at hDep2
      have hdep := hDep2 k
      rw [TraceSet.sat_imp_iff, TraceSet.sat_of_iff, TraceFun.sat_sget_of_iff,
        TraceSet.sat_const_iff, Trace.shift_head] at hdep
      have hdepEq : (t.toFun k (t.lt_length_of_infinite hinf k)).tl2Departs = maxDeparts :=
        hdep hg2
      rw [tl2ArrivesBounds, TraceSet.sat_globally_of_infinite_iff hinf] at hArr2
      have harr := hArr2 k
      rw [TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, Trace.shift_head] at harr
      rw [tl2QueueNext, TraceSet.sat_globally_of_infinite_iff hinf] at hQueue2
      have hqn := hQueue2 k
      rw [TraceFun.sat_sget_next_of_infinite_iff hkinf, TraceFun.sat_sget_of_iff,
        TraceFun.sat_sget_of_iff, TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
        Trace.shift_head, Trace.shift_toFun] at hqn
      have hqlt : (t.toFun (k + 1) (t.lt_length_of_infinite hinf (k + 1))).tl2Queue < q := by
        omega
      obtain ⟨m, hkm, hm⟩ := ih _ hqlt (k + 1) rfl hg2'
      exact ⟨m, Nat.le_trans (Nat.le_succ k) hkm, hm⟩

/-- Liveness property `G_F_Green` from Figure 3 of `arXiv:2507.01780`: whenever departure
capacity strictly exceeds maximum arrivals (`maxArrives < maxDeparts`), each traffic light turns
green infinitely often. -/
theorem trafficLight_globallyFinallyGreen {t : Trace ExState} {maxArrives maxDeparts : ℕ}
    (hlt : maxArrives < maxDeparts)
    (hStart1 : t ⊨ tl1StartGreen) (hStart2 : t ⊨ tl2StartRed)
    (h12 : t ⊨ tl1ToTl2Green) (h11 : t ⊨ tl1StayGreen)
    (h21 : t ⊨ tl2ToTl1Green) (h22 : t ⊨ tl2StayGreen)
    (hDep1 : t ⊨ tl1GreenDeparts maxDeparts) (hArr1 : t ⊨ tl1ArrivesBounds maxArrives)
    (hQueue1 : t ⊨ tl1QueueNext)
    (hDep2 : t ⊨ tl2GreenDeparts maxDeparts) (hArr2 : t ⊨ tl2ArrivesBounds maxArrives)
    (hQueue2 : t ⊨ tl2QueueNext) :
    t ⊨ globallyFinallyGreen := by
  obtain ⟨hinf, hone⟩ :=
    trafficLight_infinite_and_oneLightGreen hStart1 hStart2 h12 h11 h21 h22
  rw [globallyOneLightGreen, TraceSet.sat_globally_of_infinite_iff hinf] at hone
  rw [globallyFinallyGreen, TraceSet.sat_and_iff, TraceSet.sat_globally_of_infinite_iff hinf,
    TraceSet.sat_globally_of_infinite_iff hinf]
  classical
  constructor
  · intro k
    have hkinf : (t.shift k (t.lt_length_of_infinite hinf k)).Infinite :=
      (Trace.shift_infinite_iff t k _).mpr hinf
    rw [TraceSet.sat_eventually_of_infinite_iff hkinf]
    by_cases hg1 : (t.toFun k (t.lt_length_of_infinite hinf k)).tl1Green
    · refine ⟨0, ?_⟩
      rw [TraceSet.sat_of_iff, Trace.shift_head, Trace.shift_toFun]
      simpa only [Nat.add_zero] using hg1
    · have hkone := hone k
      rw [TraceSet.sat_iff_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
        Trace.shift_head] at hkone
      have hg2 : (t.toFun k (t.lt_length_of_infinite hinf k)).tl2Green := by
        by_contra hng2
        exact hg1 (hkone.mpr hng2)
      obtain ⟨m, hkm, hm⟩ :=
        exists_tl1Green_of_tl2Green hinf hlt h21 h22 hDep2 hArr2 hQueue2 _ k rfl hg2
      refine ⟨m - k, ?_⟩
      rw [TraceSet.sat_of_iff, Trace.shift_head, Trace.shift_toFun]
      have heq : k + (m - k) = m := Nat.add_sub_cancel' hkm
      rw [Trace.toFun_congr heq _ (t.lt_length_of_infinite hinf m)]
      exact hm
  · intro k
    have hkinf : (t.shift k (t.lt_length_of_infinite hinf k)).Infinite :=
      (Trace.shift_infinite_iff t k _).mpr hinf
    rw [TraceSet.sat_eventually_of_infinite_iff hkinf]
    by_cases hg2 : (t.toFun k (t.lt_length_of_infinite hinf k)).tl2Green
    · refine ⟨0, ?_⟩
      rw [TraceSet.sat_of_iff, Trace.shift_head, Trace.shift_toFun]
      simpa only [Nat.add_zero] using hg2
    · have hkone := hone k
      rw [TraceSet.sat_iff_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
        Trace.shift_head] at hkone
      have hg1 : (t.toFun k (t.lt_length_of_infinite hinf k)).tl1Green := hkone.mpr hg2
      obtain ⟨m, hkm, hm⟩ :=
        exists_tl2Green_of_tl1Green hinf hlt h12 h11 hDep1 hArr1 hQueue1 _ k rfl hg1
      refine ⟨m - k, ?_⟩
      rw [TraceSet.sat_of_iff, Trace.shift_head, Trace.shift_toFun]
      have heq : k + (m - k) = m := Nat.add_sub_cancel' hkm
      rw [Trace.toFun_congr heq _ (t.lt_length_of_infinite hinf m)]
      exact hm

private def witnessState (k : ℕ) : ExState :=
  match k % 4 with
  | 0 => ⟨True, False, 1, 2, 1, 1, 0, 0⟩
  | 1 => ⟨True, False, 0, 2, 0, 0, 0, 1⟩
  | 2 => ⟨False, True, 1, 0, 0, 1, 2, 1⟩
  | _ => ⟨False, True, 0, 0, 1, 0, 2, 0⟩

private def witnessTrace : Trace ExState :=
  Trace.ofFn witnessState

private lemma witnessTrace_infinite : witnessTrace.Infinite :=
  Trace.ofFn_infinite witnessState

private lemma witnessTrace_head : witnessTrace.head = witnessState 0 :=
  Trace.ofFn_head witnessState

private lemma witnessTrace_toFun (k : ℕ) (hk : (k : ℕ∞) < witnessTrace.length) :
    witnessTrace.toFun k hk = witnessState k :=
  Trace.ofFn_toFun witnessState k hk

private lemma witnessTrace_shift_infinite (k : ℕ) :
    (witnessTrace.shift k (witnessTrace.lt_length_of_infinite witnessTrace_infinite k)).Infinite :=
  (Trace.shift_infinite_iff witnessTrace k _).mpr witnessTrace_infinite

/-- Concrete non-vacuity witness for Figure 3 (`maxArrives = 1 < maxDeparts = 2`): there exists
a non-degenerate 4-periodic trace with positive queues and infinite light-switching satisfying
all 14 traffic-light assumptions simultaneously. -/
theorem trafficLight_nonvacuous :
    ∃ t : Trace ExState,
      (t ⊨ tl1StartGreen) ∧ (t ⊨ tl2StartRed) ∧
      (t ⊨ tl1ToTl2Green) ∧ (t ⊨ tl1StayGreen) ∧
      (t ⊨ tl2ToTl1Green) ∧ (t ⊨ tl2StayGreen) ∧
      (t ⊨ tl1GreenDeparts 2) ∧ (t ⊨ tl1RedDeparts) ∧
      (t ⊨ tl1ArrivesBounds 1) ∧ (t ⊨ tl1QueueNext) ∧
      (t ⊨ tl2GreenDeparts 2) ∧ (t ⊨ tl2RedDeparts) ∧
      (t ⊨ tl2ArrivesBounds 1) ∧ (t ⊨ tl2QueueNext) := by
  have hinf : witnessTrace.Infinite := witnessTrace_infinite
  refine ⟨witnessTrace, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tl1StartGreen, TraceSet.sat_of_iff, witnessTrace_head]
    trivial
  · rw [tl2StartRed, TraceSet.sat_not_iff, TraceSet.sat_of_iff, witnessTrace_head]
    exact id
  · rw [tl1ToTl2Green, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
      TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
      TraceSet.sat_snext_of_infinite_iff (witnessTrace_shift_infinite k), TraceSet.sat_and_iff,
      TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
      Trace.shift_head, Trace.shift_head, Trace.shift_toFun, witnessTrace_toFun,
      witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · simp [witnessState, h]
    · have h1 : (k + 1) % 4 = 2 := by omega
      simp [witnessState, h, h1]
    · simp [witnessState, h]
    · simp [witnessState, h]
  · rw [tl1StayGreen, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
      TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
      TraceSet.sat_snext_of_infinite_iff (witnessTrace_shift_infinite k), TraceSet.sat_and_iff,
      TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
      Trace.shift_head, Trace.shift_head, Trace.shift_toFun, witnessTrace_toFun,
      witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (k + 1) % 4 = 1 := by omega
      simp [witnessState, h, h1]
    · simp [witnessState, h]
    · simp [witnessState, h]
    · simp [witnessState, h]
  · rw [tl2ToTl1Green, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
      TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
      TraceSet.sat_snext_of_infinite_iff (witnessTrace_shift_infinite k), TraceSet.sat_and_iff,
      TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
      Trace.shift_head, Trace.shift_head, Trace.shift_toFun, witnessTrace_toFun,
      witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · simp [witnessState, h]
    · simp [witnessState, h]
    · simp [witnessState, h]
    · have h1 : (k + 1) % 4 = 0 := by omega
      simp [witnessState, h, h1]
  · rw [tl2StayGreen, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_and_iff, TraceSet.sat_of_iff,
      TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff,
      TraceSet.sat_snext_of_infinite_iff (witnessTrace_shift_infinite k), TraceSet.sat_and_iff,
      TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceSet.sat_of_iff,
      Trace.shift_head, Trace.shift_head, Trace.shift_toFun, witnessTrace_toFun,
      witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · simp [witnessState, h]
    · simp [witnessState, h]
    · have h1 : (k + 1) % 4 = 3 := by omega
      simp [witnessState, h, h1]
    · simp [witnessState, h]
  · rw [tl1GreenDeparts, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_of_iff, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff, Trace.shift_head, witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [witnessState, h]
  · rw [tl1RedDeparts, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff, Trace.shift_head, witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [witnessState, h]
  · rw [tl1ArrivesBounds, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, Trace.shift_head, witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [witnessState, h]
  · rw [tl1QueueNext, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceFun.sat_sget_next_of_infinite_iff (witnessTrace_shift_infinite k),
      TraceFun.sat_sget_of_iff, TraceFun.sat_sget_of_iff, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff, Trace.shift_head, Trace.shift_toFun, witnessTrace_toFun,
      witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (k + 1) % 4 = 1 := by omega
      simp [witnessState, h, h1]
    · have h1 : (k + 1) % 4 = 2 := by omega
      simp [witnessState, h, h1]
    · have h1 : (k + 1) % 4 = 3 := by omega
      simp [witnessState, h, h1]
    · have h1 : (k + 1) % 4 = 0 := by omega
      simp [witnessState, h, h1]
  · rw [tl2GreenDeparts, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_of_iff, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff, Trace.shift_head, witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [witnessState, h]
  · rw [tl2RedDeparts, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceSet.sat_imp_iff, TraceSet.sat_not_iff, TraceSet.sat_of_iff, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff, Trace.shift_head, witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [witnessState, h]
  · rw [tl2ArrivesBounds, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceFun.sat_sget_of_iff, TraceSet.sat_const_iff, Trace.shift_head, witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [witnessState, h]
  · rw [tl2QueueNext, TraceSet.sat_globally_of_infinite_iff hinf]
    intro k
    rw [TraceFun.sat_sget_next_of_infinite_iff (witnessTrace_shift_infinite k),
      TraceFun.sat_sget_of_iff, TraceFun.sat_sget_of_iff, TraceFun.sat_sget_of_iff,
      TraceSet.sat_const_iff, Trace.shift_head, Trace.shift_toFun, witnessTrace_toFun,
      witnessTrace_toFun]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (k + 1) % 4 = 1 := by omega
      simp [witnessState, h, h1]
    · have h1 : (k + 1) % 4 = 2 := by omega
      simp [witnessState, h, h1]
    · have h1 : (k + 1) % 4 = 3 := by omega
      simp [witnessState, h, h1]
    · have h1 : (k + 1) % 4 = 0 := by omega
      simp [witnessState, h, h1]

end TrafficLight

end Papers.arxiv_2507_01780
