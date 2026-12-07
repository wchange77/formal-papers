module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2605_23210.Defs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Gating-Frequency Convergence for Free-Running and Synchronous Schemes

Formalizes Appendix A (`app:gating_frequency_convergence_acquisition`,
`prop:gating_frequency_convergence_fr_syn`) of Jorgensen and Johnson (`arXiv:2605.23210v1`):

* Deterministic dead-time timer `deadTimeTimer`, within-period detection flag `periodDetectFlag`,
  and exact equivalence with `freeRunningGating` and `synchronousGating`.
* Automatic almost-sure dead-time compliance (`deadTime_of_freeRunningGating`,
  `deadTime_of_synchronousGating`).
* Finite-state period transition matrix `periodTransitionMatrix` on `Fin (D + 1)`, row-stochasticity
  (`isStochasticMatrix_periodTransitionMatrix`), and unichain structure when `p_r < 1`
  (`isUnichain_periodTransitionMatrix`).
* Identification of the sampled period timer `{D_{ℓK}}_{ℓ ≥ 0}` as a finite unichain Markov chain
  (`hasLaw_periodTimer_markovChainLaw`).
* Ergodic visit-frequency limit and martingale-difference `L²` bound yielding
  `IsGatingFreqConvergent` and full `IsDEDProcess` compliance for both acquisition schemes
  (`prop_gating_frequency_convergence_fr_syn`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.

## Source correspondence (`arXiv:2605.23210v1`)

* `main.tex` L248–253 (`eq:dead_time`, free-running and synchronous
  rules): `deadTimeTimer`, `periodDetectFlag`, `deadTime_of_freeRunningGating`,
  `deadTime_of_synchronousGating`.
* `main.tex` L994–1078 (`app:gating_frequency_convergence_acquisition`,
  `prop:gating_frequency_convergence_fr_syn`): `periodTransitionMatrix`,
  `isStochasticMatrix_periodTransitionMatrix`, `isUnichain_periodTransitionMatrix`,
  `hasLaw_periodTimer_markovChainLaw`, `phaseGatingMean`, `schemeGatingFreq`,
  `prop_gating_frequency_convergence_fr_syn`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Deterministic Dead-Time Timer, Within-Period Flag, and Dead-Time Compliance -/

/-- Dead-time timer `D_t ∈ {0, ..., D}`: initialized at `D_0 = 0`, resetting to `D` after a
detection `Y_t = true` and decrementing `(D_t - 1)_+` otherwise. -/
def deadTimeTimer (D : ℕ) (Y : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if Y t then D else deadTimeTimer D Y t - 1

/-- Value of `deadTimeTimer` at time `0`. -/
@[simp, grind =]
theorem deadTimeTimer_zero (D : ℕ) (Y : ℕ → Bool) : deadTimeTimer D Y 0 = 0 := by rfl

/-- Step recursion for `deadTimeTimer`. -/
@[simp, grind =]
theorem deadTimeTimer_succ (D : ℕ) (Y : ℕ → Bool) (t : ℕ) :
    deadTimeTimer D Y (t + 1) = if Y t then D else deadTimeTimer D Y t - 1 := by rfl

/-- Uniform upper bound `D_t ≤ D`. -/
theorem deadTimeTimer_le (D : ℕ) (Y : ℕ → Bool) (t : ℕ) : deadTimeTimer D Y t ≤ D := by
  induction t with
  | zero => simp
  | succ t ih => rw [deadTimeTimer_succ]; split_ifs <;> omega

/-- Characterization of `D_t ≤ k` in terms of absence of recent detections. -/
theorem deadTimeTimer_le_iff (D : ℕ) (Y : ℕ → Bool) (t k : ℕ) :
    deadTimeTimer D Y t ≤ k ↔ ∀ s : Fin t, t - s.1 + k ≤ D → Y s.1 = false := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [deadTimeTimer_succ]
    cases hYt : Y t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : deadTimeTimer D Y t - 1 ≤ k ↔ deadTimeTimer D Y t ≤ k + 1 := by omega
      rw [hsub, ih (k + 1)]
      refine ⟨fun h s hs ↦ ?_, fun h j hj ↦ ?_⟩
      · by_cases hst : s.1 = t
        · rw [hst]; exact hYt
        · have hlt : s.1 < t := by have := s.isLt; omega
          exact h ⟨s.1, hlt⟩ (by simp only; omega)
      · exact h j.castSucc (by have := j.isLt; simp only [Fin.val_castSucc]; omega)
    · simp only [↓reduceIte]
      refine ⟨fun hDk s hs ↦ ?_, fun h ↦ ?_⟩
      · exfalso; have := s.isLt; omega
      · by_contra hlt
        have hfalse := h (Fin.last t) (by simp only [Fin.val_last]; omega)
        simp [hYt] at hfalse

/-- `D_t = 0` holds iff no detection occurred within the preceding `D` steps. -/
theorem deadTimeTimer_eq_zero_iff (D : ℕ) (Y : ℕ → Bool) (t : ℕ) :
    deadTimeTimer D Y t = 0 ↔ ∀ s : Fin t, t - s.1 ≤ D → Y s.1 = false := by
  simpa using deadTimeTimer_le_iff D Y t 0

/-- Within-period detection flag `W_t`: `W_0 = false`, resetting to `false` at period boundaries
`(t + 1) % K = 0`, and otherwise updating via `W_t || Y_t`. -/
def periodDetectFlag (K : ℕ) (Y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => if (t + 1) % K = 0 then false else periodDetectFlag K Y t || Y t

/-- Value of `periodDetectFlag` at time `0`. -/
@[simp, grind =]
theorem periodDetectFlag_zero (K : ℕ) (Y : ℕ → Bool) : periodDetectFlag K Y 0 = false := by rfl

/-- Step recursion for `periodDetectFlag`. -/
@[simp, grind =]
theorem periodDetectFlag_succ (K : ℕ) (Y : ℕ → Bool) (t : ℕ) :
    periodDetectFlag K Y (t + 1) =
      if (t + 1) % K = 0 then false else periodDetectFlag K Y t || Y t := by rfl

/-- `periodDetectFlag` vanishes at the start of every period `ℓ * K`. -/
theorem periodDetectFlag_mul {K : ℕ} (hK : 0 < K) (Y : ℕ → Bool) (ℓ : ℕ) :
    periodDetectFlag K Y (ℓ * K) = false := by
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    have hpos : 0 < (ℓ + 1) * K := Nat.mul_pos (Nat.succ_pos ℓ) hK
    rw [show (ℓ + 1) * K = ((ℓ + 1) * K - 1) + 1 by omega, periodDetectFlag_succ]
    have hmod : (((ℓ + 1) * K - 1) + 1) % K = 0 := by
      rw [show ((ℓ + 1) * K - 1) + 1 = (ℓ + 1) * K by omega, Nat.mul_mod_left]
    simp [hmod]

/-- Characterization of `W_t = false` when `0 < K`: no detections occurred earlier in the current
period `[t - t % K, t)`. -/
theorem periodDetectFlag_eq_false_iff {K : ℕ} (hK : 0 < K) (Y : ℕ → Bool) (t : ℕ) :
    periodDetectFlag K Y t = false ↔ ∀ s : ℕ, t - t % K ≤ s → s < t → Y s = false := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [periodDetectFlag_succ]
    by_cases hmod : (t + 1) % K = 0
    · simp only [hmod, ↓reduceIte, Nat.sub_zero, true_iff]
      intro s hs1 hs2; omega
    · have hlt : t % K + 1 < K := by
        have := Nat.mod_lt t hK
        by_contra hge
        apply hmod
        have hKeq : t % K + 1 = K := by omega
        rw [← Nat.div_add_mod t K, add_assoc, hKeq, ← Nat.mul_succ, Nat.mul_mod_right]
      have hmod_succ : (t + 1) % K = t % K + 1 := by
        calc (t + 1) % K = (K * (t / K) + (t % K + 1)) % K := by
              congr 1; linarith [Nat.div_add_mod t K]
          _ = (t % K + 1) % K := Nat.mul_add_mod K (t / K) (t % K + 1)
          _ = t % K + 1 := Nat.mod_eq_of_lt hlt
      have hq : (t + 1) - (t + 1) % K = t - t % K := by
        have := Nat.mod_le t K; omega
      simp only [hmod, ↓reduceIte, Bool.or_eq_false_iff, ih, hq]
      refine ⟨fun ⟨h1, h2⟩ s hs1 hs2 ↦ ?_, fun h ↦ ⟨fun s hs1 hs2 ↦ h s hs1 (by omega), ?_⟩⟩
      · by_cases hst : s < t
        · exact h1 s hs1 hst
        · have : s = t := by omega
          subst this; exact h2
      · exact h t (by have := Nat.mod_le t K; omega) (Nat.lt_succ_self t)

/-- Equivalence between `freeRunningGating` and the dead-time timer condition `D_t = 0`. -/
theorem freeRunningGating_eq_decide_deadTimeTimer (D t : ℕ) (g y : ℕ → Bool) (u : ℝ) :
    freeRunningGating D t (fun i : Fin t ↦ (g i.1, y i.1), u) =
      decide (deadTimeTimer D y t = 0) := by
  rw [freeRunningGating_apply, decide_eq_decide]
  exact (deadTimeTimer_eq_zero_iff D y t).symm

/-- Equivalence between `synchronousGating` and `D_{q(t)} = 0 && !W_t`. -/
theorem synchronousGating_eq_decide_deadTimeTimer_and_periodDetectFlag {K : ℕ} (hK : 0 < K)
    (D t : ℕ) (g y : ℕ → Bool) (u : ℝ) :
    synchronousGating K D t (fun i : Fin t ↦ (g i.1, y i.1), u) =
      (decide (deadTimeTimer D y (t - t % K) = 0) && !periodDetectFlag K y t) := by
  rw [synchronousGating_apply]
  have hdec : (decide (deadTimeTimer D y (t - t % K) = 0) && !periodDetectFlag K y t) =
      decide (deadTimeTimer D y (t - t % K) = 0 ∧ periodDetectFlag K y t = false) := by
    cases periodDetectFlag K y t <;> simp
  rw [hdec, decide_eq_decide, deadTimeTimer_eq_zero_iff, periodDetectFlag_eq_false_iff hK]
  have hm : t % K ≤ t := Nat.mod_le t K
  set q := t - t % K
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun s hs1 hs2 ↦ ?_⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
  · exact h ⟨j.1, by omega⟩ (by simp only; omega)
  · exact h ⟨s, hs2⟩ (by simp only; omega)
  · by_cases hiq : i.1 < q
    · exact h1 ⟨i.1, hiq⟩ (by simp only; omega)
    · exact h2 i.1 (by omega) i.isLt

/-- Free-running gating automatically enforces the dead-time constraint almost surely. -/
theorem deadTime_of_freeRunningGating {Ω : Type*} [MeasurableSpace Ω] (D : ℕ)
    (P : Measure Ω) (G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hG : ∀ t : ℕ, ∀ᵐ ω ∂P,
      G t ω = freeRunningGating D t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω))
    (t : ℕ) {s : ℕ} (hs : s ∈ Finset.Icc (t + 1) (t + D)) :
    ∀ᵐ ω ∂P, Y t ω = true → G s ω = false := by
  rw [Finset.mem_Icc] at hs
  filter_upwards [hG s] with ω hsG hYt
  rw [hsG, freeRunningGating_apply, decide_eq_false_iff_not]
  intro hforall
  have hfalse := hforall ⟨t, by omega⟩ (by simp only; omega)
  simp [hYt] at hfalse

/-- Synchronous gating automatically enforces the dead-time constraint almost surely. -/
theorem deadTime_of_synchronousGating {Ω : Type*} [MeasurableSpace Ω] (K D : ℕ)
    (P : Measure Ω) (G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hG : ∀ t : ℕ, ∀ᵐ ω ∂P,
      G t ω = synchronousGating K D t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω))
    (t : ℕ) {s : ℕ} (hs : s ∈ Finset.Icc (t + 1) (t + D)) :
    ∀ᵐ ω ∂P, Y t ω = true → G s ω = false := by
  rw [Finset.mem_Icc] at hs
  filter_upwards [hG s] with ω hsG hYt
  rw [hsG, synchronousGating_apply, decide_eq_false_iff_not]
  intro hforall
  have hfalse := hforall ⟨t, by omega⟩ (by simp only; omega)
  simp [hYt] at hfalse

/-! ### 2. One-Period Simulation, Transition Matrix, and Unichain Property -/

/-- One-period trajectory simulation `(D_{ℓK + m}, W_{ℓK + m})` over `m` steps starting from
initial timer `d₀` and `W_{ℓK} = false` under Bernoulli inputs `z : ℕ → Bool`. -/
def periodSim (D : ℕ) (isSyn : Bool) (d₀ : ℕ) (z : ℕ → Bool) : ℕ → ℕ × Bool
  | 0 => (d₀, false)
  | m + 1 =>
    let st := periodSim D isSyn d₀ z m
    let g := if isSyn then decide (d₀ = 0) && !st.2 else decide (st.1 = 0)
    let y := g && z m
    (if y then D else st.1 - 1, st.2 || y)

/-- Definitional evaluation of `periodSim` at `0`. -/
@[simp, grind =]
theorem periodSim_zero (D : ℕ) (isSyn : Bool) (d₀ : ℕ) (z : ℕ → Bool) :
    periodSim D isSyn d₀ z 0 = (d₀, false) := by rfl

/-- Step recursion for `periodSim`. -/
@[simp, grind =]
theorem periodSim_succ (D : ℕ) (isSyn : Bool) (d₀ : ℕ) (z : ℕ → Bool) (m : ℕ) :
    periodSim D isSyn d₀ z (m + 1) =
      let st := periodSim D isSyn d₀ z m
      let g := if isSyn then decide (d₀ = 0) && !st.2 else decide (st.1 = 0)
      let y := g && z m
      (if y then D else st.1 - 1, st.2 || y) := by rfl

/-- `periodSim` preserves the timer upper bound `≤ D`. -/
theorem periodSim_le (D : ℕ) (isSyn : Bool) {d₀ : ℕ} (hd : d₀ ≤ D) (z : ℕ → Bool) (m : ℕ) :
    (periodSim D isSyn d₀ z m).1 ≤ D := by
  induction m with
  | zero => exact hd
  | succ m ih => rw [periodSim_succ]; dsimp only; split_ifs <;> omega

/-- `periodSim` at step `m` depends only on the first `m` inputs `z 0, ..., z (m - 1)`. -/
theorem periodSim_congr (D : ℕ) (isSyn : Bool) (d₀ : ℕ) {z₁ z₂ : ℕ → Bool} {m : ℕ}
    (hz : ∀ j < m, z₁ j = z₂ j) :
    periodSim D isSyn d₀ z₁ m = periodSim D isSyn d₀ z₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [periodSim_succ, periodSim_succ,
      ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj), hz m (Nat.lt_succ_self m)]

/-- Under identically `false` inputs, `periodSim` decrements the timer deterministically. -/
theorem periodSim_false (D : ℕ) (isSyn : Bool) (d₀ m : ℕ) :
    periodSim D isSyn d₀ (fun _ ↦ false) m = (d₀ - m, false) := by
  induction m with
  | zero => simp
  | succ m ih => rw [periodSim_succ, ih]; simp [Nat.sub_sub]

/-- Ending dead-time timer in `Fin (D + 1)` after one `K`-step period starting from timer `i`. -/
def periodNextTimer (K D : ℕ) (isSyn : Bool) (i : Fin (D + 1)) (z : Fin K → Bool) :
    Fin (D + 1) :=
  ⟨(periodSim D isSyn i.1 (fun m ↦ if h : m < K then z ⟨m, h⟩ else false) K).1,
    Nat.lt_succ_of_le (periodSim_le D isSyn (Nat.le_of_lt_succ i.isLt) _ K)⟩

/-- Definitional evaluation of `(periodNextTimer ...).1`. -/
theorem periodNextTimer_val (K D : ℕ) (isSyn : Bool) (i : Fin (D + 1)) (z : Fin K → Bool) :
    (periodNextTimer K D isSyn i z).1 =
      (periodSim D isSyn i.1 (fun m ↦ if h : m < K then z ⟨m, h⟩ else false) K).1 := by rfl

/-- All-`false` Bernoulli outcomes reduce the timer by `K` in one period. -/
theorem periodNextTimer_false (K D : ℕ) (isSyn : Bool) (i : Fin (D + 1)) :
    (periodNextTimer K D isSyn i (fun _ ↦ false)).1 = i.1 - K := by
  rw [periodNextTimer_val]
  have hsim : (fun m ↦ if h : m < K then (false : Bool) else false) = (fun _ : ℕ ↦ false) := by
    funext m; split_ifs <;> rfl
  rw [hsim, periodSim_false]

/-- Gating activation indicator `G_{ℓK + r}` at phase `r : Fin K` within a period starting from
timer `i : Fin (D + 1)` under Bernoulli block `z : Fin K → Bool`. -/
def periodActiveAt (K D : ℕ) (isSyn : Bool) (i : Fin (D + 1)) (r : Fin K)
    (z : Fin K → Bool) : Bool :=
  let st := periodSim D isSyn i.1 (fun m ↦ if h : m < K then z ⟨m, h⟩ else false) r.1
  if isSyn then decide (i.1 = 0) && !st.2 else decide (st.1 = 0)

/-- Definitional evaluation of `periodActiveAt`. -/
theorem periodActiveAt_apply (K D : ℕ) (isSyn : Bool) (i : Fin (D + 1)) (r : Fin K)
    (z : Fin K → Bool) :
    periodActiveAt K D isSyn i r z =
      let st := periodSim D isSyn i.1 (fun m ↦ if h : m < K then z ⟨m, h⟩ else false) r.1
      if isSyn then decide (i.1 = 0) && !st.2 else decide (st.1 = 0) := by rfl

/-- Product Bernoulli probability weight of a length-`K` Boolean outcome `z : Fin K → Bool`. -/
def bernoulliBlockWeight {K : ℕ} (pVec : Fin K → ℝ) (z : Fin K → Bool) : ℝ :=
  ∏ r : Fin K, if z r then pVec r else 1 - pVec r

/-- Definitional evaluation of `bernoulliBlockWeight`. -/
theorem bernoulliBlockWeight_apply {K : ℕ} (pVec : Fin K → ℝ) (z : Fin K → Bool) :
    bernoulliBlockWeight pVec z = ∏ r : Fin K, if z r then pVec r else 1 - pVec r := by rfl

/-- Nonnegativity of `bernoulliBlockWeight` when `pVec r ∈ [0, 1]`. -/
theorem bernoulliBlockWeight_nonneg {K : ℕ} {pVec : Fin K → ℝ}
    (hp : ∀ r : Fin K, pVec r ∈ Set.Icc (0 : ℝ) 1) (z : Fin K → Bool) :
    0 ≤ bernoulliBlockWeight pVec z := by
  rw [bernoulliBlockWeight_apply]
  refine Finset.prod_nonneg fun r _ ↦ ?_
  cases z r
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_nonneg]; exact (hp r).2
  · simp only [↓reduceIte]; exact (hp r).1

/-- Total probability mass of `bernoulliBlockWeight` over all `2 ^ K` Boolean outcomes is `1`. -/
theorem sum_bernoulliBlockWeight {K : ℕ} (pVec : Fin K → ℝ) :
    ∑ z : Fin K → Bool, bernoulliBlockWeight pVec z = 1 := by
  simp_rw [bernoulliBlockWeight_apply]
  rw [← Fintype.prod_sum (fun (r : Fin K) (b : Bool) ↦ if b then pVec r else 1 - pVec r)]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

/-- Positivity of the all-`false` outcome weight when `∀ r, pVec r < 1`. -/
theorem bernoulliBlockWeight_false_pos {K : ℕ} {pVec : Fin K → ℝ}
    (hpLt : ∀ r : Fin K, pVec r < 1) :
    0 < bernoulliBlockWeight pVec (fun _ ↦ false) := by
  rw [bernoulliBlockWeight_apply]
  refine Finset.prod_pos fun r _ ↦ ?_
  simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]
  exact hpLt r

/-- One-period transition matrix on `Fin (D + 1)` for the sampled timer `{D_{ℓK}}` under
free-running (`isSyn = false`) or synchronous (`isSyn = true`) gating. -/
def periodTransitionMatrix (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∑ z : Fin K → Bool,
      if periodNextTimer K D isSyn i z = j then bernoulliBlockWeight pVec z else 0

/-- Definitional equality for `periodTransitionMatrix`. -/
theorem periodTransitionMatrix_def (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool) :
    periodTransitionMatrix K D pVec isSyn = Matrix.of fun i j ↦
      ∑ z : Fin K → Bool,
        if periodNextTimer K D isSyn i z = j then bernoulliBlockWeight pVec z else 0 := by rfl

/-- Entrywise evaluation of `periodTransitionMatrix`. -/
@[simp, grind =]
theorem periodTransitionMatrix_apply (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool)
    (i j : Fin (D + 1)) :
    periodTransitionMatrix K D pVec isSyn i j =
      ∑ z : Fin K → Bool,
        if periodNextTimer K D isSyn i z = j then bernoulliBlockWeight pVec z else 0 := by rfl

/-- `periodTransitionMatrix` is row-stochastic whenever `∀ r, pVec r ∈ [0, 1]`. -/
theorem isStochasticMatrix_periodTransitionMatrix (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool)
    (hp : ∀ r : Fin K, pVec r ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (periodTransitionMatrix K D pVec isSyn) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ Finset.sum_nonneg fun z _ ↦ ?_, fun i ↦ ?_⟩
  · split_ifs
    · exact bernoulliBlockWeight_nonneg hp z
    · exact le_rfl
  · simp_rw [periodTransitionMatrix_apply]
    rw [Finset.sum_comm]
    calc ∑ z : Fin K → Bool, ∑ j : Fin (D + 1),
          (if periodNextTimer K D isSyn i z = j then bernoulliBlockWeight pVec z else 0)
      _ = ∑ z : Fin K → Bool, bernoulliBlockWeight pVec z :=
          Finset.sum_congr rfl fun z _ ↦ by simp
      _ = 1 := sum_bernoulliBlockWeight pVec

private lemma periodTransitionMatrix_pow_step_le (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool)
    (hp : ∀ r : Fin K, pVec r ∈ Set.Icc (0 : ℝ) 1) :
    let P := periodTransitionMatrix K D pVec isSyn
    let step : Fin (D + 1) → Fin (D + 1) :=
      fun x ↦ ⟨x.1 - K, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩
    ∀ n : ℕ, ∀ x : Fin (D + 1),
      (bernoulliBlockWeight pVec (fun _ ↦ false)) ^ n ≤ (P ^ n) x (step^[n] x) := by
  intro P step n
  have hStoch := isStochasticMatrix_periodTransitionMatrix K D pVec isSyn hp
  have hstep_pos (x : Fin (D + 1)) :
      bernoulliBlockWeight pVec (fun _ ↦ false) ≤ P x (step x) := by
    rw [show P x (step x) = periodTransitionMatrix K D pVec isSyn x (step x) from rfl,
      periodTransitionMatrix_apply]
    have hnext : periodNextTimer K D isSyn x (fun _ ↦ false) = step x :=
      Fin.ext (periodNextTimer_false K D isSyn x)
    calc bernoulliBlockWeight pVec (fun _ ↦ false)
        = (if periodNextTimer K D isSyn x (fun _ ↦ false) = step x then
            bernoulliBlockWeight pVec (fun _ ↦ false) else 0) := by simp [hnext]
      _ ≤ ∑ z : Fin K → Bool, (if periodNextTimer K D isSyn x z = step x then
            bernoulliBlockWeight pVec z else 0) :=
          Finset.single_le_sum (f := fun z ↦
            if periodNextTimer K D isSyn x z = step x then bernoulliBlockWeight pVec z else 0)
            (fun z _ ↦ by
              split_ifs
              · exact bernoulliBlockWeight_nonneg hp z
              · exact le_rfl) (Finset.mem_univ _)
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ, Matrix.mul_apply, Function.iterate_succ_apply']
    have hpowStoch := hStoch.pow n
    refine le_trans (mul_le_mul (ih x) (hstep_pos (step^[n] x))
      (bernoulliBlockWeight_nonneg hp _) (hpowStoch.nonneg x _)) ?_
    exact Finset.single_le_sum (f := fun k ↦ (P ^ n) x k * P k (step (step^[n] x)))
      (fun k _ ↦ mul_nonneg (hpowStoch.nonneg x k) (hStoch.nonneg k _)) (Finset.mem_univ _)

private lemma iterate_sub_val (K D : ℕ) (n : ℕ) (x : Fin (D + 1)) :
    let step : Fin (D + 1) → Fin (D + 1) :=
      fun y ↦ ⟨y.1 - K, Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt⟩
    (step^[n] x).1 = x.1 - n * K := by
  intro step
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [step]
    rw [ih, Nat.succ_mul, Nat.sub_add_eq]

/-- `periodTransitionMatrix` is unichain whenever `0 < K`, `pVec r ∈ [0, 1]`, and `pVec r < 1`. -/
theorem isUnichain_periodTransitionMatrix (K D : ℕ) (hK : 0 < K) (pVec : Fin K → ℝ)
    (isSyn : Bool) (hpIcc : ∀ r : Fin K, pVec r ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ r : Fin K, pVec r < 1) :
    (periodTransitionMatrix K D pVec isSyn).IsUnichain := by
  have hStoch := isStochasticMatrix_periodTransitionMatrix K D pVec isSyn hpIcc
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun x ↦ ⟨D + 1, ?_⟩⟩
  have hbound := periodTransitionMatrix_pow_step_le K D pVec isSyn hpIcc (D + 1) x
  have hzero :
      (fun y : Fin (D + 1) ↦
        (⟨y.1 - K, Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt⟩ : Fin (D + 1)))^[D + 1] x = 0 := by
    ext
    rw [iterate_sub_val]
    have hmul : D + 1 ≤ (D + 1) * K := Nat.le_mul_of_pos_right (D + 1) hK
    have hx := x.isLt
    simp only [Fin.val_zero]
    omega
  rw [hzero] at hbound
  exact lt_of_lt_of_le (pow_pos (bernoulliBlockWeight_false_pos hpLt) (D + 1)) hbound

/-- Conditional mean activation probability `f_r(i) = E[G_r | D_0 = i]` in phase `r : Fin K`
starting from period-initial dead-time timer `i : Fin (D + 1)`. -/
def phaseGatingMean (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool) (r : Fin K)
    (i : Fin (D + 1)) : ℝ :=
  ∑ z : Fin K → Bool,
    bernoulliBlockWeight pVec z * boolVal (periodActiveAt K D isSyn i r z)

/-- Definitional equality for `phaseGatingMean`. -/
theorem phaseGatingMean_def (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool) (r : Fin K) :
    phaseGatingMean K D pVec isSyn r = fun i ↦
      ∑ z : Fin K → Bool,
        bernoulliBlockWeight pVec z * boolVal (periodActiveAt K D isSyn i r z) := by rfl

/-- Evaluation of `phaseGatingMean`. -/
theorem phaseGatingMean_apply (K D : ℕ) (pVec : Fin K → ℝ) (isSyn : Bool) (r : Fin K)
    (i : Fin (D + 1)) :
    phaseGatingMean K D pVec isSyn r i =
      ∑ z : Fin K → Bool,
        bernoulliBlockWeight pVec z * boolVal (periodActiveAt K D isSyn i r z) := by rfl

/-- Nonnegativity of `phaseGatingMean` when `pVec r ∈ [0, 1]`. -/
theorem phaseGatingMean_nonneg (K D : ℕ) {pVec : Fin K → ℝ}
    (hp : ∀ s : Fin K, pVec s ∈ Set.Icc (0 : ℝ) 1) (isSyn : Bool) (r : Fin K)
    (i : Fin (D + 1)) :
    0 ≤ phaseGatingMean K D pVec isSyn r i := by
  rw [phaseGatingMean_apply]
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg (bernoulliBlockWeight_nonneg hp z) (boolVal_nonneg _)

/-- Upper bound `phaseGatingMean ≤ 1` when `pVec r ∈ [0, 1]`. -/
theorem phaseGatingMean_le_one (K D : ℕ) {pVec : Fin K → ℝ}
    (hp : ∀ s : Fin K, pVec s ∈ Set.Icc (0 : ℝ) 1) (isSyn : Bool) (r : Fin K)
    (i : Fin (D + 1)) :
    phaseGatingMean K D pVec isSyn r i ≤ 1 := by
  rw [phaseGatingMean_apply]
  calc ∑ z : Fin K → Bool, bernoulliBlockWeight pVec z * boolVal (periodActiveAt K D isSyn i r z)
    _ ≤ ∑ z : Fin K → Bool, bernoulliBlockWeight pVec z :=
        Finset.sum_le_sum fun z _ ↦
          mul_le_of_le_one_right (bernoulliBlockWeight_nonneg hp z) (boolVal_le_one _)
    _ = 1 := sum_bernoulliBlockWeight pVec

/-- Limiting phasewise gating frequency `γ_r(θ) = ∑ i, μ_i(θ) f_r(i; θ)` for the free-running
(`isSyn = false`) or synchronous (`isSyn = true`) scheme. -/
def schemeGatingFreq {I₀ : Type*} (K D : ℕ) (hK : 0 < K)
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ) (isSyn : Bool)
    (θ : EuclideanSpace ℝ I₀) (r : Fin K) : ℝ := by
  classical
  exact if h : (∀ s : Fin K, p θ s ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s : Fin K, p θ s < 1) then
    ∑ i : Fin (D + 1),
      (isUnichain_periodTransitionMatrix K D hK (p θ) isSyn h.1 h.2).stationary i *
        phaseGatingMean K D (p θ) isSyn r i
  else 0

/-- Explicit stationary-expectation formula for `schemeGatingFreq` when `p θ s ∈ [0, 1)`. -/
theorem schemeGatingFreq_eq {I₀ : Type*} (K D : ℕ) (hK : 0 < K)
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ) (isSyn : Bool) {θ : EuclideanSpace ℝ I₀}
    (hpIcc : ∀ s : Fin K, p θ s ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ s : Fin K, p θ s < 1) (r : Fin K) :
    schemeGatingFreq K D hK p isSyn θ r =
      ∑ i : Fin (D + 1),
        (isUnichain_periodTransitionMatrix K D hK (p θ) isSyn hpIcc hpLt).stationary i *
          phaseGatingMean K D (p θ) isSyn r i := by
  classical
  rw [schemeGatingFreq]
  split_ifs with h
  · rfl
  · exact absurd ⟨hpIcc, hpLt⟩ h

/-- `schemeGatingFreq` takes values in `[0, 1]` whenever `p θ s ∈ [0, 1)`. -/
theorem schemeGatingFreq_mem_Icc {I₀ : Type*} (K D : ℕ) (hK : 0 < K)
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ) (isSyn : Bool) {θ : EuclideanSpace ℝ I₀}
    (hpIcc : ∀ s : Fin K, p θ s ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ s : Fin K, p θ s < 1) (r : Fin K) :
    schemeGatingFreq K D hK p isSyn θ r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [schemeGatingFreq_eq K D hK p isSyn hpIcc hpLt r]
  have hU := isUnichain_periodTransitionMatrix K D hK (p θ) isSyn hpIcc hpLt
  have hprob := hU.isProbDist_stationary
  refine ⟨Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hprob.nonneg i) (phaseGatingMean_nonneg K D hpIcc isSyn r i), ?_⟩
  calc ∑ i : Fin (D + 1), hU.stationary i * phaseGatingMean K D (p θ) isSyn r i
    _ ≤ ∑ i : Fin (D + 1), hU.stationary i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_of_le_one_right (hprob.nonneg i) (phaseGatingMean_le_one K D hpIcc isSyn r i)
    _ = 1 := hprob.sum_eq_one

/-! ### 3. Deterministic Reduction to Bernoulli Inputs and Markov Chain Law -/

/-- Purely `Z`-driven period-start dead-time timer `detPeriodTimer K D isSyn z ℓ ∈ Fin (D + 1)`. -/
def detPeriodTimer (K D : ℕ) (isSyn : Bool) (z : ℕ → Bool) : ℕ → Fin (D + 1)
  | 0 => 0
  | ℓ + 1 =>
    periodNextTimer K D isSyn (detPeriodTimer K D isSyn z ℓ) (fun j : Fin K ↦ z (ℓ * K + j.1))

/-- Value of `detPeriodTimer` at period `0`. -/
@[simp, grind =]
theorem detPeriodTimer_zero (K D : ℕ) (isSyn : Bool) (z : ℕ → Bool) :
    detPeriodTimer K D isSyn z 0 = 0 := by rfl

/-- Step recursion for `detPeriodTimer`. -/
@[simp, grind =]
theorem detPeriodTimer_succ (K D : ℕ) (isSyn : Bool) (z : ℕ → Bool) (ℓ : ℕ) :
    detPeriodTimer K D isSyn z (ℓ + 1) =
      periodNextTimer K D isSyn (detPeriodTimer K D isSyn z ℓ)
        (fun j : Fin K ↦ z (ℓ * K + j.1)) := by rfl

/-- `detPeriodTimer` at period `ℓ` depends only on inputs `z t` with `t < ℓ * K`. -/
theorem detPeriodTimer_congr {K D : ℕ} {isSyn : Bool} {z₁ z₂ : ℕ → Bool} {ℓ : ℕ}
    (hz : ∀ t < ℓ * K, z₁ t = z₂ t) :
    detPeriodTimer K D isSyn z₁ ℓ = detPeriodTimer K D isSyn z₂ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    have hprev := ih fun t ht ↦ hz t (lt_of_lt_of_le ht (Nat.mul_le_mul_right K (Nat.le_succ ℓ)))
    have hblk : (fun j : Fin K ↦ z₁ (ℓ * K + j.1)) = (fun j : Fin K ↦ z₂ (ℓ * K + j.1)) :=
      funext fun j ↦ hz (ℓ * K + j.1)
        (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt (ℓ * K))
    rw [detPeriodTimer_succ, detPeriodTimer_succ, hprev, hblk]

private def detPeriodTimerPrefix (K D : ℕ) (isSyn : Bool) (ℓ : ℕ)
    (v : Finset.range (ℓ * K) → Bool) : Fin (D + 1) :=
  detPeriodTimer K D isSyn
    (fun t ↦ if h : t ∈ Finset.range (ℓ * K) then v ⟨t, h⟩ else false) ℓ

private theorem detPeriodTimer_eq_prefix (K D : ℕ) (isSyn : Bool) (z : ℕ → Bool) (ℓ : ℕ) :
    detPeriodTimer K D isSyn z ℓ =
      detPeriodTimerPrefix K D isSyn ℓ (fun s : Finset.range (ℓ * K) ↦ z s.1) := by
  rw [detPeriodTimerPrefix]
  exact detPeriodTimer_congr fun t ht ↦ by simp [Finset.mem_range.mpr ht]

private theorem measurable_detPeriodTimer {Ω : Type*} [MeasurableSpace Ω] (K D : ℕ)
    (isSyn : Bool) {Z : ℕ → Ω → Bool} (hZ : ∀ t, Measurable (Z t)) (ℓ : ℕ) :
    Measurable (fun ω ↦ detPeriodTimer K D isSyn (fun t ↦ Z t ω) ℓ) := by
  have heq : (fun ω ↦ detPeriodTimer K D isSyn (fun t ↦ Z t ω) ℓ) =
      (detPeriodTimerPrefix K D isSyn ℓ) ∘ (fun ω (s : Finset.range (ℓ * K)) ↦ Z s.1 ω) :=
    funext fun ω ↦ detPeriodTimer_eq_prefix K D isSyn (fun t ↦ Z t ω) ℓ
  rw [heq]
  exact (measurable_of_finite _).comp (measurable_pi_iff.mpr fun s ↦ hZ s.1)

private lemma deterministic_period_sim {K D : ℕ} (hK : 0 < K) (isSyn : Bool)
    (z g y : ℕ → Bool) (hy : ∀ t, y t = (g t && z t))
    (hg : ∀ t, g t = if isSyn then
      decide (deadTimeTimer D y (t - t % K) = 0) && !periodDetectFlag K y t
      else decide (deadTimeTimer D y t = 0))
    (ℓ : ℕ) :
    let d₀ := deadTimeTimer D y (ℓ * K)
    let d₀Fin : Fin (D + 1) := ⟨d₀, Nat.lt_succ_of_le (deadTimeTimer_le D y (ℓ * K))⟩
    let zExt : ℕ → Bool := fun m ↦ if _h : m < K then z (ℓ * K + m) else false
    (∀ m ≤ K, deadTimeTimer D y (ℓ * K + m) = (periodSim D isSyn d₀ zExt m).1) ∧
    (∀ m (hm : m < K),
      periodDetectFlag K y (ℓ * K + m) = (periodSim D isSyn d₀ zExt m).2 ∧
      g (ℓ * K + m) = periodActiveAt K D isSyn d₀Fin ⟨m, hm⟩ (fun j ↦ z (ℓ * K + j.1))) := by
  intro d₀ d₀Fin zExt
  have hmain : ∀ m ≤ K,
      deadTimeTimer D y (ℓ * K + m) = (periodSim D isSyn d₀ zExt m).1 ∧
      (∀ (hm : m < K),
        periodDetectFlag K y (ℓ * K + m) = (periodSim D isSyn d₀ zExt m).2 ∧
        g (ℓ * K + m) = periodActiveAt K D isSyn d₀Fin ⟨m, hm⟩ (fun j ↦ z (ℓ * K + j.1))) := by
    intro m hm
    induction m with
    | zero =>
      have hflag : periodDetectFlag K y (ℓ * K + 0) = false := by
        simpa using periodDetectFlag_mul hK y ℓ
      refine ⟨rfl, fun hm0 ↦ ⟨hflag, ?_⟩⟩
      rw [periodActiveAt_apply]
      have hsub : (ℓ * K + 0) - (ℓ * K + 0) % K = ℓ * K := by simp [Nat.mul_mod_left]
      rw [hg (ℓ * K + 0), hsub, hflag]
      simp [d₀, d₀Fin]
    | succ m ih =>
      have hm_lt : m < K := Nat.lt_of_succ_le hm
      obtain ⟨ihD, ihW⟩ := ih (Nat.le_of_lt hm_lt)
      obtain ⟨ihW', ihG⟩ := ihW hm_lt
      have hSimEq (n : ℕ) :
          periodSim D isSyn d₀
            (fun m₁ ↦ if h : m₁ < K then z (ℓ * K + (⟨m₁, h⟩ : Fin K).1) else false) n =
            periodSim D isSyn d₀ zExt n :=
        rfl
      have hzm : zExt m = z (ℓ * K + m) := by simp only [zExt, hm_lt, ↓reduceDIte]
      have hy_m : y (ℓ * K + m) =
          ((if isSyn then decide (d₀ = 0) && !(periodSim D isSyn d₀ zExt m).2
            else decide ((periodSim D isSyn d₀ zExt m).1 = 0)) && zExt m) := by
        rw [hy (ℓ * K + m), ihG, periodActiveAt_apply]
        dsimp only [d₀Fin]
        rw [hSimEq m, ← hzm]
      have hD_succ : deadTimeTimer D y (ℓ * K + (m + 1)) =
          (periodSim D isSyn d₀ zExt (m + 1)).1 := by
        rw [show ℓ * K + (m + 1) = (ℓ * K + m) + 1 by omega, deadTimeTimer_succ,
          periodSim_succ]
        dsimp only
        rw [← hy_m, ← ihD]
      refine ⟨hD_succ, fun hm1 ↦ ?_⟩
      have hmod_succ : (ℓ * K + (m + 1)) % K = m + 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm1]
      have hne0 : (ℓ * K + m + 1) % K ≠ 0 := by
        rw [Nat.add_assoc, hmod_succ]; exact Nat.succ_ne_zero m
      have hflag_succ : periodDetectFlag K y (ℓ * K + (m + 1)) =
          (periodSim D isSyn d₀ zExt (m + 1)).2 := by
        rw [show ℓ * K + (m + 1) = (ℓ * K + m) + 1 by omega, periodDetectFlag_succ]
        split_ifs with hz
        · exact absurd hz hne0
        · rw [periodSim_succ]; dsimp only; rw [ihW', ← hy_m]
      refine ⟨hflag_succ, ?_⟩
      rw [periodActiveAt_apply]
      dsimp only [d₀Fin]
      rw [hSimEq (m + 1)]
      have hsub' : (ℓ * K + (m + 1)) - (ℓ * K + (m + 1)) % K = ℓ * K := by
        rw [hmod_succ]; omega
      rw [hg (ℓ * K + (m + 1)), hsub', hflag_succ]
      cases isSyn
      · simp only [Bool.false_eq_true, ↓reduceIte, hD_succ]
      · simp only [↓reduceIte, d₀]
  exact ⟨fun m hm ↦ (hmain m hm).1, fun m hm ↦ (hmain m (le_of_lt hm)).2 hm⟩

private lemma deterministic_timer_and_gating_eq {K D : ℕ} (hK : 0 < K) (isSyn : Bool)
    (z g y : ℕ → Bool) (hy : ∀ t, y t = (g t && z t))
    (hg : ∀ t, g t = if isSyn then
      decide (deadTimeTimer D y (t - t % K) = 0) && !periodDetectFlag K y t
      else decide (deadTimeTimer D y t = 0)) :
    (∀ ℓ, (⟨deadTimeTimer D y (ℓ * K),
      Nat.lt_succ_of_le (deadTimeTimer_le D y (ℓ * K))⟩ : Fin (D + 1)) =
      detPeriodTimer K D isSyn z ℓ) ∧
    (∀ ℓ (r : Fin K),
      g (r.1 + ℓ * K) =
        periodActiveAt K D isSyn (detPeriodTimer K D isSyn z ℓ) r (fun j ↦ z (ℓ * K + j.1))) := by
  have htimer : ∀ ℓ, (⟨deadTimeTimer D y (ℓ * K),
      Nat.lt_succ_of_le (deadTimeTimer_le D y (ℓ * K))⟩ : Fin (D + 1)) =
      detPeriodTimer K D isSyn z ℓ := by
    intro ℓ
    induction ℓ with
    | zero => ext; simp
    | succ ℓ ih =>
      have hsim := (deterministic_period_sim hK isSyn z g y hy hg ℓ).1 K le_rfl
      ext
      rw [detPeriodTimer_succ, periodNextTimer_val, ← ih]
      simpa only [Nat.succ_mul] using hsim
  refine ⟨htimer, fun ℓ r ↦ ?_⟩
  have hact := ((deterministic_period_sim hK isSyn z g y hy hg ℓ).2 r.1 r.isLt).2
  rw [Nat.add_comm r.1 (ℓ * K), hact, htimer ℓ]

private lemma ae_det_reduction {Ω : Type*} [MeasurableSpace Ω] {K D : ℕ} (hK : 0 < K)
    (isSyn : Bool) (P : Measure Ω) (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hY : ∀ t : ℕ, ∀ᵐ ω ∂P, Y t ω = (G t ω && Z t ω))
    (hG : ∀ t : ℕ, ∀ᵐ ω ∂P,
      G t ω = (if isSyn then synchronousGating K D t else freeRunningGating D t)
        (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) :
    (∀ᵐ ω ∂P, ∀ ℓ, (⟨deadTimeTimer D (fun t ↦ Y t ω) (ℓ * K),
      Nat.lt_succ_of_le (deadTimeTimer_le D (fun t ↦ Y t ω) (ℓ * K))⟩ : Fin (D + 1)) =
      detPeriodTimer K D isSyn (fun t ↦ Z t ω) ℓ) ∧
    (∀ᵐ ω ∂P, ∀ ℓ (r : Fin K),
      G (r.1 + ℓ * K) ω = periodActiveAt K D isSyn
        (detPeriodTimer K D isSyn (fun t ↦ Z t ω) ℓ) r (fun j ↦ Z (ℓ * K + j.1) ω)) := by
  have hfull : ∀ᵐ ω ∂P,
      (∀ ℓ, (⟨deadTimeTimer D (fun t ↦ Y t ω) (ℓ * K),
        Nat.lt_succ_of_le (deadTimeTimer_le D (fun t ↦ Y t ω) (ℓ * K))⟩ : Fin (D + 1)) =
        detPeriodTimer K D isSyn (fun t ↦ Z t ω) ℓ) ∧
      (∀ ℓ (r : Fin K),
        G (r.1 + ℓ * K) ω = periodActiveAt K D isSyn
          (detPeriodTimer K D isSyn (fun t ↦ Z t ω) ℓ) r (fun j ↦ Z (ℓ * K + j.1) ω)) := by
    filter_upwards [ae_all_iff.mpr hY, ae_all_iff.mpr hG] with ω hYω hGω
    refine deterministic_timer_and_gating_eq hK isSyn (fun t ↦ Z t ω) (fun t ↦ G t ω)
      (fun t ↦ Y t ω) hYω fun t ↦ ?_
    have ht := hGω t
    cases isSyn
    · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      rw [ht]
      exact freeRunningGating_eq_decide_deadTimeTimer D t (fun s ↦ G s ω) (fun s ↦ Y s ω)
        (U t ω)
    · simp only [↓reduceIte] at ht ⊢
      rw [ht]
      exact synchronousGating_eq_decide_deadTimeTimer_and_periodDetectFlag hK D t
        (fun s ↦ G s ω) (fun s ↦ Y s ω) (U t ω)
  exact ⟨hfull.mono fun _ h ↦ h.1, hfull.mono fun _ h ↦ h.2⟩

private lemma prob_periodBlock_eq {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    {pVec : Fin K → ℝ} (hp : ∀ r : Fin K, pVec r ∈ Set.Icc (0 : ℝ) 1)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Bool}
    (hZ_meas : ∀ t, Measurable (Z t)) (hZ_indep : iIndepFun Z P)
    (hZ_prob : ∀ t, P {ω | Z t ω = true} = ENNReal.ofReal (pVec ⟨t % K, Nat.mod_lt t hK⟩))
    (n : ℕ) (z : Fin K → Bool) :
    P {ω | (fun j : Fin K ↦ Z (n * K + j.1) ω) = z} =
      ENNReal.ofReal (bernoulliBlockWeight pVec z) := by
  have hind : iIndepFun (fun j : Fin K ↦ fun ω ↦ Z (n * K + j.1) ω) P :=
    hZ_indep.precomp fun a b hab ↦ Fin.ext (Nat.add_left_cancel hab)
  have hset : {ω | (fun j : Fin K ↦ Z (n * K + j.1) ω) = z} =
      ⋂ j : Fin K, (fun ω ↦ Z (n * K + j.1) ω) ⁻¹' {z j} := by
    ext ω; simp [funext_iff]
  rw [hset, hind.meas_iInter fun j ↦ ⟨{z j}, measurableSet_singleton _, rfl⟩]
  have hcoord (j : Fin K) :
      P ((fun ω ↦ Z (n * K + j.1) ω) ⁻¹' {z j}) =
        ENNReal.ofReal (if z j then pVec j else 1 - pVec j) := by
    have hmod : (⟨(n * K + j.1) % K, Nat.mod_lt (n * K + j.1) hK⟩ : Fin K) = j := by
      refine Fin.ext ?_
      dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hpre : (fun ω ↦ Z (n * K + j.1) ω) ⁻¹' {true} = {ω | Z (n * K + j.1) ω = true} := rfl
    cases hzj : z j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcompl : (fun ω ↦ Z (n * K + j.1) ω) ⁻¹' {false} =
          ((fun ω ↦ Z (n * K + j.1) ω) ⁻¹' {true})ᶜ := by
        ext ω; cases Z (n * K + j.1) ω <;> simp
      rw [hcompl, prob_compl_eq_one_sub ((measurableSet_singleton true).preimage (hZ_meas _)),
        hpre, hZ_prob, hmod, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (hp j).1]
    · simp only [↓reduceIte]
      rw [hpre, hZ_prob, hmod]
  simp_rw [hcoord, bernoulliBlockWeight_apply]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro j _
  cases z j
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_nonneg]; exact (hp j).2
  · simp only [↓reduceIte]; exact (hp j).1

/-- Sampled dead-time timer `{D_{ℓK}}_{ℓ ≥ 0}` has the path law of a homogeneous Markov chain on
`Fin (D + 1)` started from `0` with transition matrix `periodTransitionMatrix`. -/
theorem hasLaw_periodTimer_markovChainLaw {Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (pVec : Fin K → ℝ) (isSyn : Bool)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hp : ∀ r : Fin K, pVec r ∈ Set.Icc (0 : ℝ) 1)
    (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hZ_indep : iIndepFun Z P)
    (hZ_prob : ∀ t : ℕ, P {ω | Z t ω = true} = ENNReal.ofReal (pVec ⟨t % K, Nat.mod_lt t hK⟩))
    (hY : ∀ t : ℕ, ∀ᵐ ω ∂P, Y t ω = (G t ω && Z t ω))
    (hG : ∀ t : ℕ, ∀ᵐ ω ∂P,
      G t ω = (if isSyn then synchronousGating K D t else freeRunningGating D t)
        (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) :
    HasLaw
      (fun ω ℓ ↦ (⟨deadTimeTimer D (fun t ↦ Y t ω) (ℓ * K),
        Nat.lt_succ_of_le (deadTimeTimer_le D (fun t ↦ Y t ω) (ℓ * K))⟩ : Fin (D + 1)))
      (markovChainLaw (Measure.dirac (0 : Fin (D + 1)))
        (Matrix.rowStochastic.toKernel
          (IsStochasticMatrix.toRowStochastic
            (isStochasticMatrix_periodTransitionMatrix K D pVec isSyn hp))))
      P := by
  have hStoch := isStochasticMatrix_periodTransitionMatrix K D pVec isSyn hp
  let κ := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hStoch)
  let D_det : ℕ → Ω → Fin (D + 1) := fun ℓ ω ↦ detPeriodTimer K D isSyn (fun t ↦ Z t ω) ℓ
  have hD_det_meas : ∀ ℓ, Measurable (D_det ℓ) := measurable_detPeriodTimer K D isSyn hZ_meas
  have hκ_entry (i j : Fin (D + 1)) :
      κ i {j} = ENNReal.ofReal (periodTransitionMatrix K D pVec isSyn i j) := by
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
      IsStochasticMatrix.coe_toRowStochastic_apply]
  have hLaw_det : HasLaw (fun ω ℓ ↦ D_det ℓ ω)
      (markovChainLaw (Measure.dirac (0 : Fin (D + 1))) κ) P := by
    rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac (0 : Fin (D + 1))) κ
      (fun ℓ ↦ (hD_det_meas ℓ).aemeasurable)]
    intro n
    induction n with
    | zero =>
      intro w
      rw [prefixLaw_singleton_eq_measure (fun ℓ ↦ (hD_det_meas ℓ).aemeasurable) w,
        Fin.prod_univ_zero, mul_one, Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases hw0 : w 0 = 0
      · have huniv : {ω | ∀ i : Fin 1, D_det i.1 ω = w i} = Set.univ := by
          ext ω; simp only [Set.mem_univ, iff_true]
          intro i; rw [Fin.fin_one_eq_zero i, hw0]; rfl
        rw [huniv, measure_univ]; simp [hw0]
      · have hempty : {ω | ∀ i : Fin 1, D_det i.1 ω = w i} = ∅ := by
          ext ω; simp only [Set.mem_empty_iff_false, iff_false]
          intro h; exact hw0 (by simpa [D_det] using (h 0).symm)
        rw [hempty, measure_empty]; simp [Ne.symm hw0]
    | succ n ih =>
      intro w
      rw [prefixLaw_singleton_eq_measure (fun ℓ ↦ (hD_det_meas ℓ).aemeasurable) w]
      let S_past : Finset ℕ := Finset.range (n * K)
      let S_curr : Finset ℕ := Finset.Ico (n * K) ((n + 1) * K)
      have hdisj : Disjoint S_past S_curr := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        simp only [S_past, S_curr, Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega
      let Z_past : Ω → (S_past → Bool) := fun ω s ↦ Z s.1 ω
      let Z_curr : Ω → (Fin K → Bool) := fun ω j ↦ Z (n * K + j.1) ω
      have hZ_curr_meas : Measurable Z_curr := measurable_pi_iff.mpr fun j ↦ hZ_meas _
      have hind_sets : IndepFun Z_past Z_curr P := by
        have hind0 := hZ_indep.indepFun_finset S_past S_curr hdisj hZ_meas
        let toBlock : (S_curr → Bool) → (Fin K → Bool) := fun f j ↦
          f ⟨n * K + j.1, Finset.mem_Ico.mpr
            ⟨Nat.le_add_right _ _, by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _⟩⟩
        exact hind0.comp measurable_id (measurable_of_finite toBlock)
      let A_set : Set (S_past → Bool) := {v | ∀ i : Fin (n + 1),
        detPeriodTimerPrefix K D isSyn i.1 (fun s ↦
          v ⟨s.1, Finset.mem_range.mpr ((Finset.mem_range.mp s.2).trans_le
            (Nat.mul_le_mul_right K (Fin.is_le i)))⟩) = w i.castSucc}
      let B_set : Set (Fin K → Bool) :=
        {z | periodNextTimer K D isSyn (w (Fin.last n).castSucc) z = w (Fin.last (n + 1))}
      have hprefix (ω : Ω) (i : Fin (n + 1)) :
          detPeriodTimerPrefix K D isSyn i.1 (fun s ↦
            Z_past ω ⟨s.1, Finset.mem_range.mpr ((Finset.mem_range.mp s.2).trans_le
              (Nat.mul_le_mul_right K (Fin.is_le i)))⟩) = D_det i.1 ω :=
        (detPeriodTimer_eq_prefix K D isSyn (fun t ↦ Z t ω) i.1).symm
      have hsplit : {ω | ∀ i : Fin (n + 2), D_det i.1 ω = w i} =
          Z_past ⁻¹' A_set ∩ Z_curr ⁻¹' B_set := by
        ext ω
        change (∀ i : Fin (n + 2), D_det i.1 ω = w i) ↔
          (∀ i : Fin (n + 1), detPeriodTimerPrefix K D isSyn i.1 (fun s ↦
            Z_past ω ⟨s.1, Finset.mem_range.mpr ((Finset.mem_range.mp s.2).trans_le
              (Nat.mul_le_mul_right K (Fin.is_le i)))⟩) = w i.castSucc) ∧
          periodNextTimer K D isSyn (w (Fin.last n).castSucc) (Z_curr ω) = w (Fin.last (n + 1))
        simp_rw [hprefix ω]
        refine ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
        · have hn : D_det n ω = w (Fin.last n).castSucc := by simpa using h (Fin.last n).castSucc
          have hn1 : D_det (n + 1) ω = w (Fin.last (n + 1)) := by simpa using h (Fin.last (n + 1))
          rw [← hn1, ← hn]; rfl
        · refine Fin.lastCases ?_ (fun j ↦ h1 j) i
          have hn : D_det n ω = w (Fin.last n).castSucc := by simpa using h1 (Fin.last n)
          change D_det (n + 1) ω = w (Fin.last (n + 1))
          rw [show D_det (n + 1) ω =
            periodNextTimer K D isSyn (D_det n ω) (Z_curr ω) from rfl, hn]
          exact h2
      have hA_eq : Z_past ⁻¹' A_set = {ω | ∀ i : Fin (n + 1), D_det i.1 ω = Fin.init w i} := by
        ext ω
        change (∀ i : Fin (n + 1), detPeriodTimerPrefix K D isSyn i.1 (fun s ↦
          Z_past ω ⟨s.1, Finset.mem_range.mpr ((Finset.mem_range.mp s.2).trans_le
            (Nat.mul_le_mul_right K (Fin.is_le i)))⟩) = w i.castSucc) ↔
          (∀ i : Fin (n + 1), D_det i.1 ω = Fin.init w i)
        simp_rw [hprefix ω]; rfl
      have hB_eq : P (Z_curr ⁻¹' B_set) = κ (w (Fin.last n).castSucc) {w (Fin.last (n + 1))} := by
        let F := Finset.univ.filter (fun z : Fin K → Bool ↦
          periodNextTimer K D isSyn (w (Fin.last n).castSucc) z = w (Fin.last (n + 1)))
        have hunion : Z_curr ⁻¹' B_set = ⋃ z ∈ F, {ω | Z_curr ω = z} := by
          ext ω; simp [B_set, F]
        have hdisj_z : Set.Pairwise (F : Set (Fin K → Bool))
            (Function.onFun Disjoint fun z : Fin K → Bool ↦ {ω | Z_curr ω = z}) :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
        rw [hunion, measure_biUnion_finset hdisj_z
          (fun z _ ↦ (measurableSet_singleton z).preimage hZ_curr_meas)]
        have hterm (z : Fin K → Bool) :
            P {ω | Z_curr ω = z} = ENNReal.ofReal (bernoulliBlockWeight pVec z) :=
          prob_periodBlock_eq hK hp hZ_meas hZ_indep hZ_prob n z
        simp_rw [hterm, hκ_entry, periodTransitionMatrix_apply]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ bernoulliBlockWeight_nonneg hp z),
          Finset.sum_filter]
      rw [hsplit, hind_sets.measure_inter_preimage_eq_mul _ _
        MeasurableSet.of_discrete MeasurableSet.of_discrete, hA_eq,
        ← prefixLaw_singleton_eq_measure (fun ℓ ↦ (hD_det_meas ℓ).aemeasurable) (Fin.init w),
        ih (Fin.init w), hB_eq, Fin.prod_univ_castSucc]
      simp only [Fin.init, Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
      ring
  refine hLaw_det.congr ?_
  filter_upwards [(ae_det_reduction hK isSyn P Z G Y U hY hG).1] with ω hω
  exact funext hω

/-! ### 4. Martingale-Difference Variance Bound and Gating-Frequency Convergence -/

private def periodMartDiff {Ω : Type*} (K D : ℕ) (isSyn : Bool) (pVec : Fin K → ℝ)
    (Z : ℕ → Ω → Bool) (r : Fin K) (m : ℕ) (ω : Ω) : ℝ :=
  boolVal (periodActiveAt K D isSyn (detPeriodTimer K D isSyn (fun t ↦ Z t ω) m) r
    (fun j ↦ Z (m * K + j.1) ω)) -
    phaseGatingMean K D pVec isSyn r (detPeriodTimer K D isSyn (fun t ↦ Z t ω) m)

private lemma measurable_periodMartDiff {Ω : Type*} [MeasurableSpace Ω] (K D : ℕ) (isSyn : Bool)
    (pVec : Fin K → ℝ) {Z : ℕ → Ω → Bool} (hZ : ∀ t, Measurable (Z t)) (r : Fin K) (m : ℕ) :
    Measurable (periodMartDiff K D isSyn pVec Z r m) := by
  have hD := measurable_detPeriodTimer K D isSyn hZ m
  have hZ_blk : Measurable (fun ω (j : Fin K) ↦ Z (m * K + j.1) ω) :=
    measurable_pi_iff.mpr fun j ↦ hZ _
  exact (measurable_boolVal.comp ((measurable_of_finite (fun p : Fin (D + 1) × (Fin K → Bool) ↦
    periodActiveAt K D isSyn p.1 r p.2)).comp (hD.prodMk hZ_blk))).sub
    ((measurable_of_finite (phaseGatingMean K D pVec isSyn r)).comp hD)

private lemma abs_periodMartDiff_le_one {Ω : Type*} (K D : ℕ) (isSyn : Bool) {pVec : Fin K → ℝ}
    (hp : ∀ s : Fin K, pVec s ∈ Set.Icc (0 : ℝ) 1) (Z : ℕ → Ω → Bool) (r : Fin K) (m : ℕ)
    (ω : Ω) :
    |periodMartDiff K D isSyn pVec Z r m ω| ≤ 1 := by
  rw [periodMartDiff]
  exact abs_le.mpr
    ⟨by linarith [boolVal_nonneg (periodActiveAt K D isSyn
        (detPeriodTimer K D isSyn (fun t ↦ Z t ω) m) r (fun j ↦ Z (m * K + j.1) ω)),
      phaseGatingMean_le_one K D hp isSyn r (detPeriodTimer K D isSyn (fun t ↦ Z t ω) m)],
     by linarith [boolVal_le_one (periodActiveAt K D isSyn
        (detPeriodTimer K D isSyn (fun t ↦ Z t ω) m) r (fun j ↦ Z (m * K + j.1) ω)),
      phaseGatingMean_nonneg K D hp isSyn r (detPeriodTimer K D isSyn (fun t ↦ Z t ω) m)]⟩

private lemma abs_boolVal_le_one (b : Bool) : |boolVal b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [boolVal_nonneg b], boolVal_le_one b⟩

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma periodBlock_integral_mul_eq {Ω : Type*} [MeasurableSpace Ω] {K D : ℕ} (hK : 0 < K)
    (isSyn : Bool) {pVec : Fin K → ℝ} (hp : ∀ s : Fin K, pVec s ∈ Set.Icc (0 : ℝ) 1)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Bool}
    (hZ_meas : ∀ t : ℕ, Measurable (Z t)) (hZ_indep : iIndepFun Z P)
    (hZ_prob : ∀ t : ℕ, P {ω | Z t ω = true} = ENNReal.ofReal (pVec ⟨t % K, Nat.mod_lt t hK⟩))
    (r : Fin K) {ℓ v : ℕ} (hℓv : ℓ < v) :
    ∫ ω, periodMartDiff K D isSyn pVec Z r ℓ ω * periodMartDiff K D isSyn pVec Z r v ω ∂P = 0 := by
  let D_det : ℕ → Ω → Fin (D + 1) := fun m ω ↦ detPeriodTimer K D isSyn (fun t ↦ Z t ω) m
  let Z_blk : ℕ → Ω → (Fin K → Bool) := fun m ω j ↦ Z (m * K + j.1) ω
  let Δ := periodMartDiff K D isSyn pVec Z r
  let S_past : Finset ℕ := Finset.range (v * K)
  let S_curr : Finset ℕ := Finset.Ico (v * K) ((v + 1) * K)
  have hdisj : Disjoint S_past S_curr := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
    simp only [S_past, S_curr, Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega
  have hind0 := hZ_indep.indepFun_finset S_past S_curr hdisj hZ_meas
  let toZ_curr : (S_curr → Bool) → (Fin K → Bool) := fun f j ↦
    f ⟨v * K + j.1, Finset.mem_Ico.mpr
      ⟨Nat.le_add_right _ _, by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _⟩⟩
  have hℓK : (ℓ + 1) * K ≤ v * K := Nat.mul_le_mul_right K hℓv
  have hℓK0 : ℓ * K ≤ v * K := Nat.mul_le_mul_right K (Nat.le_of_lt hℓv)
  let pastFn : (S_past → Bool) → ℝ × Fin (D + 1) := fun f ↦
    let dℓ := detPeriodTimerPrefix K D isSyn ℓ
      (fun s ↦ f ⟨s.1, Finset.mem_range.mpr ((Finset.mem_range.mp s.2).trans_le hℓK0)⟩)
    let dv := detPeriodTimerPrefix K D isSyn v f
    let zℓ : Fin K → Bool := fun j ↦
      f ⟨ℓ * K + j.1, Finset.mem_range.mpr
        (lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _) hℓK)⟩
    (boolVal (periodActiveAt K D isSyn dℓ r zℓ) - phaseGatingMean K D pVec isSyn r dℓ, dv)
  have hpast_eq (ω : Ω) : (Δ ℓ ω, D_det v ω) = pastFn (fun s : S_past ↦ Z s.1 ω) := by
    have hdℓ : detPeriodTimerPrefix K D isSyn ℓ (fun s ↦
        Z s.1 ω) = D_det ℓ ω := (detPeriodTimer_eq_prefix K D isSyn (fun t ↦ Z t ω) ℓ).symm
    have hdv : detPeriodTimerPrefix K D isSyn v (fun s ↦
        Z s.1 ω) = D_det v ω := (detPeriodTimer_eq_prefix K D isSyn (fun t ↦ Z t ω) v).symm
    exact Prod.ext (by simp only [pastFn, Δ, periodMartDiff, D_det, hdℓ]) hdv.symm
  have hind_pair : IndepFun (fun ω ↦ (Δ ℓ ω, D_det v ω)) (Z_blk v) P :=
    (hind0.comp (measurable_of_finite pastFn) (measurable_of_finite toZ_curr)).congr
      (Eventually.of_forall fun ω ↦ (hpast_eq ω).symm) (Eventually.of_forall fun _ ↦ rfl)
  have hΔ_meas := measurable_periodMartDiff K D isSyn pVec hZ_meas r
  have hΔ_bd := abs_periodMartDiff_le_one K D isSyn hp Z r
  have hD_meas_v := measurable_detPeriodTimer K D isSyn hZ_meas v
  have hZ_blk_meas_v : Measurable (Z_blk v) := measurable_pi_iff.mpr fun j ↦ hZ_meas _
  have hexpand (ω : Ω) :
      Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r (Z_blk v ω)) =
        ∑ z : Fin K → Bool,
          (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z)) *
            (if Z_blk v ω = z then (1 : ℝ) else 0) := by
    have hsum : ∑ z : Fin K → Bool,
          (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z)) *
            (if Z_blk v ω = z then (1 : ℝ) else 0) =
        ∑ z : Fin K → Bool, if Z_blk v ω = z then
          Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z) else 0 :=
      Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq Finset.univ (Z_blk v ω)]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hterm_int (z : Fin K → Bool) :
      Integrable (fun ω ↦
        (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z)) *
          (if Z_blk v ω = z then (1 : ℝ) else 0)) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact (((hΔ_meas ℓ).mul ((measurable_of_finite
        (fun d ↦ boolVal (periodActiveAt K D isSyn d r z))).comp hD_meas_v)).mul
        ((measurable_of_finite (fun b : Fin K → Bool ↦
          if b = z then (1 : ℝ) else 0)).comp hZ_blk_meas_v)).aestronglyMeasurable
    · have hi : |(if Z_blk v ω = z then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      rw [Real.norm_eq_abs]
      exact abs_mul_le_one (abs_mul_le_one (hΔ_bd ℓ ω) (abs_boolVal_le_one _)) hi
  have hterm_eq (z : Fin K → Bool) :
      ∫ ω, (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z)) *
        (if Z_blk v ω = z then (1 : ℝ) else 0) ∂P =
      ∫ ω, bernoulliBlockWeight pVec z *
        (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z)) ∂P := by
    let f₁ : ℝ × Fin (D + 1) → ℝ := fun q ↦ q.1 * boolVal (periodActiveAt K D isSyn q.2 r z)
    let f₂ : (Fin K → Bool) → ℝ := fun b ↦ if b = z then (1 : ℝ) else 0
    have hf₁_meas : Measurable f₁ := measurable_fst.mul
      ((measurable_of_finite (fun d ↦ boolVal (periodActiveAt K D isSyn d r z))).comp
        measurable_snd)
    have hmul_int :=
      (hind_pair.comp hf₁_meas (measurable_of_finite f₂)).integral_fun_mul_eq_mul_integral
        (hf₁_meas.comp ((hΔ_meas ℓ).prodMk hD_meas_v)).aestronglyMeasurable
        ((measurable_of_finite f₂).comp hZ_blk_meas_v).aestronglyMeasurable
    have hind_val : ∫ ω, (f₂ ∘ Z_blk v) ω ∂P = bernoulliBlockWeight pVec z := by
      have hind_eq : (f₂ ∘ Z_blk v) = (Z_blk v ⁻¹' {z}).indicator (1 : Ω → ℝ) := by
        funext ω; by_cases h : Z_blk v ω = z <;> simp [f₂, h]
      have hpre : Z_blk v ⁻¹' {z} = {ω | (fun j : Fin K ↦ Z (v * K + j.1) ω) = z} := rfl
      rw [hind_eq, integral_indicator_one ((measurableSet_singleton z).preimage hZ_blk_meas_v),
        Measure.real_def, hpre, prob_periodBlock_eq hK hp hZ_meas hZ_indep hZ_prob v z,
        ENNReal.toReal_ofReal (bernoulliBlockWeight_nonneg hp z)]
    calc ∫ ω, (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z)) *
          (if Z_blk v ω = z then (1 : ℝ) else 0) ∂P
      _ = (∫ ω, (f₁ ∘ fun ω ↦ (Δ ℓ ω, D_det v ω)) ω ∂P) * bernoulliBlockWeight pVec z := by
          rw [← hind_val]; exact hmul_int
      _ = ∫ ω, bernoulliBlockWeight pVec z *
          (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z)) ∂P := by
          rw [mul_comm, ← integral_const_mul]; rfl
  have hcross1 :
      ∫ ω, Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r (Z_blk v ω)) ∂P =
        ∫ ω, Δ ℓ ω * phaseGatingMean K D pVec isSyn r (D_det v ω) ∂P := by
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ (fun z _ ↦ hterm_int z)]
    simp_rw [hterm_eq]
    have hsum_int (z : Fin K → Bool) :
        Integrable (fun ω ↦ bernoulliBlockWeight pVec z *
          (Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r z))) P := by
      refine Integrable.const_mul (Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)) _
      · exact ((hΔ_meas ℓ).mul ((measurable_of_finite (fun d ↦
          boolVal (periodActiveAt K D isSyn d r z))).comp hD_meas_v)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact abs_mul_le_one (hΔ_bd ℓ ω) (abs_boolVal_le_one _)
    rw [← integral_finsetSum Finset.univ (fun z _ ↦ hsum_int z)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [phaseGatingMean_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hIntA : Integrable (fun ω ↦ Δ ℓ ω *
      boolVal (periodActiveAt K D isSyn (D_det v ω) r (Z_blk v ω))) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact ((hΔ_meas ℓ).mul (measurable_boolVal.comp ((measurable_of_finite
        (fun p : Fin (D + 1) × (Fin K → Bool) ↦ periodActiveAt K D isSyn p.1 r p.2)).comp
        (hD_meas_v.prodMk hZ_blk_meas_v)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact abs_mul_le_one (hΔ_bd ℓ ω) (abs_boolVal_le_one _)
  have hIntB : Integrable (fun ω ↦ Δ ℓ ω * phaseGatingMean K D pVec isSyn r (D_det v ω)) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact ((hΔ_meas ℓ).mul ((measurable_of_finite (phaseGatingMean K D pVec isSyn r)).comp
        hD_meas_v)).aestronglyMeasurable
    · have hf_bd : |phaseGatingMean K D pVec isSyn r (D_det v ω)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [phaseGatingMean_nonneg K D hp isSyn r (D_det v ω)],
          phaseGatingMean_le_one K D hp isSyn r _⟩
      rw [Real.norm_eq_abs]; exact abs_mul_le_one (hΔ_bd ℓ ω) hf_bd
  have hsub_eq (ω : Ω) : Δ ℓ ω * Δ v ω =
      Δ ℓ ω * boolVal (periodActiveAt K D isSyn (D_det v ω) r (Z_blk v ω)) -
        Δ ℓ ω * phaseGatingMean K D pVec isSyn r (D_det v ω) := by
    dsimp only [Δ]; simp_rw [periodMartDiff]; ring
  change ∫ ω, Δ ℓ ω * Δ v ω ∂P = 0
  simp_rw [hsub_eq]
  rw [integral_sub hIntA hIntB, hcross1, sub_self]

private lemma martingale_diff_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {K D : ℕ}
    (hK : 0 < K) (isSyn : Bool) {pVec : Fin K → ℝ}
    (hp : ∀ s : Fin K, pVec s ∈ Set.Icc (0 : ℝ) 1)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Bool}
    (hZ_meas : ∀ t : ℕ, Measurable (Z t)) (hZ_indep : iIndepFun Z P)
    (hZ_prob : ∀ t : ℕ, P {ω | Z t ω = true} = ENNReal.ofReal (pVec ⟨t % K, Nat.mod_lt t hK⟩))
    (r : Fin K) (L : ℕ) :
    let Δ := periodMartDiff K D isSyn pVec Z r
    Integrable (fun ω ↦ ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2) P ∧
      ∫ ω, ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2 ∂P ≤ (L : ℝ)⁻¹ := by
  intro Δ
  have hΔ_meas := measurable_periodMartDiff K D isSyn pVec hZ_meas r
  have hΔ_bd := abs_periodMartDiff_le_one K D isSyn hp Z r
  have hpair_int (ℓ v : ℕ) : Integrable (fun ω ↦ Δ ℓ ω * Δ v ω) P :=
    Integrable.of_bound ((hΔ_meas ℓ).mul (hΔ_meas v)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_le_one (hΔ_bd ℓ ω) (hΔ_bd v ω))
  have hsum_sq_int : Integrable (fun ω ↦ (∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2) P := by
    have hsum_meas : Measurable (fun ω ↦ ∑ ℓ ∈ Finset.range L, Δ ℓ ω) :=
      Finset.measurable_sum _ fun ℓ _ ↦ hΔ_meas ℓ
    refine Integrable.of_bound (hsum_meas.pow_const 2).aestronglyMeasurable ((L : ℝ) ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    have hle : |∑ ℓ ∈ Finset.range L, Δ ℓ ω| ≤ L :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun ℓ _ ↦ hΔ_bd ℓ ω).trans_eq (by simp))
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hmul : (fun ω ↦ ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2) =
      fun ω ↦ (L : ℝ)⁻¹ ^ 2 * (∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2 := funext fun ω ↦ by ring
  refine ⟨by rw [hmul]; exact hsum_sq_int.const_mul _, ?_⟩
  by_cases hL : L = 0
  · subst hL; simp
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
  rw [hmul, integral_const_mul]
  have hsq_exp : (fun ω ↦ (∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2) =
      fun ω ↦ ∑ ℓ ∈ Finset.range L, ∑ v ∈ Finset.range L, Δ ℓ ω * Δ v ω := by
    funext ω; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.mul_sum _ _ _
  have hsum_eq : ∫ ω, (∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2 ∂P =
      ∑ ℓ ∈ Finset.range L, ∑ v ∈ Finset.range L, ∫ ω, Δ ℓ ω * Δ v ω ∂P := by
    rw [hsq_exp, integral_finsetSum (Finset.range L) fun ℓ _ ↦
      integrable_finsetSum _ fun v _ ↦ hpair_int ℓ v]
    exact Finset.sum_congr rfl fun ℓ _ ↦ integral_finsetSum (Finset.range L) fun v _ ↦ hpair_int ℓ v
  have hle_L : ∫ ω, (∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2 ∂P ≤ L := by
    rw [hsum_eq]
    calc ∑ ℓ ∈ Finset.range L, ∑ v ∈ Finset.range L, ∫ ω, Δ ℓ ω * Δ v ω ∂P
      _ = ∑ ℓ ∈ Finset.range L, ∫ ω, Δ ℓ ω * Δ ℓ ω ∂P := by
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [← Finset.add_sum_erase (Finset.range L) (fun v ↦ ∫ ω, Δ ℓ ω * Δ v ω ∂P) hℓ]
          have hzero : ∑ v ∈ (Finset.range L).erase ℓ, ∫ ω, Δ ℓ ω * Δ v ω ∂P = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            rcases lt_or_gt_of_ne (Finset.mem_erase.mp hv).1 with hlt | hgt
            · have hcomm : (fun ω ↦ Δ ℓ ω * Δ v ω) = fun ω ↦ Δ v ω * Δ ℓ ω :=
                funext fun ω ↦ mul_comm _ _
              rw [hcomm]
              exact periodBlock_integral_mul_eq hK isSyn hp hZ_meas hZ_indep hZ_prob r hlt
            · exact periodBlock_integral_mul_eq hK isSyn hp hZ_meas hZ_indep hZ_prob r hgt
          rw [hzero, add_zero]
      _ ≤ ∑ _ℓ ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ by
          calc ∫ ω, Δ ℓ ω * Δ ℓ ω ∂P ≤ ∫ _ω : Ω, (1 : ℝ) ∂P :=
              integral_mono (hpair_int ℓ ℓ) (integrable_const 1) fun ω ↦ by
                rw [← sq, ← sq_abs]; nlinarith [hΔ_bd ℓ ω, abs_nonneg (Δ ℓ ω)]
            _ = 1 := by simp
      _ = L := by simp
  calc (L : ℝ)⁻¹ ^ 2 * ∫ ω, (∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2 ∂P
    _ ≤ (L : ℝ)⁻¹ ^ 2 * L := mul_le_mul_of_nonneg_left hle_L (sq_nonneg _)
    _ = (L : ℝ)⁻¹ := by field_simp

/-- Pointwise gating-frequency convergence for a single measure `P` under either the free-running
(`isSyn = false`) or synchronous (`isSyn = true`) acquisition scheme. -/
theorem tendstoInProb_schemeGatingFreq {Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (pVec : Fin K → ℝ) (isSyn : Bool)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hpIcc : ∀ r : Fin K, pVec r ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ r : Fin K, pVec r < 1)
    (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hZ_indep : iIndepFun Z P)
    (hZ_prob : ∀ t : ℕ, P {ω | Z t ω = true} = ENNReal.ofReal (pVec ⟨t % K, Nat.mod_lt t hK⟩))
    (hY : ∀ t : ℕ, ∀ᵐ ω ∂P, Y t ω = (G t ω && Z t ω))
    (hG : ∀ t : ℕ, ∀ᵐ ω ∂P,
      G t ω = (if isSyn then synchronousGating K D t else freeRunningGating D t)
        (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω))
    (r : Fin K) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun L : ℕ ↦ P.real {ω |
      ε ≤ |(L : ℝ)⁻¹ * (∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω)) -
        ∑ i : Fin (D + 1),
          (isUnichain_periodTransitionMatrix K D hK pVec isSyn hpIcc hpLt).stationary i *
            phaseGatingMean K D pVec isSyn r i|})
      atTop (𝓝 0) := by
  have hStoch := isStochasticMatrix_periodTransitionMatrix K D pVec isSyn hpIcc
  have hU := isUnichain_periodTransitionMatrix K D hK pVec isSyn hpIcc hpLt
  let κ := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hStoch)
  have hκ : κ.IsUnichain :=
    (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hStoch).mp hU
  let D_det : ℕ → Ω → Fin (D + 1) := fun m ω ↦ detPeriodTimer K D isSyn (fun t ↦ Z t ω) m
  let f_r := phaseGatingMean K D pVec isSyn r
  let γ_r := ∑ i : Fin (D + 1), hU.stationary i * f_r i
  have hD_det_meas : ∀ m, Measurable (D_det m) := measurable_detPeriodTimer K D isSyn hZ_meas
  have hLaw_Y := hasLaw_periodTimer_markovChainLaw K D hK pVec isSyn P hpIcc Z G Y U
    hZ_meas hZ_indep hZ_prob hY hG
  have hred := ae_det_reduction hK isSyn P Z G Y U hY hG
  have hLaw_det : HasLaw (fun ω ℓ ↦ D_det ℓ ω)
      (markovChainLaw (Measure.dirac (0 : Fin (D + 1))) κ) P :=
    hLaw_Y.congr (hred.1.mono fun _ hω ↦ funext fun ℓ ↦ (hω ℓ).symm)
  have hae_visit_all : ∀ᵐ x ∂markovChainLaw (Measure.dirac (0 : Fin (D + 1))) κ,
      ∀ y : Fin (D + 1),
        Tendsto (fun L : ℕ ↦ (visitCount x y L : ℝ) / L) atTop (𝓝 (hU.stationary y)) := by
    rw [ae_all_iff]
    intro y
    filter_upwards [hκ.ae_tendsto_visitCount_div_markovChainLaw
      (Measure.dirac (0 : Fin (D + 1))) y] with x hx
    rw [hU.stationary_eq_toKernel_stationary y]
    rw [show (fun k ↦ x (k + 1)) = (shift (Fin (D + 1)))^[1] x from
      (shift_iterate_eq_reindex 1).symm ▸ rfl] at hx
    exact (tendsto_visitCount_shift_iterate_div_iff x y 1 (hκ.stationary.real {y})).mp hx
  have havg_id (x : ℕ → Fin (D + 1)) (L : ℕ) :
      (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (x ℓ) =
        ∑ y : Fin (D + 1), ((visitCount x y L : ℝ) / L) * f_r y := by
    have hsplit (ℓ : ℕ) : f_r (x ℓ) = ∑ y : Fin (D + 1), if x ℓ = y then f_r y else 0 := by simp
    simp_rw [hsplit]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hterm : ∑ ℓ ∈ Finset.range L, (if x ℓ = y then f_r y else 0) =
        (visitCount x y L : ℝ) * f_r y := by
      have hite (ℓ : ℕ) :
          (if x ℓ = y then f_r y else 0) = (if x ℓ = y then (1 : ℝ) else 0) * f_r y := by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_boole, ← Nat.count_eq_card_filter_range, ← visitCount_eq_count]
    rw [hterm, div_eq_inv_mul]
    ring
  have hae_chain : ∀ᵐ x ∂markovChainLaw (Measure.dirac (0 : Fin (D + 1))) κ,
      Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (x ℓ)) atTop (𝓝 γ_r) := by
    filter_upwards [hae_visit_all] with x hx
    simp_rw [havg_id x]
    simpa [γ_r] using tendsto_finsetSum Finset.univ fun y (_ : y ∈ Finset.univ) ↦
      (hx y).mul (tendsto_const_nhds (x := f_r y))
  have hae_erg : ∀ᵐ ω ∂P,
      Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω)) atTop (𝓝 γ_r) := by
    rw [← hLaw_det.map_eq] at hae_chain
    exact ae_of_ae_map hLaw_det.aemeasurable hae_chain
  have hinm_erg : TendstoInMeasure P
      (fun (L : ℕ) ω ↦ (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω)) atTop (fun _ ↦ γ_r) :=
    tendstoInMeasure_of_tendsto_ae (fun L ↦ (measurable_const.mul (Finset.measurable_sum _
      fun ℓ _ ↦ (measurable_of_finite f_r).comp (hD_det_meas ℓ))).aestronglyMeasurable) hae_erg
  have hprob_erg : Tendsto (fun L : ℕ ↦ P.real {ω |
      ε / 2 ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω) - γ_r|}) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using
      (tendstoInMeasure_iff_measureReal_dist.mp hinm_erg) (ε / 2) (by positivity)
  let Δ := periodMartDiff K D isSyn pVec Z r
  have hprob_mart : Tendsto (fun L : ℕ ↦ P.real {ω |
      ε / 2 ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω|}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun L ↦ ?_)
      (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).div_const ((ε / 2) ^ 2))
    obtain ⟨hInt, hIntLe⟩ :=
      martingale_diff_sq_integral_le hK isSyn hpIcc hZ_meas hZ_indep hZ_prob r L
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ sq_nonneg _) hInt ((ε / 2) ^ 2)
    have hsub : {ω | ε / 2 ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω|} ⊆
        {ω | (ε / 2) ^ 2 ≤ ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2} := fun ω hω ↦ by
      change ε / 2 ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω| at hω
      change (ε / 2) ^ 2 ≤ ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2
      rw [← sq_abs ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω)]
      exact pow_le_pow_left₀ (by positivity) hω 2
    have he2 : 0 < (ε / 2) ^ 2 := by positivity
    calc P.real {ω | ε / 2 ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω|}
      _ ≤ P.real {ω | (ε / 2) ^ 2 ≤ ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2} :=
          measureReal_mono hsub
      _ ≤ (∫ ω, ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω) ^ 2 ∂P) / (ε / 2) ^ 2 :=
          (le_div_iff₀' he2).mpr hmarkov
      _ ≤ (L : ℝ)⁻¹ / (ε / 2) ^ 2 := div_le_div_of_nonneg_right hIntLe (le_of_lt he2)
  have hae_sum (L : ℕ) : ∀ᵐ ω ∂P,
      (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω) - γ_r =
        ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω) - γ_r) +
          (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω := by
    filter_upwards [hred.2] with ω hω
    have hterm : ∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω) =
        ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω) + ∑ ℓ ∈ Finset.range L, Δ ℓ ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [Δ, f_r, D_det]
      rw [periodMartDiff, hω ℓ r]; ring
    rw [hterm, mul_add]; ring
  have hle_union (L : ℕ) :
      P.real {ω | ε ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω) - γ_r|} ≤
        P.real {ω | ε / 2 ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω) - γ_r|} +
          P.real {ω | ε / 2 ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω|} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    rw [Measure.real_def, Measure.real_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae_sum L] with ω hω hge
    change ε ≤ |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω) - γ_r| at hge
    rw [hω] at hge
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω) - γ_r| < ε / 2 :=
      lt_of_not_ge hnot.1
    have h2 : |(L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω| < ε / 2 := lt_of_not_ge hnot.2
    linarith [abs_add_le ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, f_r (D_det ℓ ω) - γ_r)
      ((L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range L, Δ ℓ ω)]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) hle_union ?_
  simpa using hprob_erg.add hprob_mart

/-- Gating-frequency convergence for the free-running (`isSyn = false`) or synchronous
(`isSyn = true`) acquisition scheme over a parameter set `Θ`. -/
theorem isGatingFreqConvergent_scheme {I₀ Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (isSyn : Bool) (Θ : Set (EuclideanSpace ℝ I₀))
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (hpIcc : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r < 1)
    (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hZ : ∀ θ ∈ Θ, iIndepFun Z (P θ) ∧
      ∀ t : ℕ, (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩))
    (hY : ∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω))
    (hG : ∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ),
      G t ω = (if isSyn then synchronousGating K D t else freeRunningGating D t)
        (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) :
    IsGatingFreqConvergent K Θ P G (schemeGatingFreq K D hK p isSyn) := by
  rw [isGatingFreqConvergent_iff]
  intro θ hθ r
  have _ : IsProbabilityMeasure (P θ) := hP θ hθ
  refine ⟨schemeGatingFreq_mem_Icc K D hK p isSyn (hpIcc θ hθ) (hpLt θ hθ) r, fun ε hε ↦ ?_⟩
  rw [schemeGatingFreq_eq K D hK p isSyn (hpIcc θ hθ) (hpLt θ hθ) r]
  exact tendstoInProb_schemeGatingFreq K D hK (p θ) isSyn (P θ) (hpIcc θ hθ) (hpLt θ hθ)
    Z G Y U hZ_meas (hZ θ hθ).1 (hZ θ hθ).2 (hY θ hθ) (hG θ hθ) r ε hε

/-- Free-running acquisition (`freeRunningGating D`) induces a full `IsDEDProcess` without
assuming dead-time compliance or gating-frequency convergence upfront. -/
theorem isDEDProcess_freeRunningGating {I₀ Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (Θ : Set (EuclideanSpace ℝ I₀))
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (hpIcc : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r < 1)
    (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hG_meas : ∀ t : ℕ, Measurable (G t))
    (hY_meas : ∀ t : ℕ, Measurable (Y t))
    (hU_meas : ∀ t : ℕ, Measurable (U t))
    (hZ : ∀ θ ∈ Θ, iIndepFun Z (P θ) ∧
      ∀ t : ℕ, (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩))
    (hY : ∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω))
    (hU : ∀ θ ∈ Θ, ∀ t : ℕ,
      HasLaw (U t) (TauCeti.Probability.uniformMeasure 0 1) (P θ) ∧
      IndepFun (U t) (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) ∧
      ∀ᵐ ω ∂(P θ), G t ω = freeRunningGating D t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) :
    IsDEDProcess K D hK Θ p P Z G Y U (freeRunningGating D)
      (schemeGatingFreq K D hK p false) := by
  rw [isDEDProcess_iff]
  refine ⟨hP, hpIcc, hZ_meas, hG_meas, hY_meas, hU_meas, measurable_freeRunningGating D, hZ, hY,
    fun θ hθ t s hs ↦ deadTime_of_freeRunningGating D (P θ) G Y U
      (fun u ↦ (hU θ hθ u).2.2) t hs,
    hU, isGatingFreqConvergent_scheme K D hK false Θ p P Z G Y U hP hpIcc hpLt hZ_meas hZ hY
      fun θ hθ t ↦ (hU θ hθ t).2.2⟩

/-- Synchronous acquisition (`synchronousGating K D`) induces a full `IsDEDProcess` without
assuming dead-time compliance or gating-frequency convergence upfront. -/
theorem isDEDProcess_synchronousGating {I₀ Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (Θ : Set (EuclideanSpace ℝ I₀))
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (hpIcc : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r < 1)
    (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hG_meas : ∀ t : ℕ, Measurable (G t))
    (hY_meas : ∀ t : ℕ, Measurable (Y t))
    (hU_meas : ∀ t : ℕ, Measurable (U t))
    (hZ : ∀ θ ∈ Θ, iIndepFun Z (P θ) ∧
      ∀ t : ℕ, (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩))
    (hY : ∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω))
    (hU : ∀ θ ∈ Θ, ∀ t : ℕ,
      HasLaw (U t) (TauCeti.Probability.uniformMeasure 0 1) (P θ) ∧
      IndepFun (U t) (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) ∧
      ∀ᵐ ω ∂(P θ), G t ω = synchronousGating K D t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) :
    IsDEDProcess K D hK Θ p P Z G Y U (synchronousGating K D)
      (schemeGatingFreq K D hK p true) := by
  rw [isDEDProcess_iff]
  refine ⟨hP, hpIcc, hZ_meas, hG_meas, hY_meas, hU_meas, measurable_synchronousGating K D, hZ, hY,
    fun θ hθ t s hs ↦ deadTime_of_synchronousGating K D (P θ) G Y U
      (fun u ↦ (hU θ hθ u).2.2) t hs,
    hU, isGatingFreqConvergent_scheme K D hK true Θ p P Z G Y U hP hpIcc hpLt hZ_meas hZ hY
      fun θ hθ t ↦ (hU θ hθ t).2.2⟩

/-- **Proposition A (`prop:gating_frequency_convergence_fr_syn`)**: Whenever `p θ r < 1` for all
`θ ∈ Θ` and phases `r : Fin K`, both the free-running (`freeRunningGating D`) and synchronous
(`synchronousGating K D`) acquisition schemes automatically satisfy the dead-time constraint, are
gating-frequency convergent (`IsGatingFreqConvergent`), and form a valid `IsDEDProcess`. -/
theorem prop_gating_frequency_convergence_fr_syn {I₀ Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (Θ : Set (EuclideanSpace ℝ I₀))
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (hΦ : Φ = freeRunningGating D ∨ Φ = synchronousGating K D)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (hpIcc : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1)
    (hpLt : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r < 1)
    (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hG_meas : ∀ t : ℕ, Measurable (G t))
    (hY_meas : ∀ t : ℕ, Measurable (Y t))
    (hU_meas : ∀ t : ℕ, Measurable (U t))
    (hZ : ∀ θ ∈ Θ, iIndepFun Z (P θ) ∧
      ∀ t : ℕ, (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩))
    (hY : ∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω))
    (hU : ∀ θ ∈ Θ, ∀ t : ℕ,
      HasLaw (U t) (TauCeti.Probability.uniformMeasure 0 1) (P θ) ∧
      IndepFun (U t) (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) ∧
      ∀ᵐ ω ∂(P θ), G t ω = Φ t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) :
    ∃ γ : EuclideanSpace ℝ I₀ → Fin K → ℝ,
      IsGatingFreqConvergent K Θ P G γ ∧
      IsDEDProcess K D hK Θ p P Z G Y U Φ γ := by
  rcases hΦ with rfl | rfl
  · have hded := isDEDProcess_freeRunningGating K D hK Θ p P Z G Y U hP hpIcc hpLt
      hZ_meas hG_meas hY_meas hU_meas hZ hY hU
    exact ⟨schemeGatingFreq K D hK p false, hded.isGatingFreqConvergent, hded⟩
  · have hded := isDEDProcess_synchronousGating K D hK Θ p P Z G Y U hP hpIcc hpLt
      hZ_meas hG_meas hY_meas hU_meas hZ hY hU
    exact ⟨schemeGatingFreq K D hK p true, hded.isGatingFreqConvergent, hded⟩

end Papers.arxiv_2605_23210

end
