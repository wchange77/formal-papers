module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking
   interaction", arXiv:2306.07658v1, https://arxiv.org/abs/2306.07658, DOI:
   https://doi.org/10.3934/mcrf.2024029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Definitions and Analytical Tools for Hegselmann-Krause Models

Shared definitions, weight-function hypotheses, agent/history diameters, solution predicates,
linear Grönwall estimates, and envelope-preservation lemmas supporting both the particle systems
(undelayed and delayed) and the continuum mean-field analysis of Hegselmann-Krause opinion
formation models with attractive-lacking interaction (`arXiv:2306.07658v1`).

## Main declarations

* Influence bounds: `Papers.«arxiv-2306.07658».influenceSupNorm`,
  `Papers.«arxiv-2306.07658».psiMinOnBall`.
* Weight condition `(WF)`: `Papers.«arxiv-2306.07658».IsWFWeight`,
  `Papers.«arxiv-2306.07658».IsWFWeight.strictMono`,
  `Papers.«arxiv-2306.07658».IsWFWeight.tseq_le_mul`,
  `Papers.«arxiv-2306.07658».IsWFWeight.exists_delayed_subseq`.
* Opinion diameters: `Papers.«arxiv-2306.07658».agentDiameter`,
  `Papers.«arxiv-2306.07658».historyDiameter`.
* Solutions and consensus: `Papers.«arxiv-2306.07658».IsUndelayedSol`,
  `Papers.«arxiv-2306.07658».IsDelayedSol`, `Papers.«arxiv-2306.07658».ConvergesToConsensus`,
  `Papers.«arxiv-2306.07658».isDelayedSol_zero_iff_isUndelayedSol`,
  `Papers.«arxiv-2306.07658».convergesToConsensus_of_exp_decay`.
* Analytical estimates: `Papers.«arxiv-2306.07658».exists_unit_inner_eq_norm`,
  `Papers.«arxiv-2306.07658».le_mul_exp_add_integral_of_hasDerivAt_le`,
  `Papers.«arxiv-2306.07658».le_mul_exp_add_const_of_hasDerivAt_le`,
  `Papers.«arxiv-2306.07658».ge_mul_exp_add_const_of_hasDerivAt_ge`,
  `Papers.«arxiv-2306.07658».forall_le_of_deriv_le_strict`.

## Source correspondence

* Section 2–3 standing setup (`\eqref{Knd}`, `\eqref{psi0nd}`, `(WF)`, `\eqref{onoffnd}`,
  `\eqref{onoff}`, Definition `\ref{consensus}`, `\eqref{K}`, `\eqref{psi0}`, `D_n`,
  `\eqref{tnbartau}`) in `main.tex` (`arXiv:2306.07658v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section GeometryHelpers

/-- Any nonzero vector `z` in Euclidean `d`-space admits a unit vector `v` with `⟪z, v⟫ = ‖z‖`. -/
theorem exists_unit_inner_eq_norm {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ ⟪z, v⟫ = ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul]

end GeometryHelpers

section InfluenceBounds

/-- Supremum `K = ‖ψ‖_∞` of an influence function `ψ : ℝ^d × ℝ^d → ℝ`. -/
noncomputable def influenceSupNorm {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range (Function.uncurry ψ))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».influenceSupNorm`. -/
lemma influenceSupNorm_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    influenceSupNorm ψ = sSup (Set.range (Function.uncurry ψ)) := rfl

/-- Pointwise upper bound `ψ y z ≤ influenceSupNorm ψ` for bounded influence functions. -/
theorem psi_le_influenceSupNorm {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K) (y z : EuclideanSpace ℝ (Fin d)) :
    ψ y z ≤ influenceSupNorm ψ := by
  obtain ⟨K, hK⟩ := hψ_bdd
  have hBdd : BddAbove (Set.range (Function.uncurry ψ)) :=
    ⟨K, forall_mem_range.mpr fun p ↦ hK p.1 p.2⟩
  exact le_csSup hBdd ⟨(y, z), rfl⟩

/-- Positivity of `influenceSupNorm ψ` for positive bounded influence functions. -/
theorem influenceSupNorm_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K) :
    0 < influenceSupNorm ψ :=
  (hψ_pos 0 0).trans_le (psi_le_influenceSupNorm hψ_bdd 0 0)

/-- Minimum `min_{|y|, |z| ≤ M} ψ(y, z)` of `ψ` on the product of closed radius-`M` balls. -/
noncomputable def psiMinOnBall {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) : ℝ :=
  sInf ((Function.uncurry ψ) '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) M ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin d)) M))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».psiMinOnBall`. -/
lemma psiMinOnBall_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) :
    psiMinOnBall ψ M = sInf ((Function.uncurry ψ) '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) M ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin d)) M)) := rfl

private lemma isCompact_ball_prod {d : ℕ} (M : ℝ) :
    IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) M ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin d)) M) :=
  (isCompact_closedBall 0 M).prod (isCompact_closedBall 0 M)

/-- Lower bound `psiMinOnBall ψ M ≤ ψ y z` whenever `‖y‖ ≤ M`, `‖z‖ ≤ M`, and `ψ` is
continuous. -/
theorem psiMinOnBall_le {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ)) {M : ℝ}
    {y z : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    psiMinOnBall ψ M ≤ ψ y z := by
  have hcomp : IsCompact ((Function.uncurry ψ) ''
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) M ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin d)) M)) :=
    (isCompact_ball_prod M).image hψ_cont
  exact csInf_le hcomp.bddBelow ⟨(y, z), ⟨mem_closedBall_zero_iff.mpr hy,
    mem_closedBall_zero_iff.mpr hz⟩, rfl⟩

/-- Positivity of `psiMinOnBall ψ M` when `0 ≤ M`, `ψ` is continuous, and `ψ > 0`. -/
theorem psiMinOnBall_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {M : ℝ} (hM : 0 ≤ M) : 0 < psiMinOnBall ψ M := by
  let S := closedBall (0 : EuclideanSpace ℝ (Fin d)) M ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin d)) M
  have hne : S.Nonempty := ⟨(0, 0), mem_closedBall_self hM, mem_closedBall_self hM⟩
  obtain ⟨p, hp_mem, hp⟩ := (isCompact_ball_prod M).exists_isMinOn hne hψ_cont.continuousOn
  have himg_ne : ((Function.uncurry ψ) '' S).Nonempty := ⟨Function.uncurry ψ p, p, hp_mem, rfl⟩
  have hle : Function.uncurry ψ p ≤ psiMinOnBall ψ M :=
    le_csInf himg_ne fun _ ⟨q, hq, hqp⟩ ↦ hqp ▸ hp hq
  exact (hψ_pos p.1 p.2).trans_le hle

/-- Antitonicity of `psiMinOnBall ψ` in the radius `M ≥ 0`. -/
theorem psiMinOnBall_antitone {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ)) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    psiMinOnBall ψ M₂ ≤ psiMinOnBall ψ M₁ := by
  let S₁ := closedBall (0 : EuclideanSpace ℝ (Fin d)) M₁ ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin d)) M₁
  let S₂ := closedBall (0 : EuclideanSpace ℝ (Fin d)) M₂ ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin d)) M₂
  have hne₁ : ((Function.uncurry ψ) '' S₁).Nonempty :=
    ⟨ψ 0 0, (0, 0), ⟨mem_closedBall_self hM₁, mem_closedBall_self hM₁⟩, rfl⟩
  have hsub : (Function.uncurry ψ) '' S₁ ⊆ (Function.uncurry ψ) '' S₂ :=
    image_mono (prod_mono (closedBall_subset_closedBall hM) (closedBall_subset_closedBall hM))
  have hbdd₂ : BddBelow ((Function.uncurry ψ) '' S₂) :=
    ((isCompact_ball_prod M₂).image hψ_cont).bddBelow
  exact csInf_le_csInf hbdd₂ hne₁ hsub

end InfluenceBounds

section WeightCondition

/-- Condition `(WF)` for a continuous weight `α : [0, ∞) → [0, 1]`: there exist `T > 0`,
`αbar > 0`, and a nonnegative sequence `tseq` with `tseq 0 = 0`, `tseq n → ∞`, `tseq n - tseq
(n - 1) ≤ T`, and `αbar ≤ ∫ t in tseq (n - 1)..tseq n, α t` for all `n ≥ 1`. -/
def IsWFWeight (α : ℝ → ℝ) (T : ℝ) (tseq : ℕ → ℝ) (αbar : ℝ) : Prop :=
  ContinuousOn α (Ici 0) ∧ (∀ t ∈ Ici 0, α t ∈ Icc 0 1) ∧ 0 < T ∧ 0 < αbar ∧
    tseq 0 = 0 ∧ Tendsto tseq atTop atTop ∧ (∀ n, 0 ≤ tseq n) ∧
    (∀ n, 1 ≤ n → tseq n - tseq (n - 1) ≤ T) ∧
    (∀ n, 1 ≤ n → αbar ≤ ∫ t in tseq (n - 1)..tseq n, α t)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».IsWFWeight`. -/
lemma isWFWeight_def (α : ℝ → ℝ) (T : ℝ) (tseq : ℕ → ℝ) (αbar : ℝ) :
    IsWFWeight α T tseq αbar = (ContinuousOn α (Ici 0) ∧ (∀ t ∈ Ici 0, α t ∈ Icc 0 1) ∧
      0 < T ∧ 0 < αbar ∧ tseq 0 = 0 ∧ Tendsto tseq atTop atTop ∧ (∀ n, 0 ≤ tseq n) ∧
      (∀ n, 1 ≤ n → tseq n - tseq (n - 1) ≤ T) ∧
      (∀ n, 1 ≤ n → αbar ≤ ∫ t in tseq (n - 1)..tseq n, α t)) := rfl

/-- Characterization of `Papers.«arxiv-2306.07658».IsWFWeight`. -/
@[grind =] lemma isWFWeight_iff (α : ℝ → ℝ) (T : ℝ) (tseq : ℕ → ℝ) (αbar : ℝ) :
    IsWFWeight α T tseq αbar ↔ ContinuousOn α (Ici 0) ∧ (∀ t ∈ Ici 0, α t ∈ Icc 0 1) ∧
      0 < T ∧ 0 < αbar ∧ tseq 0 = 0 ∧ Tendsto tseq atTop atTop ∧ (∀ n, 0 ≤ tseq n) ∧
      (∀ n, 1 ≤ n → tseq n - tseq (n - 1) ≤ T) ∧
      (∀ n, 1 ≤ n → αbar ≤ ∫ t in tseq (n - 1)..tseq n, α t) := Iff.rfl

namespace IsWFWeight

variable {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}

/-- Continuity of `α` on `[0, ∞)`. -/
lemma continuousOn (h : IsWFWeight α T tseq αbar) : ContinuousOn α (Ici 0) := h.1

/-- Nonnegativity of `α` on `[0, ∞)`. -/
lemma nonneg (h : IsWFWeight α T tseq αbar) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ α t := (h.2.1 t ht).1

/-- Upper bound `α t ≤ 1` on `[0, ∞)`. -/
lemma le_one (h : IsWFWeight α T tseq αbar) {t : ℝ} (ht : 0 ≤ t) : α t ≤ 1 := (h.2.1 t ht).2

/-- Positivity of the step bound `T`. -/
lemma T_pos (h : IsWFWeight α T tseq αbar) : 0 < T := h.2.2.1

/-- Positivity of the integral lower bound `αbar`. -/
lemma alphaBar_pos (h : IsWFWeight α T tseq αbar) : 0 < αbar := h.2.2.2.1

/-- Initial time `tseq 0 = 0`. -/
lemma tseq_zero (h : IsWFWeight α T tseq αbar) : tseq 0 = 0 := h.2.2.2.2.1

/-- Divergence `tseq n → ∞`. -/
lemma tendsto (h : IsWFWeight α T tseq αbar) : Tendsto tseq atTop atTop := h.2.2.2.2.2.1

/-- Nonnegativity of every `tseq n`. -/
lemma tseq_nonneg (h : IsWFWeight α T tseq αbar) (n : ℕ) : 0 ≤ tseq n := h.2.2.2.2.2.2.1 n

/-- Step-length upper bound `tseq n - tseq (n - 1) ≤ T` for `n ≥ 1`. -/
lemma step_le (h : IsWFWeight α T tseq αbar) {n : ℕ} (hn : 1 ≤ n) :
    tseq n - tseq (n - 1) ≤ T := h.2.2.2.2.2.2.2.1 n hn

/-- Positive weight integral `αbar ≤ ∫ t in tseq (n - 1)..tseq n, α t` for `n ≥ 1`. -/
lemma integral_ge (h : IsWFWeight α T tseq αbar) {n : ℕ} (hn : 1 ≤ n) :
    αbar ≤ ∫ t in tseq (n - 1)..tseq n, α t := h.2.2.2.2.2.2.2.2 n hn

/-- Positivity of `∫ α` over `[tseq (n - 1), tseq n]` with `α ≥ 0` forces `tseq` to be strictly
increasing. -/
theorem strictMono (h : IsWFWeight α T tseq αbar) : StrictMono tseq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  by_contra hle
  push Not at hle
  have hint_nonneg : 0 ≤ ∫ t in tseq (n + 1)..tseq n, α t :=
    intervalIntegral.integral_nonneg hle fun t ht ↦ h.nonneg ((h.tseq_nonneg (n + 1)).trans ht.1)
  have hint_nonpos : ∫ t in tseq n..tseq (n + 1), α t ≤ 0 := by
    rw [intervalIntegral.integral_symm]; linarith
  have hge := h.integral_ge (n := n + 1) (Nat.succ_pos n)
  simp only [Nat.add_sub_cancel] at hge
  linarith [h.alphaBar_pos]

/-- Upper bound `tseq n ≤ n * T` for all `n : ℕ`. -/
theorem tseq_le_mul (h : IsWFWeight α T tseq αbar) (n : ℕ) : tseq n ≤ n * T := by
  induction n with
  | zero => simp [h.tseq_zero]
  | succ k ih =>
    have hk := h.step_le (n := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hk
    push_cast
    linarith

private lemma alpha_integrableOn_Icc (h : IsWFWeight α T tseq αbar) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn α (Icc a b) :=
  (h.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).integrableOn_Icc

/-- Grouping consecutive `tseq` steps extracts a strictly increasing subsequence `tseq'` with
`tseq' 0 = 0` and `τ ≤ tseq' n - tseq' (n - 1) ≤ T + τ` satisfying `(WF)` with bound `T + τ`. -/
theorem exists_delayed_subseq (h : IsWFWeight α T tseq αbar) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ tseq' : ℕ → ℝ, IsWFWeight α (T + τ) tseq' αbar ∧
      ∀ n, 1 ≤ n → τ ≤ tseq' n - tseq' (n - 1) := by
  classical
  have hnext : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ tseq k + τ ≤ tseq m := fun k ↦ by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (h.tendsto.eventually_ge_atTop (tseq k + τ))
    exact ⟨max M (k + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _),
      hM _ (le_max_left _ _)⟩
  let step : ℕ → ℕ := fun k ↦ Nat.find (hnext k)
  have hstep_gt (k : ℕ) : k < step k := (Nat.find_spec (hnext k)).1
  have hstep_ge (k : ℕ) : tseq k + τ ≤ tseq (step k) := (Nat.find_spec (hnext k)).2
  have hstep_diff (k : ℕ) : tseq (step k) - tseq k ≤ T + τ := by
    by_cases h1 : step k = k + 1
    · have hs := h.step_le (n := k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hs
      rw [h1]; linarith
    · have hk_lt := hstep_gt k
      have hgt : k < step k - 1 := by omega
      have hlt_sub : step k - 1 < step k := Nat.sub_lt (Nat.zero_lt_of_lt hk_lt) Nat.one_pos
      have hfail := Nat.find_min (hnext k) hlt_sub
      push Not at hfail
      have hprev_lt : tseq (step k - 1) < tseq k + τ := hfail hgt
      have hs := h.step_le (n := step k) (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk_lt))
      linarith
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ step k)
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (idx n)
  let tseq' : ℕ → ℝ := fun n ↦ tseq (idx n)
  refine ⟨tseq', ⟨h.continuousOn, h.2.1, add_pos_of_pos_of_nonneg h.T_pos hτ, h.alphaBar_pos,
    h.tseq_zero, h.tendsto.comp hidx_mono.tendsto_atTop, fun n ↦ h.tseq_nonneg (idx n),
    fun n hn ↦ ?_, fun n hn ↦ ?_⟩, fun n hn ↦ ?_⟩
  · cases n with
    | zero => exact absurd hn (by omega)
    | succ k => simpa only [tseq', idx, Nat.add_sub_cancel] using hstep_diff (idx k)
  · cases n with
    | zero => exact absurd hn (by omega)
    | succ k =>
      have hk_lt : idx k + 1 ≤ step (idx k) := hstep_gt (idx k)
      have hle1 : tseq (idx k) ≤ tseq (idx k + 1) := h.strictMono.monotone (Nat.le_succ _)
      have hle2 : tseq (idx k + 1) ≤ tseq (step (idx k)) := h.strictMono.monotone hk_lt
      have hint_nonneg : 0 ≤ ∫ t in tseq (idx k + 1)..tseq (step (idx k)), α t :=
        intervalIntegral.integral_nonneg hle2 fun t ht ↦
          h.nonneg ((h.tseq_nonneg (idx k + 1)).trans ht.1)
      have hint1 := h.alpha_integrableOn_Icc (h.tseq_nonneg (idx k)) (b := tseq (idx k + 1))
      have hint2 := h.alpha_integrableOn_Icc (h.tseq_nonneg (idx k + 1)) (b := tseq (step (idx k)))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (uIcc_of_le hle1 ▸ hint1).intervalIntegrable
        (uIcc_of_le hle2 ▸ hint2).intervalIntegrable
      have hgeo := h.integral_ge (n := idx k + 1) (Nat.succ_pos _)
      simp only [Nat.add_sub_cancel] at hgeo
      dsimp only [tseq', idx]
      simp only [Nat.add_sub_cancel]
      linarith
  · cases n with
    | zero => exact absurd hn (by omega)
    | succ k =>
      dsimp only [tseq', idx]
      simp only [Nat.add_sub_cancel]
      linarith [hstep_ge (idx k)]

end IsWFWeight

end WeightCondition

section Diameters

/-- Instantaneous opinion diameter `d(t) = max_{i, j} ‖x_i(t) - x_j(t)‖`. -/
noncomputable def agentDiameter {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  sSup ((fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖) '' univ)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».agentDiameter`. -/
lemma agentDiameter_def {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    agentDiameter x t = sSup ((fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖) '' univ) := rfl

/-- Nonnegativity of `agentDiameter`. -/
theorem agentDiameter_nonneg {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 ≤ agentDiameter x t :=
  Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _

/-- Pairwise distance bound `‖x i t - x j t‖ ≤ agentDiameter x t`. -/
theorem norm_sub_le_agentDiameter {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin N) :
    ‖x i t - x j t‖ ≤ agentDiameter x t :=
  le_csSup (finite_univ.image _).bddAbove ⟨(i, j), mem_univ _, rfl⟩

/-- Upper bound `agentDiameter x t ≤ r` from pairwise bounds when `0 ≤ r`. -/
theorem agentDiameter_le {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {t r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j : Fin N, ‖x i t - x j t‖ ≤ r) : agentDiameter x t ≤ r :=
  Real.sSup_le (forall_mem_image.2 fun p _ ↦ h p.1 p.2) hr

/-- For `N ≥ 1`, `agentDiameter x t` is attained by some pair `(i, j)`. -/
theorem exists_pair_norm_sub_eq_agentDiameter {d N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∃ i j : Fin N, ‖x i t - x j t‖ = agentDiameter x t := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N × Fin N))
    (fun q : Fin N × Fin N ↦ ‖x q.1 t - x q.2 t‖) Finset.univ_nonempty
  refine ⟨p.1, p.2, le_antisymm (norm_sub_le_agentDiameter x t p.1 p.2) ?_⟩
  exact Real.sSup_le (forall_mem_image.2 fun q _ ↦ hp q (Finset.mem_univ q)) (norm_nonneg _)

/-- Delayed history diameter `max_{i, j} max_{s, r ∈ [S - τ, S]} ‖x_i(s) - x_j(r)‖`. -/
noncomputable def historyDiameter {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ) : ℝ :=
  sSup ((fun q : (Fin N × ℝ) × (Fin N × ℝ) ↦ ‖x q.1.1 q.1.2 - x q.2.1 q.2.2‖) ''
    ((univ ×ˢ Icc (S - τ) S) ×ˢ (univ ×ˢ Icc (S - τ) S)))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».historyDiameter`. -/
lemma historyDiameter_def {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ) :
    historyDiameter x S τ =
      sSup ((fun q : (Fin N × ℝ) × (Fin N × ℝ) ↦ ‖x q.1.1 q.1.2 - x q.2.1 q.2.2‖) ''
        ((univ ×ˢ Icc (S - τ) S) ×ˢ (univ ×ˢ Icc (S - τ) S))) := rfl

/-- Nonnegativity of `historyDiameter`. -/
theorem historyDiameter_nonneg {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ) : 0 ≤ historyDiameter x S τ :=
  Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _

private lemma isCompact_history_prod {N : ℕ} (S τ : ℝ) :
    IsCompact (((univ : Set (Fin N)) ×ˢ Icc (S - τ) S) ×ˢ
      ((univ : Set (Fin N)) ×ˢ Icc (S - τ) S)) :=
  (isCompact_univ.prod isCompact_Icc).prod (isCompact_univ.prod isCompact_Icc)

private lemma continuousOn_history_pair_norm {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (S τ : ℝ)
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S)) :
    ContinuousOn (fun q : (Fin N × ℝ) × (Fin N × ℝ) ↦ ‖x q.1.1 q.1.2 - x q.2.1 q.2.2‖)
      (((univ : Set (Fin N)) ×ˢ Icc (S - τ) S) ×ˢ ((univ : Set (Fin N)) ×ˢ Icc (S - τ) S)) := by
  have h1 : ContinuousOn (fun p : Fin N × ℝ ↦ x p.1 p.2) (univ ×ˢ Icc (S - τ) S) := by
    intro ⟨i, s⟩ hs
    have hcont : ContinuousWithinAt (fun p : Fin N × ℝ ↦ x i p.2) (univ ×ˢ Icc (S - τ) S) (i, s) :=
      (hx i s hs.2).comp continuousWithinAt_snd fun _ hq ↦ hq.2
    refine hcont.congr_of_eventuallyEq ?_ rfl
    have hev : Prod.fst ⁻¹' ({i} : Set (Fin N)) ∈ 𝓝[univ ×ˢ Icc (S - τ) S] (i, s) :=
      nhdsWithin_le_nhds (continuousAt_fst.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl))
    filter_upwards [hev] with q hq
    simp only [mem_preimage, mem_singleton_iff] at hq
    simp [hq]
  exact ((h1.comp continuousOn_fst fun _ hq ↦ (mem_prod.mp hq).1).sub
    (h1.comp continuousOn_snd fun _ hq ↦ (mem_prod.mp hq).2)).norm

/-- Pairwise distance bound `‖x i s - x j r‖ ≤ historyDiameter x S τ` for `s, r ∈ [S - τ, S]`. -/
theorem norm_sub_le_historyDiameter {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ : ℝ}
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S))
    {i j : Fin N} {s r : ℝ} (hs : s ∈ Icc (S - τ) S) (hr : r ∈ Icc (S - τ) S) :
    ‖x i s - x j r‖ ≤ historyDiameter x S τ := by
  have hcomp := (isCompact_history_prod (N := N) S τ).image_of_continuousOn
    (continuousOn_history_pair_norm S τ hx)
  exact le_csSup hcomp.bddAbove ⟨((i, s), (j, r)), ⟨⟨mem_univ i, hs⟩, ⟨mem_univ j, hr⟩⟩, rfl⟩

/-- Upper bound `historyDiameter x S τ ≤ M` from pairwise bounds when `0 ≤ M`. -/
theorem historyDiameter_le {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j : Fin N, ∀ s ∈ Icc (S - τ) S, ∀ r ∈ Icc (S - τ) S, ‖x i s - x j r‖ ≤ M) :
    historyDiameter x S τ ≤ M :=
  Real.sSup_le (forall_mem_image.2 fun q hq ↦ h q.1.1 q.2.1 q.1.2 hq.1.2 q.2.2 hq.2.2) hM

/-- For `N ≥ 1`, `τ ≥ 0`, and continuous curves on `[S - τ, S]`, `historyDiameter x S τ` is
attained by some `i, j` and `s, r ∈ [S - τ, S]`. -/
theorem exists_mem_norm_sub_eq_historyDiameter {d N : ℕ} (hN : 1 ≤ N)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ : ℝ} (hτ : 0 ≤ τ)
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S)) :
    ∃ i j : Fin N, ∃ s ∈ Icc (S - τ) S, ∃ r ∈ Icc (S - τ) S,
      ‖x i s - x j r‖ = historyDiameter x S τ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let i₀ := Classical.arbitrary (Fin N)
  have hS_ne : (((univ : Set (Fin N)) ×ˢ Icc (S - τ) S) ×ˢ
      ((univ : Set (Fin N)) ×ˢ Icc (S - τ) S)).Nonempty :=
    ⟨((i₀, S), (i₀, S)), ⟨⟨mem_univ _, sub_le_self S hτ, le_rfl⟩,
      ⟨mem_univ _, sub_le_self S hτ, le_rfl⟩⟩⟩
  obtain ⟨q, hq, hq_max⟩ := (isCompact_history_prod (N := N) S τ).exists_isMaxOn hS_ne
    (continuousOn_history_pair_norm S τ hx)
  refine ⟨q.1.1, q.2.1, q.1.2, hq.1.2, q.2.2, hq.2.2, le_antisymm
    (norm_sub_le_historyDiameter hx hq.1.2 hq.2.2) ?_⟩
  exact Real.sSup_le (forall_mem_image.2 fun p hp ↦ hq_max hp) (norm_nonneg _)

/-- Comparison `agentDiameter x S ≤ historyDiameter x S τ` for `τ ≥ 0`. -/
theorem agentDiameter_le_historyDiameter {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ : ℝ} (hτ : 0 ≤ τ)
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S)) :
    agentDiameter x S ≤ historyDiameter x S τ := by
  refine agentDiameter_le (historyDiameter_nonneg x S τ) fun i j ↦ ?_
  have hS : S ∈ Icc (S - τ) S := ⟨sub_le_self S hτ, le_rfl⟩
  exact norm_sub_le_historyDiameter hx hS hS

/-- Specialization at zero delay: `historyDiameter x S 0 = agentDiameter x S`. -/
@[simp, grind =] theorem historyDiameter_zero_delay {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S : ℝ) :
    historyDiameter x S 0 = agentDiameter x S := by
  simp only [historyDiameter, agentDiameter, sub_zero, Icc_self]
  congr 1
  ext r
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_singleton_iff, Prod.exists]
  constructor
  · rintro ⟨i, s, j, t, ⟨rfl, rfl⟩, rfl⟩; exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩; exact ⟨i, S, j, S, ⟨rfl, rfl⟩, rfl⟩

end Diameters

section Solutions

/-- Classical solution `x : Fin N → ℝ → ℝ^d` to the undelayed Hegselmann-Krause model
`\eqref{onoffnd}`–`\eqref{incondnd}` on `[0, ∞)` with communication weight
`α(t) ψ(x_i, x_j)/(N-1)`. -/
def IsUndelayedSol {d N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, x i 0 = x₀ i) ∧ (∀ i, ContinuousOn (x i) (Ici 0)) ∧
    (∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
      (((N : ℝ) - 1)⁻¹ • ∑ j : Fin N, (α t * ψ (x i t) (x j t)) • (x j t - x i t)) t)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».IsUndelayedSol`. -/
lemma isUndelayedSol_def {d N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsUndelayedSol ψ α x₀ x = ((∀ i, x i 0 = x₀ i) ∧ (∀ i, ContinuousOn (x i) (Ici 0)) ∧
      (∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
        (((N : ℝ) - 1)⁻¹ • ∑ j : Fin N, (α t * ψ (x i t) (x j t)) • (x j t - x i t)) t)) := rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».IsUndelayedSol`. -/
@[grind =] lemma isUndelayedSol_iff {d N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsUndelayedSol ψ α x₀ x ↔ (∀ i, x i 0 = x₀ i) ∧ (∀ i, ContinuousOn (x i) (Ici 0)) ∧
      (∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
        (((N : ℝ) - 1)⁻¹ • ∑ j : Fin N, (α t * ψ (x i t) (x j t)) • (x j t - x i t)) t) :=
  Iff.rfl

namespace IsUndelayedSol

variable {d N : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {α : ℝ → ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
  {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}

/-- Initial condition `x i 0 = x₀ i`. -/
lemma init (hx : IsUndelayedSol ψ α x₀ x) (i : Fin N) : x i 0 = x₀ i := hx.1 i

/-- Continuity of `x i` on `[0, ∞)`. -/
lemma continuousOn (hx : IsUndelayedSol ψ α x₀ x) (i : Fin N) :
    ContinuousOn (x i) (Ici 0) := hx.2.1 i

/-- ODE derivative identity for `x i` on `(0, ∞)`. -/
lemma hasDerivAt (hx : IsUndelayedSol ψ α x₀ x) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (x i)
      (((N : ℝ) - 1)⁻¹ • ∑ j : Fin N, (α t * ψ (x i t) (x j t)) • (x j t - x i t)) t :=
  hx.2.2 i t ht

end IsUndelayedSol

/-- Classical solution `x : Fin N → ℝ → ℝ^d` to the delayed Hegselmann-Krause model
`\eqref{onoff}`–`\eqref{incond}` with delay `τ`, matching `x₀` on `[-τ, 0]`. -/
def IsDelayedSol {d N : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, EqOn (x i) (x₀ i) (Icc (-τ) 0)) ∧ (∀ i, ContinuousOn (x i) (Ici (-τ))) ∧
    (∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
      (((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        (α t * ψ (x i t) (x j (t - τ))) • (x j (t - τ) - x i t)) t)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».IsDelayedSol`. -/
lemma isDelayedSol_def {d N : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDelayedSol τ ψ α x₀ x = ((∀ i, EqOn (x i) (x₀ i) (Icc (-τ) 0)) ∧
      (∀ i, ContinuousOn (x i) (Ici (-τ))) ∧
      (∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
        (((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i,
          (α t * ψ (x i t) (x j (t - τ))) • (x j (t - τ) - x i t)) t)) := rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».IsDelayedSol`. -/
@[grind =] lemma isDelayedSol_iff {d N : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDelayedSol τ ψ α x₀ x ↔ (∀ i, EqOn (x i) (x₀ i) (Icc (-τ) 0)) ∧
      (∀ i, ContinuousOn (x i) (Ici (-τ))) ∧
      (∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
        (((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i,
          (α t * ψ (x i t) (x j (t - τ))) • (x j (t - τ) - x i t)) t) := Iff.rfl

namespace IsDelayedSol

variable {d N : ℕ} {τ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {α : ℝ → ℝ} {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}

/-- Agreement of `x i` with `x₀ i` on `[-τ, 0]`. -/
lemma eqOn (hx : IsDelayedSol τ ψ α x₀ x) (i : Fin N) :
    EqOn (x i) (x₀ i) (Icc (-τ) 0) := hx.1 i

/-- Evaluation `x i 0 = x₀ i 0` when `0 ≤ τ`. -/
lemma apply_zero (hτ : 0 ≤ τ) (hx : IsDelayedSol τ ψ α x₀ x) (i : Fin N) :
    x i 0 = x₀ i 0 :=
  hx.eqOn i ⟨neg_nonpos.mpr hτ, le_rfl⟩

/-- Continuity of `x i` on `[-τ, ∞)`. -/
lemma continuousOn (hx : IsDelayedSol τ ψ α x₀ x) (i : Fin N) :
    ContinuousOn (x i) (Ici (-τ)) := hx.2.1 i

/-- RFDE derivative identity for `x i` on `(0, ∞)`. -/
lemma hasDerivAt (hx : IsDelayedSol τ ψ α x₀ x) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (x i)
      (((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        (α t * ψ (x i t) (x j (t - τ))) • (x j (t - τ) - x i t)) t :=
  hx.2.2 i t ht

end IsDelayedSol

/-- Specialization equivalence at `τ = 0`: `IsDelayedSol 0 ψ α x₀ x` coincides with
`IsUndelayedSol ψ α (fun i ↦ x₀ i 0) x`. -/
theorem isDelayedSol_zero_iff_isUndelayedSol {d N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDelayedSol 0 ψ α x₀ x ↔ IsUndelayedSol ψ α (fun i ↦ x₀ i 0) x := by
  have hsum (i : Fin N) (t : ℝ) :
      (∑ j ∈ Finset.univ.erase i, (α t * ψ (x i t) (x j (t - 0))) • (x j (t - 0) - x i t)) =
        ∑ j : Fin N, (α t * ψ (x i t) (x j t)) • (x j t - x i t) := by
    simp only [sub_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, smul_zero, zero_add]
  simp only [isDelayedSol_iff, isUndelayedSol_iff, neg_zero, Icc_self, eqOn_singleton]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun t ↦
    forall_congr' fun _ ↦ ?_))
  rw [hsum i t]

/-- Convergence to consensus: `agentDiameter x t → 0` as `t → ∞`. -/
def ConvergesToConsensus {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (agentDiameter x) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».ConvergesToConsensus`. -/
lemma convergesToConsensus_def {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ConvergesToConsensus x = Tendsto (agentDiameter x) atTop (𝓝 0) := rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».ConvergesToConsensus`. -/
@[grind =] lemma convergesToConsensus_iff {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ConvergesToConsensus x ↔ Tendsto (agentDiameter x) atTop (𝓝 0) := Iff.rfl

/-- Exponential decay of `agentDiameter x` yields `ConvergesToConsensus x`. -/
theorem convergesToConsensus_of_exp_decay {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {A γ s : ℝ} (hγ : 0 < γ)
    (hdec : ∀ t ≥ 0, agentDiameter x t ≤ A * Real.exp (-(γ * (t - s)))) :
    ConvergesToConsensus x := by
  rw [convergesToConsensus_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun t ↦ agentDiameter_nonneg x t)
    (eventually_ge_atTop 0 |>.mono hdec)
  have hexp : Tendsto (fun t : ℝ ↦ -(γ * (t - s))) atTop atBot :=
    tendsto_neg_atBot_iff.mpr ((tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop
      hγ)
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hexp).const_mul A

end Solutions

section GronwallAndEnvelope

/-- Integral Grönwall inequality on `[a, b]` using `ContinuousOn` on `[a, b]` and `HasDerivAt`
only on the open interior `(a, b)`, so right-endpoint/initial-time ODE regularity suffices. -/
theorem le_mul_exp_add_integral_of_hasDerivAt_le {f f' h : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hh_cont : ContinuousOn h (Icc a b))
    (hle : ∀ t ∈ Ioo a b, f' t ≤ -K * f t + h t) :
    ∀ t ∈ Icc a b,
      f t ≤ Real.exp (-(K * (t - a))) * f a + ∫ s in a..t, Real.exp (-(K * (t - s))) * h s := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * h s
  have hg_cont : ContinuousOn g (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).mul hh_cont
  have hg_int : IntegrableOn g (Icc a b) := hg_cont.integrableOn_Icc
  let Q : ℝ → ℝ := fun s ↦ ∫ r in a..s, g r
  have hQ_cont : ContinuousOn Q (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hg_int)
    rwa [uIcc_of_le hab] at hp
  let P : ℝ → ℝ := fun s ↦ Real.exp (K * s) * f s - Q s
  have hP_cont : ContinuousOn P (Icc a b) :=
    ((Continuous.continuousOn (by fun_prop)).mul hf_cont).sub hQ_cont
  have hP_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt P (Real.exp (K * s) * (f' s + K * f s - h s)) s := fun s hs ↦ by
    have hmem : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hsub : uIcc a s ⊆ Icc a b := uIcc_of_le hs.1.le ▸ Icc_subset_Icc_right hs.2.le
    have hQs : HasDerivAt Q (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_int.mono_set hsub).intervalIntegrable
        ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hg_cont.continuousAt hmem)
    have hExp : HasDerivAt (fun r ↦ Real.exp (K * r)) (K * Real.exp (K * s)) s := by
      simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using
        ((hasDerivAt_id s).const_mul K).exp
    have hProd := (hExp.mul (hf_deriv s hs)).sub hQs
    refine hProd.congr_deriv ?_
    dsimp only [g]
    ring
  have hP_anti : AntitoneOn P (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hP_cont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hP_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hP_deriv s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs])
  intro t ht
  have hPt : P t ≤ P a := hP_anti ⟨le_rfl, hab⟩ ht ht.1
  have hPa : P a = Real.exp (K * a) * f a := by simp [P, Q]
  have hmul : Real.exp (K * t) * f t ≤ Real.exp (K * a) * f a + ∫ r in a..t, g r := by
    linarith [hPt]
  have hpos : 0 < Real.exp (-(K * t)) := Real.exp_pos _
  have hstep := mul_le_mul_of_nonneg_left hmul hpos.le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_add,
    ← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_const_mul] at hstep
  refine hstep.trans_eq ?_
  have hexp1 : Real.exp (-(K * t) + K * a) = Real.exp (-(K * (t - a))) := by
    congr 1; ring
  have hexp2 : (∫ r in a..t, Real.exp (-(K * t)) * g r) =
      ∫ r in a..t, Real.exp (-(K * (t - r))) * h r := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hexp1, hexp2]

private lemma integral_exp_neg_mul_sub (K a t : ℝ) :
    ∫ s in a..t, Real.exp (-(K * (t - s))) * K = 1 - Real.exp (-(K * (t - a))) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hint : ∫ s in a..t, Real.exp (-(K * (t - s))) * K =
        Real.exp (-(K * t)) * ((∫ s in a..t, Real.exp (K * s)) * K) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hint, intervalIntegral.integral_comp_mul_left Real.exp hK, integral_exp, smul_eq_mul]
    rw [show K⁻¹ * (Real.exp (K * t) - Real.exp (K * a)) * K =
        Real.exp (K * t) - Real.exp (K * a) by field_simp,
      mul_sub, ← Real.exp_add, ← Real.exp_add]
    simp only [show -(K * t) + K * t = 0 by ring, Real.exp_zero]
    congr 2; ring

/-- Constant-forcing upper Grönwall bound: if `f' t ≤ K * (M - f t)` on `(a, b)`, then
`f t ≤ exp(-K(t - a)) * f a + (1 - exp(-K(t - a))) * M` on `[a, b]`. -/
theorem le_mul_exp_add_const_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b K M : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ K * (M - f t)) :
    ∀ t ∈ Icc a b,
      f t ≤ Real.exp (-(K * (t - a))) * f a + (1 - Real.exp (-(K * (t - a)))) * M := by
  have hgr := le_mul_exp_add_integral_of_hasDerivAt_le hab hf_cont hf_deriv
    (continuousOn_const (c := K * M)) (f' := f') (K := K) (fun t ht ↦ by linarith [hle t ht])
  intro t ht
  refine (hgr t ht).trans_eq ?_
  have hint : (∫ s in a..t, Real.exp (-(K * (t - s))) * (K * M)) =
      (∫ s in a..t, Real.exp (-(K * (t - s))) * K) * M := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint, integral_exp_neg_mul_sub]

/-- Constant-forcing lower Grönwall bound: if `K * (m - f t) ≤ f' t` on `(a, b)`, then
`exp(-K(t - a)) * f a + (1 - exp(-K(t - a))) * m ≤ f t` on `[a, b]`. -/
theorem ge_mul_exp_add_const_of_hasDerivAt_ge {f f' : ℝ → ℝ} {a b K m : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hge : ∀ t ∈ Ioo a b, K * (m - f t) ≤ f' t) :
    ∀ t ∈ Icc a b,
      Real.exp (-(K * (t - a))) * f a + (1 - Real.exp (-(K * (t - a)))) * m ≤ f t := by
  have hup := le_mul_exp_add_const_of_hasDerivAt_le hab hf_cont.neg
    (fun t ht ↦ (hf_deriv t ht).neg) (K := K) (M := -m) (f' := fun t ↦ -f' t)
    (fun t ht ↦ by
      change -f' t ≤ K * (-m - -f t)
      linarith [hge t ht])
  intro t ht
  have ht' := hup t ht
  change -f t ≤ Real.exp (-(K * (t - a))) * (-f a) + (1 - Real.exp (-(K * (t - a)))) * (-m) at ht'
  linarith

/-- Envelope preservation via `K^ε` continuity-Grönwall contradiction: if `0 ≤ K`, `f i S ≤ M`,
and whenever `f < M + ε` strictly on `[S, b)` we have `f' i t ≤ K * (M + ε - f i t)` on `(S, b)`,
then `f i t ≤ M` for all `t ≥ S` and all `i`. -/
theorem forall_le_of_deriv_le_strict {N : ℕ} (hN : 1 ≤ N)
    {f f' : Fin N → ℝ → ℝ} {S K M : ℝ} (hK : 0 ≤ K)
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici S))
    (hf_deriv : ∀ i, ∀ t ∈ Ioi S, HasDerivAt (f i) (f' i t) t)
    (hf_init : ∀ i, f i S ≤ M)
    (hstep : ∀ ε > 0, ∀ b > S, (∀ j, ∀ r ∈ Ico S b, f j r < M + ε) →
      ∀ i, ∀ t ∈ Ioo S b, f' i t ≤ K * (M + ε - f i t)) :
    ∀ i, ∀ t ≥ S, f i t ≤ M := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hstrict (ε : ℝ) (hε : 0 < ε) : ∀ i, ∀ t ≥ S, f i t < M + ε := by
    let U : Set ℝ := {b : ℝ | S < b ∧ ∀ j, ∀ s ∈ Ico S b, f j s < M + ε}
    have hcont_pos : ∀ (t₀ : ℝ), S ≤ t₀ → (∀ j, f j t₀ < M + ε) →
        ∃ δ > 0, ∀ j, ∀ s ∈ Ico t₀ (t₀ + δ), f j s < M + ε := fun t₀ ht₀ hft₀ ↦ by
      have hδj : ∀ j : Fin N, ∃ δ > 0, ∀ s ∈ Ico t₀ (t₀ + δ), f j s < M + ε := fun j ↦ by
        obtain ⟨δ, hδ, hsub⟩ := Metric.continuousWithinAt_iff.mp ((hf_cont j) t₀ ht₀)
          (M + ε - f j t₀) (sub_pos.mpr (hft₀ j))
        refine ⟨δ, hδ, fun s hs ↦ ?_⟩
        have hdist : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        have hf_dist := hsub (ht₀.trans hs.1) hdist
        rw [Real.dist_eq] at hf_dist
        linarith [(abs_lt.mp hf_dist).2]
      choose δ hδ_pos hδ_sub using hδj
      let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδ_pos j
      refine ⟨δ₀, hδ₀_pos, fun j s hs ↦ hδ_sub j s ⟨hs.1, hs.2.trans_le ?_⟩⟩
      linarith [Finset.inf'_le δ (Finset.mem_univ j)]
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hcont_pos S le_rfl fun j ↦ (hf_init j).trans_lt (by linarith)
    have hU_ne : U.Nonempty := ⟨S + δ₀, by linarith, hδ₀_sub⟩
    have hU_unbdd : ¬ BddAbove U := by
      intro hbdd
      let b : ℝ := sSup U
      have hSb_lt : S < b :=
        (by linarith : S < S + δ₀).trans_le (le_csSup hbdd ⟨by linarith, hδ₀_sub⟩)
      have hb_strict : ∀ j, ∀ r ∈ Ico S b, f j r < M + ε := fun j r hr ↦ by
        obtain ⟨u, huU, hru⟩ := exists_lt_of_lt_csSup hU_ne hr.2
        exact huU.2 j r ⟨hr.1, hru⟩
      have hb_gr : ∀ i, f i b ≤ M + ε - ε * Real.exp (-(K * (b - S))) := fun i ↦ by
        have hgr := le_mul_exp_add_const_of_hasDerivAt_le hSb_lt.le
          ((hf_cont i).mono Icc_subset_Ici_self)
          (fun t ht ↦ hf_deriv i t ht.1)
          (hstep ε hε b hSb_lt hb_strict i) b ⟨hSb_lt.le, le_rfl⟩
        have hlin := mul_le_mul_of_nonneg_left (hf_init i) (Real.exp_nonneg (-(K * (b - S))))
        have hexp_le : 0 ≤ 1 - Real.exp (-(K * (b - S))) := by
          rw [sub_nonneg, Real.exp_le_one_iff]
          nlinarith [hK, hSb_lt]
        linarith
      have hb_lt : ∀ j, f j b < M + ε := fun j ↦
        (hb_gr j).trans_lt <| sub_lt_self _ (mul_pos hε (Real.exp_pos _))
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hcont_pos b hSb_lt.le hb_lt
      have hb1_mem : b + δ₁ ∈ U := ⟨by linarith, fun j r hr ↦ by
        rcases lt_or_ge r b with hrb | hbr
        · exact hb_strict j r ⟨hr.1, hrb⟩
        · exact hδ₁_sub j r ⟨hbr, hr.2⟩⟩
      linarith [le_csSup hbdd hb1_mem]
    intro i t ht
    rw [not_bddAbove_iff] at hU_unbdd
    obtain ⟨b, hbU, htb⟩ := hU_unbdd t
    exact hbU.2 i t ⟨ht, htb⟩
  intro i t ht
  exact le_of_forall_pos_lt_add fun ε hε ↦ hstrict ε hε i t ht

end GronwallAndEnvelope

end Papers.arxiv_2306_07658
