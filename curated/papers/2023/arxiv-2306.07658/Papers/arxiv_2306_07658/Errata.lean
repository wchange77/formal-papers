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

public import Papers.arxiv_2306_07658.Continuum
public import Papers.arxiv_2306_07658.Undelayed

import PaperLib.Analysis.ODE.RetardedEquation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.MeasureTheory.Measure.Support

/-!
# Counterexamples Witnessing Source Discrepancies in `arXiv:2306.07658v1`

Formal counterexamples on genuine Euclidean and `1`-Wasserstein carriers satisfying all standing
assumptions of Continelli and Pignotti, *Convergence to consensus results for Hegselmann-Krause
type models with attractive-lacking interaction* (`arXiv:2306.07658v1`), witnessing the
mathematical discrepancies documented in `README.md#formalization-notes`:

* `Papers.«arxiv-2306.07658».Errata.erratum_section3_one_step_history_bound`: counterexample to the
  unconditional one-step inequality `\eqref{n+1gen}` (`main.tex:545–547`) when `τ > t_{n+1} - t_n`
  (repaired in `historyDiameter_tseq_succ_le_weighted_sum` by requiring
  `τ ≤ tseq (n + 1) - tseq n`).
* `Papers.«arxiv-2306.07658».Errata.erratum_section3_consgen_time_shift`: counterexample to the
  unconditional delay shift `3T - τ` in Theorem `\ref{consgen}` (`\eqref{estgen}`,
  `main.tex:416–423`) under `(WF)` alone when `τ > 3T` (repaired in `delayed_exp_decay` with
  shift `3T + 2τ`, and in `delayed_exp_decay_of_step_lb` with shift `3T - τ` under
  `\eqref{tnbartau}`).
* `Papers.«arxiv-2306.07658».Errata.erratum_section4_time_shift`: counterexample to the unshifted
  exponential factor `e^{-Ct}` in the Section 4 continuum theorem (`main.tex:798–805`) when `α`
  vanishes on `[0, 1]` under `(WF)`.
* `Papers.«arxiv-2306.07658».Errata.erratum_section4_slice_diameter`: counterexample to the
  slice-wise initial bound `\max_{s ∈ [-τ, 0]} d_X(g_s)` in the Section 4 continuum theorem
  (`main.tex:798–805`), showing `d_X(μ_1) > \sup_{s ∈ [-τ, 0]} d_X(g_s)` even when every slice
  `g_s` has diameter `2` (repaired in `continuum_exp_decay` using `historySupportDiameter`).

## Source correspondence

* Section 3 (`Theorem \ref{consgen}`, `\eqref{estgen}`, `\eqref{n+1gen}`) and Section 4
  (`main.tex:798–805`) in `main.tex` (`arXiv:2306.07658v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_07658.Errata

section DiscreteCounterexamples

private noncomputable def e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

private lemma inner_e₀_self : ⟪e₀, e₀⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e₀, one_pow]

private lemma eq_inner_e₀_smul (w : EuclideanSpace ℝ (Fin 1)) : w = ⟪w, e₀⟫ • e₀ := by
  ext i
  fin_cases i
  simp [e₀, PiLp.inner_apply]

private lemma isWFWeight_one_unit :
    IsWFWeight (fun _ : ℝ ↦ (1 : ℝ)) 1 (fun n : ℕ ↦ (n : ℝ)) 1 := by
  rw [isWFWeight_iff]
  refine ⟨continuousOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, zero_lt_one, zero_lt_one,
    by simp, tendsto_natCast_atTop_atTop, fun n ↦ Nat.cast_nonneg n, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [Nat.cast_sub hn, Nat.cast_one]; linarith
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
    linarith

private lemma isRetardedLipschitz_const_unit {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    ODE.IsRetardedLipschitz
      (fun φ : ℝ → Fin N → EuclideanSpace ℝ (Fin 1) ↦
        fun i : Fin N ↦ (((N : ℝ) - 1)⁻¹ •
          ∑ j ∈ Finset.univ.erase i, ((1 : ℝ) * (1 : ℝ)) • (φ (-τ) j - φ 0 i)))
      τ 2 := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨by norm_num, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hsup0 := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
    (⟨neg_nonpos.2 hτ.le, le_rfl⟩ : (0 : ℝ) ∈ Icc (-τ) 0)
  have hsupτ := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
    (⟨le_rfl, neg_nonpos.2 hτ.le⟩ : (-τ) ∈ Icc (-τ) 0)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _))).2
    fun i ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN1.le), ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖((1 : ℝ) * 1) • (φ₁ (-τ) j - φ₁ 0 i) - ((1 : ℝ) * 1) • (φ₂ (-τ) j - φ₂ 0 i)‖ ≤
        2 * ODE.historySupNorm τ (φ₁ - φ₂) := fun j _ ↦ by
    simp only [mul_one, one_smul]
    rw [show (φ₁ (-τ) j - φ₁ 0 i) - (φ₂ (-τ) j - φ₂ 0 i) =
      (φ₁ (-τ) j - φ₂ (-τ) j) - (φ₁ 0 i - φ₂ 0 i) by abel]
    have h1 := (norm_le_pi_norm ((φ₁ - φ₂) (-τ)) j).trans hsupτ
    have h2 := (norm_le_pi_norm ((φ₁ - φ₂) 0) i).trans hsup0
    rw [Pi.sub_apply, Pi.sub_apply] at h1 h2
    exact (norm_sub_le _ _).trans (by linarith)
  have hsum := (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]))
  have hcard : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcard] at hsum
  calc ((N : ℝ) - 1)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
        (((1 : ℝ) * 1) • (φ₁ (-τ) j - φ₁ 0 i) - ((1 : ℝ) * 1) • (φ₂ (-τ) j - φ₂ 0 i))‖
    _ ≤ ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) * (2 * ODE.historySupNorm τ (φ₁ - φ₂))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN1.le)
    _ = 2 * ODE.historySupNorm τ (φ₁ - φ₂) := by
        rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]

/-- Counterexample to `\eqref{n+1gen}` (`main.tex:545–547`) under `(WF)` alone when
`τ > t_{n+1} - t_n`: with `d = 1, N = 2, τ = 2, ψ ≡ 1, α ≡ 1, t_n = n` (`T = 1, αbar = 1`),
`x₀ 0 s = 0`, and `x₀ 1 s = max 0 (min 1 (-2s - 1)) • e₀`, we have `d(t_0) = 0`, `D_0 = 1`, and
`D_1 ≥ 1 > 1 - e^{-1} = e^{-KT} d(t_0) + (1 - e^{-KT}) D_0`. -/
theorem erratum_section3_one_step_history_bound :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (α : ℝ → ℝ) (T αbar : ℝ) (tseq : ℕ → ℝ)
      (x₀ x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ y z, 0 < ψ y z) ∧ (∃ K, ∀ y z, ψ y z ≤ K) ∧ Continuous (Function.uncurry ψ) ∧
      IsWFWeight α T tseq αbar ∧ IsDelayedSol 2 ψ α x₀ x ∧
      Real.exp (-(influenceSupNorm ψ * T)) * agentDiameter x (tseq 0) +
        (1 - Real.exp (-(influenceSupNorm ψ * T))) * historyDiameter x (tseq 0) 2 <
        historyDiameter x (tseq 1) 2 := by
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let α : ℝ → ℝ := fun _ ↦ 1
  let tseq : ℕ → ℝ := fun n ↦ (n : ℝ)
  let x₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i s ↦
    if i = 0 then 0 else max 0 (min 1 (-2 * s - 1)) • e₀
  have hx₀_cont (i : Fin 2) : ContinuousOn (x₀ i) (Icc (-2) 0) := by
    fin_cases i
    · simp only [x₀]; exact continuousOn_const
    · simp only [x₀, Fin.isValue]
      exact ((continuous_const.max (continuous_const.min
        ((continuous_const.mul continuous_id).sub continuous_const))).smul
        continuous_const).continuousOn
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (τ := 2) (by norm_num)
    (isRetardedLipschitz_const_unit (N := 2) le_rfl (by norm_num))
    (fun s hs ↦ continuousWithinAt_pi.2 fun i ↦ (hx₀_cont i s hs))
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i t ↦ y t i
  have hx_sol : IsDelayedSol 2 ψ α x₀ x := by
    rw [isDelayedSol_iff]
    refine ⟨fun i s hs ↦ congrFun (hy.eqOn hs) i,
      fun i ↦ (continuous_apply i).comp_continuousOn hy.continuousOn, fun i t ht ↦ ?_⟩
    convert (hasDerivAt_pi.mp (hy.hasDerivAt ht)) i using 1
    simp only [ODE.historySegment_apply, add_zero, sub_eq_add_neg, ψ, α, x]
  have hx0_neg : ∀ s ∈ Icc (-2 : ℝ) 0, x 0 s = 0 := fun s hs ↦ by
    rw [hx_sol.eqOn 0 hs]; simp [x₀]
  have hx1_neg1 : x 1 (-1) = e₀ := by
    rw [hx_sol.eqOn 1 ⟨by norm_num, by norm_num⟩]
    simp [x₀]; norm_num
  have hx1_zero : x 1 0 = 0 := by
    rw [hx_sol.eqOn 1 ⟨by norm_num, le_rfl⟩]
    simp [x₀]
  have hx1_one : x 1 1 = 0 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp t • x 1 t) (Icc 0 1) :=
      ((Real.continuous_exp.continuousOn).smul
        ((hx_sol.continuousOn 1).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]))
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.exp s • x 1 s) 0 t := by
      intro t ht
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      have hd2 := hx_sol.hasDerivAt 1 ht.1
      have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      have ht2 : t - 2 ∈ Icc (-2 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd2' : HasDerivAt (x 1) (-x 1 t) t := by
        convert hd2 using 1
        rw [herase, Finset.sum_singleton, hx0_neg (t - 2) ht2]
        simp [ψ, α, sub_eq_add_neg]; norm_num
      convert hd1.smul hd2' using 1
      rw [smul_neg, neg_add_cancel]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, Real.exp_zero, one_smul, hx1_zero, sub_zero,
      eq_comm, smul_eq_zero] at hftc
    exact hftc.resolve_left (Real.exp_ne_zero 1)
  have hK : influenceSupNorm ψ = 1 := by
    rw [influenceSupNorm_def]
    have hrng : Set.range (Function.uncurry ψ) = {1} := by
      ext r; simp [ψ, eq_comm]
    rw [hrng, csSup_singleton]
  have hd0 : agentDiameter x (tseq 0) = 0 := by
    refine le_antisymm (agentDiameter_le le_rfl fun i j ↦ ?_) (agentDiameter_nonneg _ _)
    fin_cases i <;> fin_cases j <;>
      simp [tseq, hx_sol.apply_zero (by norm_num), x₀]
  have hD0 : historyDiameter x (tseq 0) 2 ≤ 1 := by
    refine historyDiameter_le zero_le_one fun i j s hs r hr ↦ ?_
    simp only [tseq, Nat.cast_zero, zero_sub] at hs hr
    rw [hx_sol.eqOn i hs, hx_sol.eqOn j hr]
    have hpt (k : Fin 2) {u : ℝ} (hu : u ∈ Icc (-2 : ℝ) 0) :
        ‖x₀ k u‖ ≤ 1 ∧ ∃ c ∈ Icc (0 : ℝ) 1, x₀ k u = c • e₀ := by
      match k with
      | 0 => exact ⟨by simp [x₀], 0, ⟨le_rfl, zero_le_one⟩, by simp [x₀]⟩
      | 1 =>
        have hx1 : x₀ 1 u = max 0 (min 1 (-2 * u - 1)) • e₀ := by simp [x₀]
        have hc : max 0 (min 1 (-2 * u - 1)) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        refine ⟨?_, _, hc, hx1⟩
        rw [hx1, norm_smul, Real.norm_of_nonneg hc.1, norm_e₀, mul_one]
        exact hc.2
    obtain ⟨_, ci, hci, hxi⟩ := hpt i hs
    obtain ⟨_, cj, hcj, hxj⟩ := hpt j hr
    rw [hxi, hxj, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_e₀, mul_one]
    exact abs_le.2 ⟨by linarith [hci.1, hcj.2], by linarith [hci.2, hcj.1]⟩
  have hD1 : 1 ≤ historyDiameter x (tseq 1) 2 := by
    have h1 : ‖x 1 (-1) - x 1 1‖ = 1 := by
      rw [hx1_neg1, hx1_one, sub_zero, norm_e₀]
    have hle := norm_sub_le_historyDiameter (x := x) (S := tseq 1) (τ := 2)
      (fun k ↦ (hx_sol.continuousOn k).mono fun u hu ↦ by
        simp only [mem_Ici, tseq, Nat.cast_one] at hu ⊢; linarith [hu.1])
      (i := 1) (j := 1) (s := -1) (r := 1)
      ⟨by simp [tseq]; norm_num, by simp [tseq]⟩ ⟨by simp [tseq], by simp [tseq]⟩
    linarith
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1m_nn : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))
  refine ⟨ψ, α, 1, 1, tseq, x₀, x, fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ le_rfl⟩,
    continuous_const, isWFWeight_one_unit, hx_sol, ?_⟩
  rw [hK, one_mul, hd0, mul_zero, zero_add]
  nlinarith

/-- Counterexample to Theorem `\ref{consgen}` (`\eqref{estgen}`, `main.tex:416–423`) under `(WF)`
alone when `τ > 3T`: with `d = 1, N = 2, τ = 4, ψ ≡ 1, α ≡ 1, t_n = n` (`T = 1, αbar = 1`),
`x₀ 0 s = 0`, and `x₀ 1 s = e₀` on `[-4, 0]`, at `t = 0` we have `d(0) = 1` and `D_0 = 1`, so
`d(0) > D_0 e^{-γ(0 - 3T + τ)} = e^{-γ}` for every `γ > 0`. -/
theorem erratum_section3_consgen_time_shift :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (α : ℝ → ℝ) (T αbar : ℝ) (tseq : ℕ → ℝ)
      (x₀ x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ y z, 0 < ψ y z) ∧ (∃ K, ∀ y z, ψ y z ≤ K) ∧ Continuous (Function.uncurry ψ) ∧
      IsWFWeight α T tseq αbar ∧ IsDelayedSol 4 ψ α x₀ x ∧
      ∀ γ > 0, historyDiameter x 0 4 * Real.exp (-(γ * (0 - 3 * T + 4))) < agentDiameter x 0 := by
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let α : ℝ → ℝ := fun _ ↦ 1
  let tseq : ℕ → ℝ := fun n ↦ (n : ℝ)
  let x₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i _ ↦ if i = 0 then 0 else e₀
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (τ := 4) (by norm_num)
    (isRetardedLipschitz_const_unit (N := 2) le_rfl (by norm_num)) continuousOn_const
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i t ↦ y t i
  have hx_sol : IsDelayedSol 4 ψ α x₀ x := by
    rw [isDelayedSol_iff]
    refine ⟨fun i s hs ↦ congrFun (hy.eqOn hs) i,
      fun i ↦ (continuous_apply i).comp_continuousOn hy.continuousOn, fun i t ht ↦ ?_⟩
    convert (hasDerivAt_pi.mp (hy.hasDerivAt ht)) i using 1
    simp only [ODE.historySegment_apply, add_zero, sub_eq_add_neg, ψ, α, x]
  have hd0 : agentDiameter x 0 = 1 := by
    refine le_antisymm (agentDiameter_le zero_le_one fun i j ↦ ?_) ?_
    · rw [hx_sol.apply_zero (by norm_num) i, hx_sol.apply_zero (by norm_num) j]
      fin_cases i <;> fin_cases j <;> simp [x₀, norm_e₀]
    · have h1 : ‖x 1 0 - x 0 0‖ = 1 := by
        rw [hx_sol.apply_zero (by norm_num) 1, hx_sol.apply_zero (by norm_num) 0]
        simp [x₀, norm_e₀]
      exact h1.symm.trans_le (norm_sub_le_agentDiameter x 0 1 0)
  have hD0 : historyDiameter x 0 4 = 1 := by
    refine le_antisymm (historyDiameter_le zero_le_one fun i j s hs r hr ↦ ?_) ?_
    · rw [zero_sub] at hs hr
      rw [hx_sol.eqOn i hs, hx_sol.eqOn j hr]
      fin_cases i <;> fin_cases j <;> simp [x₀, norm_e₀]
    · have h0 : (0 : ℝ) ∈ Icc (0 - (4 : ℝ)) 0 := ⟨by norm_num, le_rfl⟩
      have h1 : ‖x 1 0 - x 0 0‖ = 1 := by
        rw [hx_sol.apply_zero (by norm_num) 1, hx_sol.apply_zero (by norm_num) 0]
        simp [x₀, norm_e₀]
      exact h1.symm.trans_le (norm_sub_le_historyDiameter
        (fun k ↦ (hx_sol.continuousOn k).mono fun u hu ↦ by
          simp only [mem_Ici] at hu ⊢; linarith [hu.1]) h0 h0)
  refine ⟨ψ, α, 1, 1, tseq, x₀, x, fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ le_rfl⟩,
    continuous_const, isWFWeight_one_unit, hx_sol, fun γ hγ ↦ ?_⟩
  rw [hd0, hD0, one_mul, show -(γ * (0 - 3 * (1 : ℝ) + 4)) = -γ by ring]
  exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hγ)

end DiscreteCounterexamples

section ContinuumCounterexamples

private noncomputable def twoPointProb (a b : EuclideanSpace ℝ (Fin 1)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  ⟨((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b), by
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩

private noncomputable def twoPointW1 (a b : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.WassersteinSpace.mk (twoPointProb a b)
    (TauCeti.hasFiniteMoment_of_ae_mem_finset (s := {a, b}) 0 (by
      rw [ae_iff]
      have hsub : {y : EuclideanSpace ℝ (Fin 1) | y ∉ ({a, b} : Finset _)} ⊆ {a, b}ᶜ := by
        intro y hy
        simpa using hy
      refine measure_mono_null hsub ?_
      have hm : MeasurableSet ({a, b}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) :=
        (measurableSet_singleton a |>.union (measurableSet_singleton b)).compl
      have ha : a ∉ ({a, b}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := by simp
      have hb : b ∉ ({a, b}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := by simp
      change ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) {a, b}ᶜ = 0
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hm, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb,
        smul_eq_mul, mul_zero, add_zero]))

private lemma twoPointW1_toMeasure (a b : EuclideanSpace ℝ (Fin 1)) :
    ((twoPointW1 a b).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin 1))) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b := by
  rw [twoPointW1, TauCeti.WassersteinSpace.coe_mk]
  rfl

private lemma support_twoPointW1 (a b : EuclideanSpace ℝ (Fin 1)) :
    ((twoPointW1 a b).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin 1))).support =
      {a, b} := by
  ext x
  rw [Measure.mem_support_iff, Filter.frequently_smallSets, twoPointW1_toMeasure]
  constructor
  · intro hU
    by_contra hx
    obtain ⟨s, hs, h0⟩ := hU (({a, b} : Set _)ᶜ)
      ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds hx)
    have hm : MeasurableSet (({a, b} : Set _)ᶜ) :=
      (measurableSet_singleton a |>.union (measurableSet_singleton b)).compl
    have ha : a ∉ ({a, b} : Set _)ᶜ := by simp
    have hb : b ∉ ({a, b} : Set _)ᶜ := by simp
    have hzero : ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b)
        (({a, b} : Set _)ᶜ) = 0 := by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hm, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb,
        smul_eq_mul, mul_zero, add_zero]
    have hlt := h0.trans_le (measure_mono hs)
    rw [hzero] at hlt
    exact lt_irrefl 0 hlt
  · intro hx U hU
    refine ⟨U, Subset.rfl, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxa | hxb
    · subst hxa
      calc (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0∞) • Measure.dirac x) U := by
            simp only [FunLike.coe_smul, Pi.smul_apply,
              Measure.dirac_apply_of_mem (mem_of_mem_nhds hU), smul_eq_mul, mul_one]
            norm_num
        _ ≤ ((1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac b) U :=
            le_self_add
    · subst hxb
      calc (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0∞) • Measure.dirac x) U := by
            simp only [FunLike.coe_smul, Pi.smul_apply,
              Measure.dirac_apply_of_mem (mem_of_mem_nhds hU), smul_eq_mul, mul_one]
            norm_num
        _ ≤ ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac x) U :=
            le_add_self

private lemma supportDiameter_twoPointW1 (a b : EuclideanSpace ℝ (Fin 1)) :
    supportDiameter (twoPointW1 a b).toProbabilityMeasure = ‖a - b‖ := by
  rw [supportDiameter_def, support_twoPointW1, ← dist_eq_norm]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_)
    (Metric.dist_le_diam_of_mem ((Set.finite_insert.2 (Set.finite_singleton b)).isBounded)
      (by simp) (by simp))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [dist_self, dist_comm]

private lemma integral_twoPointW1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (a b : EuclideanSpace ℝ (Fin 1)) (f : EuclideanSpace ℝ (Fin 1) → F) :
    (∫ x, f x ∂((twoPointW1 a b).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin 1)))) =
      (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
  rw [twoPointW1_toMeasure,
    integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
      (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)),
    integral_smul_measure, integral_smul_measure,
    integral_dirac f a, integral_dirac f b]
  simp

private lemma hkVelocity_twoPointW1
    (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (α : ℝ → ℝ) (a b : EuclideanSpace ℝ (Fin 1)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    hkVelocity ψ α ((twoPointW1 a b).toProbabilityMeasure : Measure _) t z =
      (1 / 2 : ℝ) • ((α t * ψ z a) • (a - z)) +
        (1 / 2 : ℝ) • ((α t * ψ z b) • (b - z)) := by
  rw [hkVelocity_def, integral_twoPointW1]

private lemma dist_twoPointW1_le (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 1)) :
    dist (twoPointW1 a₁ b₁) (twoPointW1 a₂ b₂) ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let π : Measure (E × E) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (a₁, a₂) + (1 / 2 : ℝ≥0∞) • Measure.dirac (b₁, b₂)
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hcb : IsCbCoupling π
      ((twoPointW1 a₁ b₁).toProbabilityMeasure : Measure E)
      ((twoPointW1 a₂ b₂).toProbabilityMeasure : Measure E) := by
    refine ⟨hπ_prob, fun φ ↦ ?_, fun φ ↦ ?_⟩
    · rw [twoPointW1_toMeasure,
        integral_add_measure
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)),
        integral_add_measure
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)),
        integral_smul_measure, integral_smul_measure,
        integral_smul_measure, integral_smul_measure,
        integral_dirac' (fun p : E × E ↦ φ p.1) _
          (φ.continuous.comp continuous_fst).stronglyMeasurable,
        integral_dirac' (fun p : E × E ↦ φ p.1) _
          (φ.continuous.comp continuous_fst).stronglyMeasurable,
        integral_dirac' φ _ φ.continuous.stronglyMeasurable,
        integral_dirac' φ _ φ.continuous.stronglyMeasurable]
    · rw [twoPointW1_toMeasure,
        integral_add_measure
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)),
        integral_add_measure
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
          (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)),
        integral_smul_measure, integral_smul_measure,
        integral_smul_measure, integral_smul_measure,
        integral_dirac' (fun p : E × E ↦ φ p.2) _
          (φ.continuous.comp continuous_snd).stronglyMeasurable,
        integral_dirac' (fun p : E × E ↦ φ p.2) _
          (φ.continuous.comp continuous_snd).stronglyMeasurable,
        integral_dirac' φ _ φ.continuous.stronglyMeasurable,
        integral_dirac' φ _ φ.continuous.stronglyMeasurable]
  have hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π :=
    Integrable.add_measure
      (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
      (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
  rw [wassersteinOneDist_eq_sInf_integral]
  have hbdd : BddBelow ((fun ρ : Measure (E × E) ↦ ∫ z, ‖z.1 - z.2‖ ∂ρ) ''
      {ρ | IsCbCoupling ρ ((twoPointW1 a₁ b₁).toProbabilityMeasure : Measure E)
        ((twoPointW1 a₂ b₂).toProbabilityMeasure : Measure E) ∧
        Integrable (fun z ↦ ‖z.1 - z.2‖) ρ}) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ norm_nonneg _⟩
  refine (csInf_le hbdd ⟨π, ⟨hcb, hint⟩, rfl⟩).trans ?_
  dsimp only
  rw [integral_add_measure
    (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
    (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' (fun z : E × E ↦ ‖z.1 - z.2‖) _ (by fun_prop),
    integral_dirac' (fun z : E × E ↦ ‖z.1 - z.2‖) _ (by fun_prop)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  linarith [norm_nonneg (a₁ - a₂), norm_nonneg (b₁ - b₂)]

private lemma isContinuumHKSol_of_twoPointODE {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} (hα_cont : ContinuousOn α (Ici 0))
    {x₀ x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (heq_init : ∀ i, EqOn (x i) (x₀ i) (Icc (-τ) 0))
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (-τ)))
    (hx_deriv : ∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
      (hkVelocity ψ α ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _)
        t (x i t)) t) :
    IsContinuumHKSol τ ψ α (fun s ↦ twoPointW1 (x₀ 0 s) (x₀ 1 s))
      (fun t ↦ twoPointW1 (x 0 t) (x 1 t)) := by
  rw [isContinuumHKSol_iff]
  refine ⟨fun s hs ↦ by rw [heq_init 0 hs, heq_init 1 hs], ?_, fun T₀ hT₀ ↦ ?_⟩
  · rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨δ₀, hδ₀, hsub₀⟩ := Metric.continuousWithinAt_iff.1
      ((hx_cont 0).mono (Ici_subset_Ici.2 (neg_nonpos.2 hτ)) t₀ ht₀) (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.continuousWithinAt_iff.1
      ((hx_cont 1).mono (Ici_subset_Ici.2 (neg_nonpos.2 hτ)) t₀ ht₀) (ε / 2) (half_pos hε)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht hdist ↦ ?_⟩
    exact (dist_twoPointW1_le _ _ _ _).trans_lt
      (add_lt_add (hsub₀ ht (hdist.trans_le (min_le_left _ _)))
        (hsub₁ ht (hdist.trans_le (min_le_right _ _))) |>.trans_eq (add_halves ε))
  · rw [weakContinuumSolOn_iff]
    intro φ _ _ hφ_tsupp
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := ‹_›
    have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
    have hzero_T₀ (k : Fin 2) : φ (T₀, x k T₀) = 0 := by
      by_contra hne
      have hmem : (T₀, x k T₀) ∈ tsupport φ := subset_tsupport φ hne
      exact (lt_irrefl T₀) (hφ_tsupp hmem).1
    have hftc (k : Fin 2) :
        (∫ t in (0 : ℝ)..T₀,
          fderiv ℝ φ (t, x k t) (1, hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _)
            t (x k t))) +
        φ (0, x₀ k 0) = 0 := by
      have hxk_Icc : ContinuousOn (x k) (Icc 0 T₀) :=
        (hx_cont k).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
      have hx0_delay : ContinuousOn (fun t : ℝ ↦ x 0 (t - τ)) (Icc 0 T₀) :=
        (hx_cont 0).comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
      have hx1_delay : ContinuousOn (fun t : ℝ ↦ x 1 (t - τ)) (Icc 0 T₀) :=
        (hx_cont 1).comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
      have hα_Icc : ContinuousOn α (Icc 0 T₀) := hα_cont.mono fun _ ht ↦ ht.1
      have hvel_cont : ContinuousOn
          (fun t : ℝ ↦ hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _) t (x k t))
          (Icc 0 T₀) := by
        simp_rw [hkVelocity_twoPointW1]
        have hψ0 : ContinuousOn (fun t : ℝ ↦ ψ (x k t) (x 0 (t - τ))) (Icc 0 T₀) :=
          hψ_cont.comp_continuousOn (hxk_Icc.prodMk hx0_delay)
        have hψ1 : ContinuousOn (fun t : ℝ ↦ ψ (x k t) (x 1 (t - τ))) (Icc 0 T₀) :=
          hψ_cont.comp_continuousOn (hxk_Icc.prodMk hx1_delay)
        exact ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 T₀)).smul
            ((hα_Icc.mul hψ0).smul (hx0_delay.sub hxk_Icc))).add
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 T₀)).smul
            ((hα_Icc.mul hψ1).smul (hx1_delay.sub hxk_Icc)))
      have hfderiv_cont : ContinuousOn (fderiv ℝ φ) univ :=
        (hφ_cd.continuous_fderiv (by simp)).continuousOn
      have hintegrand_cont : ContinuousOn
          (fun t : ℝ ↦ fderiv ℝ φ (t, x k t) (1, hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _) t (x k t)))
          (Icc 0 T₀) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((hfderiv_cont.comp (continuousOn_id.prodMk hxk_Icc) fun _ _ ↦ mem_univ _).prodMk
            (continuousOn_const.prodMk hvel_cont))
      have hcont_k : ContinuousOn (fun t : ℝ ↦ φ (t, x k t)) (Icc 0 T₀) :=
        hφ_cd.continuous.comp_continuousOn (continuousOn_id.prodMk hxk_Icc)
      have hderiv_k : ∀ t ∈ Ioo (0 : ℝ) T₀,
          HasDerivAt (fun s : ℝ ↦ φ (s, x k s))
            (fderiv ℝ φ (t, x k t) (1, hkVelocity ψ α
              ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _)
              t (x k t))) t := fun t ht ↦
        (hφ_diff (t, x k t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hx_deriv k t ht.1))
      have hint_k : IntervalIntegrable
          (fun t : ℝ ↦ fderiv ℝ φ (t, x k t) (1, hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _)
            t (x k t))) volume 0 T₀ :=
        hintegrand_cont.intervalIntegrable_of_Icc hT₀.le
      have hsub :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT₀.le hcont_k hderiv_k hint_k
      have hinit_k : x k 0 = x₀ k 0 := heq_init k ⟨neg_nonpos.2 hτ, le_rfl⟩
      rw [hzero_T₀ k, hinit_k, zero_sub] at hsub
      linarith
    have hspatial : ∀ t : ℝ,
        (∫ z, fderiv ℝ φ (t, z) (1, hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _) t z)
          ∂((twoPointW1 (x 0 t) (x 1 t)).toProbabilityMeasure : Measure _)) =
        (1 / 2 : ℝ) * fderiv ℝ φ (t, x 0 t) (1, hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _)
            t (x 0 t)) +
          (1 / 2 : ℝ) * fderiv ℝ φ (t, x 1 t) (1, hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _)
            t (x 1 t)) :=
      fun t ↦ by
        rw [integral_twoPointW1, smul_eq_mul, smul_eq_mul]
    simp_rw [hspatial]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT₀.le]
    have hxk_Icc (k : Fin 2) : ContinuousOn (x k) (Icc 0 T₀) :=
      (hx_cont k).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
    have hx0_delay : ContinuousOn (fun t : ℝ ↦ x 0 (t - τ)) (Icc 0 T₀) :=
      (hx_cont 0).comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
    have hx1_delay : ContinuousOn (fun t : ℝ ↦ x 1 (t - τ)) (Icc 0 T₀) :=
      (hx_cont 1).comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
    have hα_Icc : ContinuousOn α (Icc 0 T₀) := hα_cont.mono fun _ ht ↦ ht.1
    have hint_term (k : Fin 2) : IntervalIntegrable
        (fun t : ℝ ↦ fderiv ℝ φ (t, x k t) (1, hkVelocity ψ α
          ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _) t (x k t)))
        volume 0 T₀ := by
      have hvel_cont : ContinuousOn
          (fun t : ℝ ↦ hkVelocity ψ α
            ((twoPointW1 (x 0 (t - τ)) (x 1 (t - τ))).toProbabilityMeasure : Measure _) t (x k t))
          (Icc 0 T₀) := by
        simp_rw [hkVelocity_twoPointW1]
        have hψ0 : ContinuousOn (fun t : ℝ ↦ ψ (x k t) (x 0 (t - τ))) (Icc 0 T₀) :=
          hψ_cont.comp_continuousOn ((hxk_Icc k).prodMk hx0_delay)
        have hψ1 : ContinuousOn (fun t : ℝ ↦ ψ (x k t) (x 1 (t - τ))) (Icc 0 T₀) :=
          hψ_cont.comp_continuousOn ((hxk_Icc k).prodMk hx1_delay)
        exact ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 T₀)).smul
            ((hα_Icc.mul hψ0).smul (hx0_delay.sub (hxk_Icc k)))).add
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 T₀)).smul
            ((hα_Icc.mul hψ1).smul (hx1_delay.sub (hxk_Icc k))))
      have hfderiv_cont : ContinuousOn (fderiv ℝ φ) univ :=
        (hφ_cd.continuous_fderiv (by simp)).continuousOn
      exact (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hfderiv_cont.comp (continuousOn_id.prodMk (hxk_Icc k)) fun _ _ ↦ mem_univ _).prodMk
          (continuousOn_const.prodMk hvel_cont))).intervalIntegrable_of_Icc hT₀.le
    rw [intervalIntegral.integral_add ((hint_term 0).const_mul _) ((hint_term 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_twoPointW1, smul_eq_mul, smul_eq_mul]
    linarith [hftc 0, hftc 1]

private noncomputable def sinOffWeight (t : ℝ) : ℝ := max 0 (-Real.sin (Real.pi * t))

private lemma sinOffWeight_isWF :
    IsWFWeight sinOffWeight 2 (fun n : ℕ ↦ 2 * (n : ℝ)) (2 / Real.pi) := by
  rw [isWFWeight_iff]
  refine ⟨(continuous_const.max (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).neg).continuousOn,
    fun t _ ↦ ⟨le_max_left _ _, max_le zero_le_one
      (by linarith [Real.neg_one_le_sin (Real.pi * t)])⟩,
    by norm_num, div_pos two_pos Real.pi_pos, by simp,
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num),
    fun n ↦ by positivity, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [Nat.cast_sub hn, Nat.cast_one]; linarith
  · have ha : 2 * ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) + 1 := by linarith
    have hb : 2 * ((n - 1 : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; linarith
    have hcont : Continuous sinOffWeight :=
      continuous_const.max (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (2 * ((n - 1 : ℕ) : ℝ))
        (2 * ((n - 1 : ℕ) : ℝ) + 1))
      (hcont.intervalIntegrable (μ := volume) (2 * ((n - 1 : ℕ) : ℝ) + 1) (2 * (n : ℝ)))
    have hnonneg : 0 ≤ ∫ t in (2 * ((n - 1 : ℕ) : ℝ))..(2 * ((n - 1 : ℕ) : ℝ) + 1),
        sinOffWeight t :=
      intervalIntegral.integral_nonneg ha fun _ _ ↦ le_max_left _ _
    have hsecond : ∫ t in (2 * ((n - 1 : ℕ) : ℝ) + 1)..(2 * (n : ℝ)), sinOffWeight t =
        2 / Real.pi := by
      have hcongr : ∫ t in (2 * ((n - 1 : ℕ) : ℝ) + 1)..(2 * (n : ℝ)), sinOffWeight t =
          ∫ t in (2 * ((n - 1 : ℕ) : ℝ) + 1)..(2 * (n : ℝ)), (-Real.sin (Real.pi * t)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hb] at ht
        let m : ℕ := n - 1
        have hpi_eq : Real.pi * t = Real.pi * (t - (2 * (m : ℝ) + 1)) +
            ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; ring
        have hsin_eq : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (t - (2 * (m : ℝ) + 1))) := by
          rw [hpi_eq, Real.sin_add_nat_mul_pi]
          have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
          simp [hodd.neg_one_pow]
        have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (t - (2 * (m : ℝ) + 1))) := by
          have ht1 : 2 * ((n - 1 : ℕ) : ℝ) + 1 ≤ t := ht.1
          have ht2 : t ≤ 2 * (n : ℝ) := ht.2
          refine Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le (by dsimp [m]; linarith)) ?_
          have hle1 : t - (2 * (m : ℝ) + 1) ≤ 1 := by
            dsimp [m]; rw [Nat.cast_sub hn, Nat.cast_one]; linarith
          nlinarith [Real.pi_pos]
        exact max_eq_right (by linarith)
      rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero, integral_sin,
        smul_eq_mul]
      have hcos_hi : Real.cos (Real.pi * (2 * (n : ℝ))) = 1 := by
        rw [show Real.pi * (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.cos_nat_mul_pi]
        simp
      have hcos_lo : Real.cos (Real.pi * (2 * ((n - 1 : ℕ) : ℝ) + 1)) = -1 := by
        rw [show Real.pi * (2 * ((n - 1 : ℕ) : ℝ) + 1) =
          ((2 * (n - 1) + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.cos_nat_mul_pi]
        have hodd : Odd (2 * (n - 1) + 1) := ⟨n - 1, rfl⟩
        simp [hodd.neg_one_pow]
      rw [hcos_hi, hcos_lo]
      field_simp [Real.pi_ne_zero]
      ring
    linarith

private noncomputable def clamp1D (R : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  max (-R) (min R ⟪w, e₀⟫) • e₀

private lemma clamp1D_eq_of_norm_le {R : ℝ} {w : EuclideanSpace ℝ (Fin 1)} (hw : ‖w‖ ≤ R) :
    clamp1D R w = w := by
  have habs : |⟪w, e₀⟫| ≤ R := by
    calc |⟪w, e₀⟫| ≤ ‖w‖ * ‖e₀‖ := abs_real_inner_le_norm w e₀
      _ = ‖w‖ := by rw [norm_e₀, mul_one]
      _ ≤ R := hw
  have hmem := abs_le.1 habs
  rw [clamp1D, min_eq_right hmem.2, max_eq_right hmem.1, ← eq_inner_e₀_smul]

private lemma norm_clamp1D_le {R : ℝ} (hR : 0 ≤ R) (w : EuclideanSpace ℝ (Fin 1)) :
    ‖clamp1D R w‖ ≤ R := by
  rw [clamp1D, norm_smul, Real.norm_eq_abs, norm_e₀, mul_one]
  exact abs_le.2 ⟨le_max_left (-R) _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp1D_lipschitz (R : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖clamp1D R w₁ - clamp1D R w₂‖ ≤ ‖w₁ - w₂‖ := by
  rw [clamp1D, clamp1D, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_e₀, mul_one]
  have hmin (u v : ℝ) : |min R u - min R v| ≤ |u - v| := by
    have hle (a b : ℝ) : min R a - min R b ≤ |a - b| := by
      rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb, abs_nonneg]
      · rw [min_eq_left ha, min_eq_right hb]
        exact (by linarith : R - b ≤ a - b).trans (le_abs_self _)
      · rw [min_eq_right ha, min_eq_left hb]; exact (by linarith : a - R ≤ 0).trans (abs_nonneg _)
      · rw [min_eq_right ha, min_eq_right hb]; exact le_abs_self _
    exact abs_le.2 ⟨by linarith [hle v u, abs_sub_comm v u], hle u v⟩
  have hmax (u v : ℝ) : |max (-R) u - max (-R) v| ≤ |u - v| := by
    have hle (a b : ℝ) : max (-R) a - max (-R) b ≤ |a - b| :=
      (max_sub_max_le_max _ _ _ _).trans (max_le (by simp [abs_nonneg]) (le_abs_self _))
    exact abs_le.2 ⟨by linarith [hle v u, abs_sub_comm v u], hle u v⟩
  have hinner : |⟪w₁, e₀⟫ - ⟪w₂, e₀⟫| ≤ ‖w₁ - w₂‖ := by
    rw [← inner_sub_left]
    calc |⟪w₁ - w₂, e₀⟫| ≤ ‖w₁ - w₂‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = ‖w₁ - w₂‖ := by rw [norm_e₀, mul_one]
  exact (hmax _ _).trans ((hmin _ _).trans hinner)

private lemma twoPoint_trajectory_bound
    {τ R B : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hψ_nn : ∀ y z, 0 ≤ ψ y z)
    {α : ℝ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    {x₀ x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (heq : ∀ i, EqOn (x i) (x₀ i) (Icc (-τ) 0))
    (hcont : ∀ i, ContinuousOn (x i) (Ici (-τ)))
    (hderiv : ∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
      ((1 / 2 : ℝ) • ∑ j : Fin 2,
        (α t * ψ (x i t) (x j (t - τ))) • clamp1D R (x j (t - τ) - x i t)) t)
    (hinit : ∀ i, ∀ s ∈ Icc (-τ) 0, ‖x₀ i s‖ ≤ B)
    (i : Fin 2) {t : ℝ} (ht : -τ ≤ t) : ‖x i t‖ ≤ B := by
  have hstep_ind : ∀ n : ℕ, ∀ k : Fin 2, ∀ s ∈ Icc (-τ) ((n : ℝ) * τ), ‖x k s‖ ≤ B := by
    intro n
    induction n with
    | zero =>
      intro k s hs
      rw [Nat.cast_zero, zero_mul] at hs
      rw [heq k hs]; exact hinit k s hs
    | succ m ih =>
      let a : ℝ := (m : ℝ) * τ
      let b : ℝ := ((m + 1 : ℕ) : ℝ) * τ
      have hab : a < b := by dsimp [a, b]; push_cast; nlinarith
      have ha0 : 0 ≤ a := by dsimp [a]; positivity
      have h_on_ab (k : Fin 2) : ∀ s ∈ Icc a b, ‖x k s‖ ≤ B := by
        intro s hs
        by_contra hgt
        push Not at hgt
        let g : ℝ → ℝ := fun r ↦ ‖x k r‖ ^ 2
        have hg_cont : ContinuousOn g (Icc a b) :=
          ((hcont k).mono fun r hr ↦ by simp only [mem_Ici]; linarith [hr.1]).norm.pow 2
        obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hg_cont
        have ha_le : g a ≤ B ^ 2 := by
          have := ih k a ⟨by linarith, le_rfl⟩
          dsimp only [g]; nlinarith [norm_nonneg (x k a)]
        have ht₁_gt : B ^ 2 < g t₁ := lt_of_lt_of_le (by dsimp [g]; nlinarith) (ht₁_max hs)
        have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁_mem.1 (fun h ↦ by linarith [h ▸ ha_le])
        have h_exists_gt : ∃ c ∈ Ico a t₁, g c = B ^ 2 ∧ ∀ r ∈ Ioc c t₁, B ^ 2 < g r := by
          let S_lt : Set ℝ := {r ∈ Icc a t₁ | g r ≤ B ^ 2}
          have hS_ne : S_lt.Nonempty := ⟨a, ⟨le_rfl, ha_lt_t₁.le⟩, ha_le⟩
          have hS_bdd : BddAbove S_lt := ⟨t₁, fun _ hr ↦ hr.1.2⟩
          let c := sSup S_lt
          have hc_ge_a : a ≤ c := le_csSup hS_bdd ⟨⟨le_rfl, ha_lt_t₁.le⟩, ha_le⟩
          have hc_le_t₁ : c ≤ t₁ := csSup_le hS_ne fun _ hr ↦ hr.1.2
          have hgt_all : ∀ r ∈ Ioc c t₁, B ^ 2 < g r := by
            intro r hr
            by_contra hleB
            push Not at hleB
            have hr_mem : r ∈ S_lt := ⟨⟨hc_ge_a.trans hr.1.le, hr.2⟩, hleB⟩
            linarith [le_csSup hS_bdd hr_mem, hr.1]
          have hc_leB : g c ≤ B ^ 2 := by
            by_contra hgtB
            push Not at hgtB
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
              (hg_cont c ⟨hc_ge_a, hc_le_t₁.trans ht₁_mem.2⟩) (g c - B ^ 2) (sub_pos.2 hgtB)
            obtain ⟨u, huS, huc⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self c (half_pos hδ_pos))
            have hdist : dist u c < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (le_csSup hS_bdd huS))]
              linarith
            have := (abs_lt.1 (hδ ⟨huS.1.1, huS.1.2.trans ht₁_mem.2⟩ hdist)).1
            linarith [huS.2]
          have hc_lt_t₁ : c < t₁ := lt_of_le_of_ne hc_le_t₁ (fun h ↦ by linarith [h ▸ hc_leB])
          have hc_geB : B ^ 2 ≤ g c := by
            by_contra hltB
            push Not at hltB
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
              (hg_cont c ⟨hc_ge_a, hc_le_t₁.trans ht₁_mem.2⟩) (B ^ 2 - g c) (sub_pos.2 hltB)
            let r := min t₁ (c + δ / 2)
            have hr_mem : r ∈ Icc a b :=
              ⟨hc_ge_a.trans (le_min hc_lt_t₁.le (by linarith)),
               (min_le_left _ _).trans ht₁_mem.2⟩
            have hdist : dist r c < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_min hc_lt_t₁.le (by linarith)))]
              have := min_le_right t₁ (c + δ / 2)
              linarith
            have hgr_le : g r ≤ B ^ 2 := by linarith [(abs_lt.1 (hδ hr_mem hdist)).2]
            have hr_gt_c : c < r := lt_min hc_lt_t₁ (by linarith)
            linarith [hgt_all r ⟨hr_gt_c, min_le_left _ _⟩]
          exact ⟨c, ⟨hc_ge_a, hc_lt_t₁⟩, le_antisymm hc_leB hc_geB, hgt_all⟩
        obtain ⟨c, hc_mem, hc_eq, hc_gt⟩ := h_exists_gt
        have hg_deriv : ∀ r ∈ Ioo c t₁, HasDerivAt g
            (2 * ⟪x k r, (1 / 2 : ℝ) • ∑ j : Fin 2,
              (α r * ψ (x k r) (x j (r - τ))) • clamp1D R (x j (r - τ) - x k r)⟫) r := by
          intro r hr
          have hd := hderiv k r (ha0.trans_lt (hc_mem.1.trans_lt hr.1))
          have hsq : (fun s : ℝ ↦ ⟪x k s, x k s⟫) = g := by
            ext s; exact real_inner_self_eq_norm_sq (x k s)
          rw [← hsq]
          convert hd.inner ℝ hd using 1
          rw [real_inner_comm (x k r)]
          ring
        have hderiv_nonpos : ∀ r ∈ Ioo c t₁,
            2 * ⟪x k r, (1 / 2 : ℝ) • ∑ j : Fin 2,
              (α r * ψ (x k r) (x j (r - τ))) • clamp1D R (x j (r - τ) - x k r)⟫ ≤
              0 * (B ^ 2 - g r) := by
          intro r hr
          rw [zero_mul]
          have hr_gt : B ^ 2 < g r := hc_gt r ⟨hr.1, hr.2.le⟩
          have hxk_gtB : B < ‖x k r‖ := by
            dsimp only [g] at hr_gt; nlinarith [norm_nonneg (x k r)]
          rw [real_inner_smul_right, inner_sum]
          have hterm_np (j : Fin 2) :
              ⟪x k r, (α r * ψ (x k r) (x j (r - τ))) •
                clamp1D R (x j (r - τ) - x k r)⟫ ≤ 0 := by
            rw [real_inner_smul_right]
            refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hα_nn r) (hψ_nn _ _)) ?_
            have hdel : ‖x j (r - τ)‖ ≤ B := by
              refine ih j (r - τ) ⟨by linarith [hc_mem.1, hr.1], ?_⟩
              have : r ≤ b := hr.2.le.trans ht₁_mem.2
              dsimp [a, b] at this ⊢; push_cast at this; linarith
            have hdel_abs : |⟪x j (r - τ), e₀⟫| ≤ B := by
              calc |⟪x j (r - τ), e₀⟫| ≤ ‖x j (r - τ)‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
                _ = ‖x j (r - τ)‖ := by rw [norm_e₀, mul_one]
                _ ≤ B := hdel
            have hxk_abs : B < |⟪x k r, e₀⟫| := by
              have heq_n : ‖x k r‖ = |⟪x k r, e₀⟫| := by
                conv_lhs => rw [eq_inner_e₀_smul (x k r)]
                rw [norm_smul, Real.norm_eq_abs, norm_e₀, mul_one]
              linarith
            rw [clamp1D, real_inner_smul_right, mul_comm]
            rcases lt_or_ge ⟪x k r, e₀⟫ 0 with hneg | hpos
            · have hxk_lt : ⟪x k r, e₀⟫ < -B := by linarith [abs_of_neg hneg]
              have hdiff_nn : 0 ≤ ⟪x j (r - τ) - x k r, e₀⟫ := by
                rw [inner_sub_left]; linarith [(abs_le.1 hdel_abs).1]
              have hcl_nn : 0 ≤ max (-R) (min R ⟪x j (r - τ) - x k r, e₀⟫) :=
                le_max_of_le_right (le_min hR hdiff_nn)
              nlinarith
            · have hxk_gt : B < ⟪x k r, e₀⟫ := by linarith [abs_of_nonneg hpos]
              have hdiff_np : ⟪x j (r - τ) - x k r, e₀⟫ ≤ 0 := by
                rw [inner_sub_left]; linarith [(abs_le.1 hdel_abs).2]
              have hcl_np : max (-R) (min R ⟪x j (r - τ) - x k r, e₀⟫) ≤ 0 :=
                max_le (neg_nonpos.2 hR) ((min_le_right _ _).trans hdiff_np)
              nlinarith
          have hsum_np : ∑ j : Fin 2,
              ⟪x k r, (α r * ψ (x k r) (x j (r - τ))) •
                clamp1D R (x j (r - τ) - x k r)⟫ ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ hterm_np j
          nlinarith
        have hgr := le_mul_exp_add_const_of_hasDerivAt_le hc_mem.2.le
          (hg_cont.mono (Icc_subset_Icc hc_mem.1 ht₁_mem.2)) hg_deriv hderiv_nonpos t₁
          ⟨hc_mem.2.le, le_rfl⟩
        simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, sub_self] at hgr
        linarith
      intro k s hs
      rcases le_or_gt s a with hsa | hsa
      · exact ih k s ⟨hs.1, hsa⟩
      · exact h_on_ab k s ⟨hsa.le, hs.2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  have ht_le : t ≤ (n : ℝ) * τ := ((div_lt_iff₀ hτ).1 hn).le
  exact hstep_ind n i t ⟨ht, ht_le⟩

/-- Counterexample to the unshifted exponential bound in Section 4 (`main.tex:798–805`):
with `τ = 1`, `ψ ≡ 1`, `α(t) = max 0 (-sin(π t))` (`IsWFWeight α 2 (fun n ↦ 2n) (2/π)`), and
constant initial datum `g_s = (1/2) δ_0 + (1/2) δ_{e₀}`, the continuum solution satisfies
`d_X(μ_1) = 1 > 1 * e^{-C} = (\max_{s ∈ [-1, 0]} d_X(g_s)) e^{-C · 1}` for every `C > 0`. -/
theorem erratum_section4_time_shift :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (α : ℝ → ℝ) (T αbar : ℝ) (tseq : ℕ → ℝ)
      (g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1))),
      (∀ y z, 0 < ψ y z) ∧ (∃ K, ∀ y z, ψ y z ≤ K) ∧
      (∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖)) ∧
      IsWFWeight α T tseq αbar ∧
      ContinuousOn g (Icc (-1) 0) ∧
      HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) 1 ∧
      IsContinuumHKSol 1 ψ α g μ ∧
      ∀ C > 0,
        sSup ((fun s ↦ supportDiameter (g s).toProbabilityMeasure) '' Icc (-1) 0) *
          Real.exp (-(C * 1)) < supportDiameter (μ 1).toProbabilityMeasure := by
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let x₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i _ ↦ if i = 0 then 0 else e₀
  have hlip : ODE.IsRetardedLipschitz
      (fun φ : ℝ → ℝ × (Fin 2 → EuclideanSpace ℝ (Fin 1)) ↦
        ((1 : ℝ), fun i : Fin 2 ↦ (1 / 2 : ℝ) • ∑ j : Fin 2,
          (sinOffWeight (φ 0).1 * 1) • clamp1D 20 ((φ (-1)).2 j - (φ 0).2 i))) 1 82 := by
    rw [ODE.isRetardedLipschitz_iff]
    refine ⟨by norm_num, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
    have hsup0 := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
      (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Icc (-1) 0)
    have hsup1 := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
      (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Icc (-1) 0)
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    refine max_le (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _)) ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _))).2
      fun i ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin 2,
        ‖(sinOffWeight (φ₁ 0).1 * 1) • clamp1D 20 ((φ₁ (-1)).2 j - (φ₁ 0).2 i) -
          (sinOffWeight (φ₂ 0).1 * 1) • clamp1D 20 ((φ₂ (-1)).2 j - (φ₂ 0).2 i)‖ ≤
          82 * ODE.historySupNorm 1 (φ₁ - φ₂) := fun j ↦ by
      simp only [mul_one]
      let u₁ := clamp1D 20 ((φ₁ (-1)).2 j - (φ₁ 0).2 i)
      let u₂ := clamp1D 20 ((φ₂ (-1)).2 j - (φ₂ 0).2 i)
      have hsplit : sinOffWeight (φ₁ 0).1 • u₁ - sinOffWeight (φ₂ 0).1 • u₂ =
          (sinOffWeight (φ₁ 0).1 - sinOffWeight (φ₂ 0).1) • u₁ +
            sinOffWeight (φ₂ 0).1 • (u₁ - u₂) := by
        rw [sub_smul, smul_sub]; abel
      have hα_lip : |sinOffWeight (φ₁ 0).1 - sinOffWeight (φ₂ 0).1| ≤
          4 * ODE.historySupNorm 1 (φ₁ - φ₂) := by
        have h1 : |sinOffWeight (φ₁ 0).1 - sinOffWeight (φ₂ 0).1| ≤
            |Real.sin (Real.pi * (φ₁ 0).1) - Real.sin (Real.pi * (φ₂ 0).1)| := by
          have hm (u v : ℝ) : |max (0 : ℝ) (-u) - max 0 (-v)| ≤ |u - v| := by
            have hle (a b : ℝ) : max (0 : ℝ) (-a) - max 0 (-b) ≤ |a - b| :=
              (max_sub_max_le_max _ _ _ _).trans
                (max_le (by simp [abs_nonneg])
                  (by rw [show -a - -b = b - a by ring, abs_sub_comm]; exact le_abs_self _))
            exact abs_le.2 ⟨by linarith [hle v u, abs_sub_comm v u], hle u v⟩
          exact hm _ _
        have hsin := Real.abs_sin_sub_sin_le (Real.pi * (φ₁ 0).1) (Real.pi * (φ₂ 0).1)
        have hpi : |Real.pi * (φ₁ 0).1 - Real.pi * (φ₂ 0).1| =
            Real.pi * |(φ₁ 0).1 - (φ₂ 0).1| := by
          rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
        have hfst : |(φ₁ 0).1 - (φ₂ 0).1| ≤ ODE.historySupNorm 1 (φ₁ - φ₂) :=
          (norm_fst_le ((φ₁ - φ₂) 0)).trans hsup0
        nlinarith [Real.pi_le_four, abs_nonneg ((φ₁ 0).1 - (φ₂ 0).1)]
      have hα_le1 : |sinOffWeight (φ₂ 0).1| ≤ 1 := by
        dsimp only [sinOffWeight]
        exact abs_le.2 ⟨by linarith [le_max_left (0 : ℝ) (-Real.sin (Real.pi * (φ₂ 0).1))],
          max_le zero_le_one (by linarith [Real.neg_one_le_sin (Real.pi * (φ₂ 0).1)])⟩
      have hu_diff : ‖u₁ - u₂‖ ≤ 2 * ODE.historySupNorm 1 (φ₁ - φ₂) := by
        refine (clamp1D_lipschitz 20 _ _).trans ?_
        rw [show ((φ₁ (-1)).2 j - (φ₁ 0).2 i) - ((φ₂ (-1)).2 j - (φ₂ 0).2 i) =
          ((φ₁ (-1)).2 j - (φ₂ (-1)).2 j) - ((φ₁ 0).2 i - (φ₂ 0).2 i) by abel]
        have h1 := (norm_le_pi_norm (((φ₁ - φ₂) (-1)).2) j).trans
          ((norm_snd_le ((φ₁ - φ₂) (-1))).trans hsup1)
        have h2 := (norm_le_pi_norm (((φ₁ - φ₂) 0).2) i).trans
          ((norm_snd_le ((φ₁ - φ₂) 0)).trans hsup0)
        change ‖(φ₁ (-1)).2 j - (φ₂ (-1)).2 j‖ ≤ _ at h1
        change ‖(φ₁ 0).2 i - (φ₂ 0).2 i‖ ≤ _ at h2
        exact (norm_sub_le _ _).trans (by linarith)
      rw [hsplit]
      have hp1 : ‖(sinOffWeight (φ₁ 0).1 - sinOffWeight (φ₂ 0).1) • u₁‖ ≤
          80 * ODE.historySupNorm 1 (φ₁ - φ₂) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hα_lip (norm_clamp1D_le (by norm_num) _)
          (norm_nonneg _) (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _))).trans_eq
          (by ring)
      have hp2 : ‖sinOffWeight (φ₂ 0).1 • (u₁ - u₂)‖ ≤ 2 * ODE.historySupNorm 1 (φ₁ - φ₂) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hα_le1 hu_diff (norm_nonneg _) zero_le_one).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by linarith)
    have hsum := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]))
    linarith
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (τ := 1) zero_le_one
    hlip (continuousOn_id.prodMk continuousOn_const)
  have hy_fst : ∀ t ≥ 0, (y t).1 = t := fun t ht ↦ by
    have hcont : ContinuousOn (fun s ↦ (y s).1 - s) (Icc 0 t) :=
      (continuous_fst.comp_continuousOn (hy.continuousOn.mono fun s hs ↦ by
        simp only [mem_Ici]; linarith [hs.1])).sub continuousOn_id
    have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ (y r).1 - r) 0 s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun r ↦ (y r).1) 1 s :=
        (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt
          s (hy.hasDerivAt hs.1)
      convert hd1.sub (hasDerivAt_id s) using 1
      · rfl
      · ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have hy0 : (y 0).1 = 0 := by rw [hy.apply_zero zero_le_one]; rfl
    linarith
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i t ↦ (y t).2 i
  have hx_eq : ∀ i, EqOn (x i) (x₀ i) (Icc (-1) 0) := fun i s hs ↦
    congrFun (congrArg Prod.snd (hy.eqOn hs)) i
  have hx_cont : ∀ i, ContinuousOn (x i) (Ici (-1)) := fun i ↦
    (continuous_apply i).comp_continuousOn (continuous_snd.comp_continuousOn hy.continuousOn)
  have hx_clamp_deriv : ∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
      ((1 / 2 : ℝ) • ∑ j : Fin 2,
        (sinOffWeight t * ψ (x i t) (x j (t - 1))) • clamp1D 20 (x j (t - 1) - x i t)) t := by
    intro i t ht
    have hsnd :=
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt
        t (hy.hasDerivAt ht)
    convert (hasDerivAt_pi.1 hsnd) i using 1
    · rfl
    · simp only [ODE.historySegment_apply, add_zero, sub_eq_add_neg, hy_fst t ht.le, ψ, x]
      rfl
  have hx_bdd : ∀ i, ∀ t ≥ -1, ‖x i t‖ ≤ 1 := fun i t ht ↦
    twoPoint_trajectory_bound zero_lt_one (by norm_num) zero_le_one
      (fun _ _ ↦ zero_le_one) (fun _ ↦ le_max_left _ _)
      hx_eq hx_cont hx_clamp_deriv (fun k s _ ↦ by
        fin_cases k
        · simp [x₀]
        · simp [x₀, norm_e₀]) i ht
  have hx_deriv : ∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
      (hkVelocity ψ sinOffWeight
        (twoPointW1 (x 0 (t - 1)) (x 1 (t - 1))).toProbabilityMeasure t (x i t)) t := by
    intro i t ht
    have ht0 : 0 < t := ht
    convert hx_clamp_deriv i t ht using 1
    rw [hkVelocity_twoPointW1, Fin.sum_univ_two, smul_add]
    have hb0 : ‖x 0 (t - 1)‖ ≤ 1 := hx_bdd 0 (t - 1) (by linarith)
    have hb1 : ‖x 1 (t - 1)‖ ≤ 1 := hx_bdd 1 (t - 1) (by linarith)
    have hbi : ‖x i t‖ ≤ 1 := hx_bdd i t (by linarith)
    have h0 : ‖x 0 (t - 1) - x i t‖ ≤ 20 := (norm_sub_le _ _).trans (by linarith)
    have h1 : ‖x 1 (t - 1) - x i t‖ ≤ 20 := (norm_sub_le _ _).trans (by linarith)
    rw [clamp1D_eq_of_norm_le h0, clamp1D_eq_of_norm_le h1]
  have hx_const_01 (i : Fin 2) : x i 1 = x₀ i 0 := by
    have hc : ContinuousOn (x i) (Icc 0 1) :=
      (hx_cont i).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (x i) 0 t := fun t ht ↦ by
      have hsin : 0 ≤ Real.sin (Real.pi * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1.le)
          (by nlinarith [Real.pi_pos, ht.2])
      have hα0 : sinOffWeight t = 0 := max_eq_left (by linarith)
      convert hx_deriv i t ht.1 using 1
      rw [hkVelocity_twoPointW1, hα0]; simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hx_eq i ⟨by norm_num, le_rfl⟩] at hftc
    exact sub_eq_zero.1 hftc.symm
  let g : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)) :=
    fun s ↦ twoPointW1 (x₀ 0 s) (x₀ 1 s)
  let μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ twoPointW1 (x 0 t) (x 1 t)
  have hg_const : g = fun _ : ℝ ↦ twoPointW1 0 e₀ := by
    ext s; dsimp only [g, x₀]; rfl
  have hsol := isContinuumHKSol_of_twoPointODE zero_le_one continuous_const
    sinOffWeight_isWF.continuousOn hx_eq hx_cont hx_deriv
  have hsupp_bdd : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) 1 := by
    rw [hasBoundedHistorySupport_iff_subset_closedBall]
    refine ⟨1, fun s _ y hy ↦ ?_⟩
    rw [support_twoPointW1] at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp [x₀, norm_e₀]
  have hg_diam :
      sSup ((fun s ↦ supportDiameter (g s).toProbabilityMeasure) '' Icc (-1) 0) = 1 := by
    have himg : ((fun s ↦ supportDiameter (g s).toProbabilityMeasure) '' Icc (-1) 0) = {1} := by
      ext r
      simp only [mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨s, _, rfl⟩
        rw [supportDiameter_twoPointW1]; simp [x₀, norm_e₀]
      · rintro rfl
        refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
        rw [supportDiameter_twoPointW1]; simp [x₀, norm_e₀]
    rw [himg, csSup_singleton]
  have hμ1_diam : supportDiameter (μ 1).toProbabilityMeasure = 1 := by
    dsimp only [μ]
    rw [supportDiameter_twoPointW1, hx_const_01 0, hx_const_01 1]
    simp [x₀, norm_e₀]
  refine ⟨ψ, sinOffWeight, 2, 2 / Real.pi, fun n : ℕ ↦ 2 * (n : ℝ), g, μ,
    fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ le_rfl⟩,
    ⟨0, fun _ _ _ _ ↦ by simp [ψ]⟩, sinOffWeight_isWF,
    hg_const ▸ continuousOn_const, hsupp_bdd, hsol, fun C hC ↦ ?_⟩
  rw [hg_diam, hμ1_diam, one_mul, mul_one]
  exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hC)

private noncomputable def slicePsi (x _ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 / 20 + (19 / 20) * max 0 (min 1 (⟪x, e₀⟫ - 1))

private lemma slicePsi_bounds (x y : EuclideanSpace ℝ (Fin 1)) :
    slicePsi x y ∈ Icc (1 / 20 : ℝ) 1 := by
  dsimp only [slicePsi]
  have hm : max 0 (min 1 (⟪x, e₀⟫ - 1)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private lemma slicePsi_lip (x y x' y' : EuclideanSpace ℝ (Fin 1)) :
    |slicePsi x y - slicePsi x' y'| ≤ 1 * (‖y - y'‖ + ‖x - x'‖) := by
  dsimp only [slicePsi]
  have hmin (u v : ℝ) : |min (1 : ℝ) u - min 1 v| ≤ |u - v| := by
    have hle (a b : ℝ) : min (1 : ℝ) a - min 1 b ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb, abs_nonneg]
      · rw [min_eq_left ha, min_eq_right hb]
        exact (by linarith : 1 - b ≤ a - b).trans (le_abs_self _)
      · rw [min_eq_right ha, min_eq_left hb]; exact (by linarith : a - 1 ≤ 0).trans (abs_nonneg _)
      · rw [min_eq_right ha, min_eq_right hb]; exact le_abs_self _
    exact abs_le.2 ⟨by linarith [hle v u, abs_sub_comm v u], hle u v⟩
  have hmax (u v : ℝ) : |max (0 : ℝ) u - max 0 v| ≤ |u - v| := by
    have hle (a b : ℝ) : max (0 : ℝ) a - max 0 b ≤ |a - b| :=
      (max_sub_max_le_max _ _ _ _).trans (max_le (by simp [abs_nonneg]) (le_abs_self _))
    exact abs_le.2 ⟨by linarith [hle v u, abs_sub_comm v u], hle u v⟩
  have hinner : |(⟪x, e₀⟫ - 1) - (⟪x', e₀⟫ - 1)| ≤ ‖x - x'‖ := by
    rw [show (⟪x, e₀⟫ - 1) - (⟪x', e₀⟫ - 1) = ⟪x - x', e₀⟫ by rw [inner_sub_left]; ring]
    calc |⟪x - x', e₀⟫| ≤ ‖x - x'‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = ‖x - x'‖ := by rw [norm_e₀, mul_one]
  have hdiff : |(1 / 20 + (19 / 20) * max 0 (min 1 (⟪x, e₀⟫ - 1))) -
      (1 / 20 + (19 / 20) * max 0 (min 1 (⟪x', e₀⟫ - 1)))| =
      (19 / 20) * |max 0 (min 1 (⟪x, e₀⟫ - 1)) - max 0 (min 1 (⟪x', e₀⟫ - 1))| := by
    rw [show (1 / 20 + (19 / 20) * max 0 (min 1 (⟪x, e₀⟫ - 1))) -
        (1 / 20 + (19 / 20) * max 0 (min 1 (⟪x', e₀⟫ - 1))) =
      (19 / 20) * (max 0 (min 1 (⟪x, e₀⟫ - 1)) - max 0 (min 1 (⟪x', e₀⟫ - 1))) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 20)]
  rw [hdiff]
  have h1 := (hmax _ _).trans ((hmin _ _).trans hinner)
  linarith [norm_nonneg (y - y'), norm_nonneg (x - x')]

private lemma slicePsi_continuous : Continuous (Function.uncurry slicePsi) :=
  continuous_const.add (continuous_const.mul (continuous_const.max (continuous_const.min
    (((continuous_fst.inner continuous_const).sub continuous_const)))))

private noncomputable def sliceInit (i : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then (-5 * s) • e₀ else (-5 * s + 2) • e₀

private lemma sliceInit_continuousOn (i : Fin 2) : ContinuousOn (sliceInit i) (Icc (-2) 0) := by
  match i with
  | 0 =>
    have heq : sliceInit 0 = fun s ↦ (-5 * s) • e₀ := by ext s; simp [sliceInit]
    rw [heq]
    exact ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
  | 1 =>
    have heq : sliceInit 1 = fun s ↦ (-5 * s + 2) • e₀ := by ext s; simp [sliceInit]
    rw [heq]
    exact (((continuous_const.mul continuous_id).add continuous_const).smul
      continuous_const).continuousOn

private lemma sliceLipschitz : ODE.IsRetardedLipschitz
    (fun φ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
      fun i : Fin 2 ↦ (1 / 2 : ℝ) • ∑ j : Fin 2,
        (1 * slicePsi (φ 0 i) (φ (-2) j)) • clamp1D 25 (φ (-2) j - φ 0 i)) 2 27 := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨by norm_num, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hsup0 := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
    (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Icc (-2) 0)
  have hsup2 := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
    (⟨le_rfl, by norm_num⟩ : (-2 : ℝ) ∈ Icc (-2) 0)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _))).2
    fun i ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin 2,
      ‖(1 * slicePsi (φ₁ 0 i) (φ₁ (-2) j)) • clamp1D 25 (φ₁ (-2) j - φ₁ 0 i) -
        (1 * slicePsi (φ₂ 0 i) (φ₂ (-2) j)) • clamp1D 25 (φ₂ (-2) j - φ₂ 0 i)‖ ≤
        27 * ODE.historySupNorm 2 (φ₁ - φ₂) := fun j ↦ by
    simp only [one_mul]
    let u₁ := clamp1D 25 (φ₁ (-2) j - φ₁ 0 i)
    let u₂ := clamp1D 25 (φ₂ (-2) j - φ₂ 0 i)
    have hsplit : slicePsi (φ₁ 0 i) (φ₁ (-2) j) • u₁ -
        slicePsi (φ₂ 0 i) (φ₂ (-2) j) • u₂ =
        (slicePsi (φ₁ 0 i) (φ₁ (-2) j) - slicePsi (φ₂ 0 i) (φ₂ (-2) j)) • u₁ +
          slicePsi (φ₂ 0 i) (φ₂ (-2) j) • (u₁ - u₂) := by
      rw [sub_smul, smul_sub]; abel
    have hψ_d : |slicePsi (φ₁ 0 i) (φ₁ (-2) j) - slicePsi (φ₂ 0 i) (φ₂ (-2) j)| ≤
        1 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      have hx0 := (norm_le_pi_norm ((φ₁ - φ₂) 0) i).trans hsup0
      rw [Pi.sub_apply] at hx0
      have h1' := slicePsi_lip (φ₁ 0 i) 0 (φ₂ 0 i) 0
      simp only [sub_self, norm_zero, zero_add] at h1'
      exact h1'.trans (mul_le_mul_of_nonneg_left hx0 zero_le_one)
    have hu_d : ‖u₁ - u₂‖ ≤ 2 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      refine (clamp1D_lipschitz 25 _ _).trans ?_
      rw [show (φ₁ (-2) j - φ₁ 0 i) - (φ₂ (-2) j - φ₂ 0 i) =
        (φ₁ (-2) j - φ₂ (-2) j) - (φ₁ 0 i - φ₂ 0 i) by abel]
      have h1 := (norm_le_pi_norm ((φ₁ - φ₂) (-2)) j).trans hsup2
      have h2 := (norm_le_pi_norm ((φ₁ - φ₂) 0) i).trans hsup0
      rw [Pi.sub_apply, Pi.sub_apply] at h1 h2
      exact (norm_sub_le _ _).trans (by linarith)
    rw [hsplit]
    have hp1 : ‖(slicePsi (φ₁ 0 i) (φ₁ (-2) j) - slicePsi (φ₂ 0 i) (φ₂ (-2) j)) • u₁‖ ≤
        25 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hψ_d (norm_clamp1D_le (by norm_num) _)
        (norm_nonneg _) (mul_nonneg zero_le_one (ODE.historySupNorm_nonneg _ _))).trans_eq
        (by ring)
    have hp2 : ‖slicePsi (φ₂ 0 i) (φ₂ (-2) j) • (u₁ - u₂)‖ ≤
        2 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(slicePsi_bounds (φ₂ 0 i) (φ₂ (-2) j)).1])]
      exact (mul_le_mul (slicePsi_bounds (φ₂ 0 i) (φ₂ (-2) j)).2 hu_d (norm_nonneg _)
        zero_le_one).trans_eq (by ring)
    exact (norm_add_le _ _).trans (by linarith)
  have hsum := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]))
  linarith

private lemma sliceSol_exists :
    ∃ x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ i, EqOn (x i) (sliceInit i) (Icc (-2) 0)) ∧
      (∀ i, ContinuousOn (x i) (Ici (-2))) ∧
      (∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
        (hkVelocity slicePsi (fun _ ↦ 1)
          ((twoPointW1 (x 0 (t - 2)) (x 1 (t - 2))).toProbabilityMeasure : Measure _) t (x i t))
        t) := by
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (τ := 2) (by norm_num)
    sliceLipschitz (fun s hs ↦ continuousWithinAt_pi.2 fun i ↦ (sliceInit_continuousOn i s hs))
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i t ↦ y t i
  have hx_eq : ∀ i, EqOn (x i) (sliceInit i) (Icc (-2) 0) := fun i s hs ↦ congrFun (hy.eqOn hs) i
  have hx_cont : ∀ i, ContinuousOn (x i) (Ici (-2)) := fun i ↦
    (continuous_apply i).comp_continuousOn hy.continuousOn
  have hx_clamp_deriv : ∀ i, ∀ t ∈ Ioi 0, HasDerivAt (x i)
      ((1 / 2 : ℝ) • ∑ j : Fin 2,
        ((1 : ℝ) * slicePsi (x i t) (x j (t - 2))) • clamp1D 25 (x j (t - 2) - x i t)) t := by
    intro i t ht
    convert (hasDerivAt_pi.1 (hy.hasDerivAt ht)) i using 1
    simp only [ODE.historySegment_apply, add_zero, sub_eq_add_neg, x]
  have hx_bdd : ∀ i, ∀ t ≥ -2, ‖x i t‖ ≤ 12 := fun i t ht ↦
    twoPoint_trajectory_bound (by norm_num) (by norm_num) (by norm_num)
      (fun y z ↦ by linarith [(slicePsi_bounds y z).1])
      (fun _ ↦ zero_le_one)
      hx_eq hx_cont hx_clamp_deriv (fun k s hs ↦ by
        have hs1 : -2 ≤ s := hs.1
        have hs2 : s ≤ 0 := hs.2
        match k with
        | 0 =>
          simp only [sliceInit, ↓reduceIte, norm_smul, Real.norm_eq_abs, norm_e₀, mul_one, abs_le]
          exact ⟨by nlinarith, by nlinarith⟩
        | 1 =>
          simp only [sliceInit, Fin.isValue, one_ne_zero, ↓reduceIte, norm_smul, Real.norm_eq_abs,
            norm_e₀, mul_one, abs_le]
          exact ⟨by nlinarith, by nlinarith⟩) i ht
  refine ⟨x, hx_eq, hx_cont, fun i t ht ↦ ?_⟩
  have ht0 : 0 < t := ht
  have hb0 : ‖x 0 (t - 2)‖ ≤ 12 := hx_bdd 0 (t - 2) (by linarith)
  have hb1 : ‖x 1 (t - 2)‖ ≤ 12 := hx_bdd 1 (t - 2) (by linarith)
  have hbi : ‖x i t‖ ≤ 12 := hx_bdd i t (by linarith)
  convert hx_clamp_deriv i t ht using 1
  rw [hkVelocity_twoPointW1, Fin.sum_univ_two, smul_add]
  have h0 : ‖x 0 (t - 2) - x i t‖ ≤ 25 := (norm_sub_le _ _).trans (by linarith)
  have h1 : ‖x 1 (t - 2) - x i t‖ ≤ 25 := (norm_sub_le _ _).trans (by linarith)
  rw [clamp1D_eq_of_norm_le h0, clamp1D_eq_of_norm_le h1]

/-- Counterexample to the slice-wise initial bound `\max_{s ∈ [-τ, 0]} d_X(g_s)` in Section 4
(`main.tex:798–805`): with `τ = 2`, `α ≡ 1`,
`ψ(x, y) = 1 / 20 + (19 / 20) * max 0 (min 1 (⟪x, e₀⟫ - 1))`, and
`g_s = (1/2) δ_{(-5s) e₀} + (1/2) δ_{(-5s + 2) e₀}`, every slice `g_s` (`s ∈ [-2, 0]`) has
diameter `d_X(g_s) = 2`, whereas at `t = 1` the continuum solution has
`d_X(μ_1) > 3 > 2 ≥ (\sup_{s ∈ [-2, 0]} d_X(g_s)) e^{-C · 1}` for every `C > 0`. -/
theorem erratum_section4_slice_diameter :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (α : ℝ → ℝ) (T αbar : ℝ) (tseq : ℕ → ℝ)
      (g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1))),
      (∀ y z, 0 < ψ y z) ∧ (∃ K, ∀ y z, ψ y z ≤ K) ∧
      (∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖)) ∧
      IsWFWeight α T tseq αbar ∧
      ContinuousOn g (Icc (-2) 0) ∧
      HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) 2 ∧
      IsContinuumHKSol 2 ψ α g μ ∧
      ∀ C > 0,
        sSup ((fun s ↦ supportDiameter (g s).toProbabilityMeasure) '' Icc (-2) 0) *
          Real.exp (-(C * 1)) < supportDiameter (μ 1).toProbabilityMeasure := by
  obtain ⟨x, hx_eq, hx_cont, hx_deriv⟩ := sliceSol_exists
  let u₀ : ℝ → ℝ := fun t ↦ ⟪x 0 t, e₀⟫
  let u₁ : ℝ → ℝ := fun t ↦ ⟪x 1 t, e₀⟫
  have hu₀_zero : u₀ 0 = 0 := by
    dsimp only [u₀]; rw [hx_eq 0 ⟨by norm_num, le_rfl⟩]; simp [sliceInit]
  have hu₁_zero : u₁ 0 = 2 := by
    dsimp only [u₁]; rw [hx_eq 1 ⟨by norm_num, le_rfl⟩]
    simp only [sliceInit, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, zero_add,
      real_inner_smul_left, inner_e₀_self, mul_one]
  have hu₀_cont : ContinuousOn u₀ (Icc 0 1) :=
    ((hx_cont 0).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]).inner continuousOn_const
  have hu₁_cont : ContinuousOn u₁ (Icc 0 1) :=
    ((hx_cont 1).mono fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1]).inner continuousOn_const
  have hu_deriv (k : Fin 2) : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪x k s, e₀⟫)
        ((1 / 2 : ℝ) * (slicePsi (x k t) (x 0 (t - 2)) * (⟪x 0 (t - 2), e₀⟫ - ⟪x k t, e₀⟫) +
          slicePsi (x k t) (x 1 (t - 2)) * (⟪x 1 (t - 2), e₀⟫ - ⟪x k t, e₀⟫))) t := by
    intro t ht
    convert ((hx_deriv k t ht.1).inner ℝ (hasDerivAt_const t e₀)) using 1
    rw [hkVelocity_twoPointW1, inner_add_left, inner_zero_right, zero_add,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, inner_sub_left]
    ring
  have hdel_bounds : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪x 0 (t - 2), e₀⟫ ∈ Icc (5 : ℝ) 10 ∧ ⟪x 1 (t - 2), e₀⟫ ∈ Icc (7 : ℝ) 12 := by
    intro t ht
    have ht2 : t - 2 ∈ Icc (-2 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq0 : x 0 (t - 2) = (-5 * (t - 2)) • e₀ := by rw [hx_eq 0 ht2]; simp [sliceInit]
    have heq1 : x 1 (t - 2) = (-5 * (t - 2) + 2) • e₀ := by rw [hx_eq 1 ht2]; simp [sliceInit]
    rw [heq0, heq1, real_inner_smul_left, real_inner_smul_left, inner_e₀_self, mul_one, mul_one]
    exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hu₀_le_one : ∀ t ∈ Icc (0 : ℝ) 1, u₀ t ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, ht₀_gt⟩ := hnot
    let S_gt : Set ℝ := {r ∈ Icc 0 1 | 1 < u₀ r}
    have hS_ne : S_gt.Nonempty := ⟨t₀, ht₀, ht₀_gt⟩
    have hS_bdd : BddBelow S_gt := ⟨0, fun _ hr ↦ hr.1.1⟩
    let c := sInf S_gt
    have hc_ge0 : 0 ≤ c := le_csInf hS_ne fun _ hr ↦ hr.1.1
    have hc_le1 : c ≤ 1 := (csInf_le hS_bdd ⟨ht₀, ht₀_gt⟩).trans ht₀.2
    have hle_on : ∀ r ∈ Ico 0 c, u₀ r ≤ 1 := by
      intro r hr
      by_contra hgt1
      push Not at hgt1
      have := csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hc_le1⟩, hgt1⟩
      linarith [hr.2]
    have hc_ge1 : 1 ≤ u₀ c := by
      by_contra hlt1
      push Not at hlt1
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hu₀_cont c ⟨hc_ge0, hc_le1⟩) (1 - u₀ c) (sub_pos.2 hlt1)
      obtain ⟨u, huS, huc⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c (half_pos hδ_pos))
      have hdist : dist u c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hS_bdd huS))]
        linarith
      have := (abs_lt.1 (hδ huS.1 hdist)).2
      linarith [huS.2]
    have hc_gt0 : 0 < c := lt_of_le_of_ne hc_ge0 fun h ↦ by rw [← h, hu₀_zero] at hc_ge1; linarith
    have hgr0 := le_mul_exp_add_const_of_hasDerivAt_le (K := 1 / 20) (M := 11) hc_gt0.le
      (hu₀_cont.mono (Icc_subset_Icc le_rfl hc_le1))
      (fun r hr ↦ hu_deriv 0 r ⟨hr.1, hr.2.trans_le hc_le1⟩)
      (fun r hr ↦ by
        have hr_le : u₀ r ≤ 1 := hle_on r ⟨hr.1.le, hr.2⟩
        have hψ0 : slicePsi (x 0 r) (x 0 (r - 2)) = 1 / 20 := by
          dsimp only [slicePsi, u₀] at hr_le ⊢
          rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero, add_zero]
        have hψ1 : slicePsi (x 0 r) (x 1 (r - 2)) = 1 / 20 := hψ0
        obtain ⟨h0, h1⟩ := hdel_bounds r ⟨hr.1, hr.2.trans_le hc_le1⟩
        rw [hψ0, hψ1]
        dsimp only [u₀]
        linarith [h0.2, h1.2]) c ⟨hc_gt0.le, le_rfl⟩
    rw [hu₀_zero, sub_zero, mul_zero, zero_add] at hgr0
    have hexp_ge : Real.exp (-(1 / 20 * 1)) ≤ Real.exp (-(1 / 20 * c)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hexp_gt : (10 / 11 : ℝ) < Real.exp (-(1 / 20 * 1)) := by
      linarith [Real.add_one_lt_exp (show -(1 / 20 * (1 : ℝ)) ≠ 0 by norm_num)]
    linarith
  have hu₀_at_one : u₀ 1 ≤ 1 := hu₀_le_one 1 ⟨zero_le_one, le_rfl⟩
  have hu₁_ge_two : ∀ t ∈ Icc (0 : ℝ) 1, 2 ≤ u₁ t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, ht₀_lt⟩ := hnot
    let S_lt : Set ℝ := {r ∈ Icc 0 1 | u₁ r < 2}
    have hS_ne : S_lt.Nonempty := ⟨t₀, ht₀, ht₀_lt⟩
    have hS_bdd : BddBelow S_lt := ⟨0, fun _ hr ↦ hr.1.1⟩
    let c := sInf S_lt
    have hc_ge0 : 0 ≤ c := le_csInf hS_ne fun _ hr ↦ hr.1.1
    have hc_le1 : c ≤ 1 := (csInf_le hS_bdd ⟨ht₀, ht₀_lt⟩).trans ht₀.2
    have hge_on : ∀ r ∈ Ico 0 c, 2 ≤ u₁ r := by
      intro r hr
      by_contra hlt2
      push Not at hlt2
      have := csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hc_le1⟩, hlt2⟩
      linarith [hr.2]
    have hc_le2 : u₁ c ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hu₁_cont c ⟨hc_ge0, hc_le1⟩) (u₁ c - 2) (sub_pos.2 hgt2)
      obtain ⟨u, huS, huc⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c (half_pos hδ_pos))
      have hdist : dist u c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hS_bdd huS))]
        linarith
      have := (abs_lt.1 (hδ huS.1 hdist)).1
      linarith [huS.2]
    have hc_ge2 : 2 ≤ u₁ c := by
      rcases eq_or_lt_of_le hc_ge0 with h0 | hc_pos
      · rw [← h0, hu₁_zero]
      · by_contra hlt2
        push Not at hlt2
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
          (hu₁_cont c ⟨hc_ge0, hc_le1⟩) (2 - u₁ c) (sub_pos.2 hlt2)
        let r := max 0 (c - δ / 2)
        have hr_mem : r ∈ Icc 0 1 :=
          ⟨le_max_left _ _, (max_le hc_ge0 (by linarith)).trans hc_le1⟩
        have hr_lt_c : r < c := max_lt hc_pos (by linarith)
        have hdist : dist r c < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr_lt_c.le), neg_sub]
          have : c - δ / 2 ≤ r := le_max_right _ _
          linarith
        have := (abs_lt.1 (hδ hr_mem hdist)).2
        linarith [hge_on r ⟨hr_mem.1, hr_lt_c⟩]
    have hc_eq2 : u₁ c = 2 := le_antisymm hc_le2 hc_ge2
    have hc_lt1 : c < 1 := lt_of_le_of_ne hc_le1 fun h ↦ by
      have ht₀_le_c : c ≤ t₀ := csInf_le hS_bdd ⟨ht₀, ht₀_lt⟩
      have ht₀_eq1 : t₀ = 1 := le_antisymm ht₀.2 (h ▸ ht₀_le_c)
      rw [h, ← ht₀_eq1] at hc_eq2
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
      (hu₁_cont c ⟨hc_ge0, hc_le1⟩) (1 : ℝ) zero_lt_one
    obtain ⟨u, huS, huc⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_min (lt_add_of_pos_right c (half_pos hδ_pos)) hc_lt1)
    have hcu : c ≤ u := csInf_le hS_bdd huS
    have hcu_lt : c < u := lt_of_le_of_ne hcu fun h ↦ by linarith [h ▸ huS.2, hc_eq2]
    have hgr := ge_mul_exp_add_const_of_hasDerivAt_ge (K := 1 / 20) (m := 6) hcu
      (hu₁_cont.mono (Icc_subset_Icc hc_ge0 huS.1.2))
      (fun r hr ↦ hu_deriv 1 r
        ⟨hc_ge0.trans_lt hr.1, hr.2.trans (lt_of_lt_of_le huc (min_le_right _ _))⟩)
      (fun r hr ↦ by
        have hr_mem : r ∈ Icc 0 1 := ⟨hc_ge0.trans hr.1.le, hr.2.le.trans huS.1.2⟩
        have hdist : dist r c < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1.le)]
          have hu_lt : u < c + δ / 2 := lt_of_lt_of_le huc (min_le_left _ _)
          linarith [hr.2]
        have hr_lt3 : u₁ r < 3 := by
          linarith [(abs_lt.1 (hδ hr_mem hdist)).2, hc_eq2]
        have hψ0 := (slicePsi_bounds (x 1 r) (x 0 (r - 2))).1
        have hψ1 := (slicePsi_bounds (x 1 r) (x 1 (r - 2))).1
        obtain ⟨h0, h1⟩ := hdel_bounds r ⟨hc_ge0.trans_lt hr.1,
          hr.2.trans (lt_of_lt_of_le huc (min_le_right _ _))⟩
        nlinarith [h0.1, h1.1]) u ⟨hcu, le_rfl⟩
    rw [hc_eq2] at hgr
    have hexp_lt : Real.exp (-(1 / 20 * (u - c))) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith)
    linarith [huS.2]
  have hu₁_gt_four : 4 < u₁ 1 := by
    have hgr := ge_mul_exp_add_const_of_hasDerivAt_ge (K := 1) (m := 6) zero_le_one hu₁_cont
      (fun r hr ↦ hu_deriv 1 r hr)
      (fun r hr ↦ by
        have hr_ge : 2 ≤ u₁ r := hu₁_ge_two r ⟨hr.1.le, hr.2.le⟩
        have hψ0 : slicePsi (x 1 r) (x 0 (r - 2)) = 1 := by
          dsimp only [slicePsi, u₁] at hr_ge ⊢
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          norm_num
        have hψ1 : slicePsi (x 1 r) (x 1 (r - 2)) = 1 := hψ0
        obtain ⟨h0, h1⟩ := hdel_bounds r hr
        rw [hψ0, hψ1]
        dsimp only [u₁]
        linarith [h0.1, h1.1]) 1 ⟨zero_le_one, le_rfl⟩
    rw [hu₁_zero, sub_zero, mul_one] at hgr
    have hexp_gt2 : 2 < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_lt_half : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hexp_gt2)
    linarith
  let g : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)) :=
    fun s ↦ twoPointW1 (sliceInit 0 s) (sliceInit 1 s)
  let μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ twoPointW1 (x 0 t) (x 1 t)
  have hg_cont : ContinuousOn g (Icc (-2) 0) := by
    rw [Metric.continuousOn_iff]
    intro s₀ _ ε hε
    refine ⟨ε / 10, div_pos hε (by norm_num), fun s _ hdist ↦ ?_⟩
    have hd0 : ‖sliceInit 0 s - sliceInit 0 s₀‖ ≤ 5 * dist s s₀ := by
      simp only [sliceInit, ↓reduceIte, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_e₀, mul_one,
        Real.dist_eq]
      rw [show -5 * s - -5 * s₀ = -5 * (s - s₀) by ring, abs_mul]; norm_num
    have hd1 : ‖sliceInit 1 s - sliceInit 1 s₀‖ ≤ 5 * dist s s₀ := by
      simp only [sliceInit, Fin.isValue, one_ne_zero, ↓reduceIte, ← sub_smul, norm_smul,
        Real.norm_eq_abs, norm_e₀, mul_one, Real.dist_eq]
      rw [show (-5 * s + 2) - (-5 * s₀ + 2) = -5 * (s - s₀) by ring, abs_mul]; norm_num
    exact (dist_twoPointW1_le _ _ _ _).trans_lt (by linarith)
  have hsol := isContinuumHKSol_of_twoPointODE (by norm_num) slicePsi_continuous
    isWFWeight_one_unit.continuousOn hx_eq hx_cont hx_deriv
  have hsupp_bdd : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) 2 := by
    rw [hasBoundedHistorySupport_iff_subset_closedBall]
    refine ⟨12, fun s hs y hy ↦ ?_⟩
    have hs1 : -2 ≤ s := hs.1
    have hs2 : s ≤ 0 := hs.2
    rw [support_twoPointW1] at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hy with rfl | rfl
    · simp only [sliceInit, ↓reduceIte, norm_smul, Real.norm_eq_abs, norm_e₀, mul_one, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [sliceInit, Fin.isValue, one_ne_zero, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        norm_e₀, mul_one, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
  have hg_diam :
      sSup ((fun s ↦ supportDiameter (g s).toProbabilityMeasure) '' Icc (-2) 0) = 2 := by
    have himg : ((fun s ↦ supportDiameter (g s).toProbabilityMeasure) '' Icc (-2) 0) = {2} := by
      ext r
      simp only [mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨s, _, rfl⟩
        rw [supportDiameter_twoPointW1]
        simp only [sliceInit, ↓reduceIte, one_ne_zero, ← sub_smul, norm_smul, Real.norm_eq_abs,
          norm_e₀, mul_one]; norm_num
      · rintro rfl
        refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
        rw [supportDiameter_twoPointW1]
        simp only [sliceInit, ↓reduceIte, one_ne_zero, ← sub_smul, norm_smul, Real.norm_eq_abs,
          norm_e₀, mul_one]; norm_num
    rw [himg, csSup_singleton]
  have hμ1_diam : 3 < supportDiameter (μ 1).toProbabilityMeasure := by
    dsimp only [μ]
    rw [supportDiameter_twoPointW1]
    have hinner : 3 < |⟪x 0 1 - x 1 1, e₀⟫| := by
      rw [inner_sub_left]
      exact lt_abs.2 (Or.inr (by dsimp only [u₀, u₁] at hu₀_at_one hu₁_gt_four; linarith))
    calc (3 : ℝ) < |⟪x 0 1 - x 1 1, e₀⟫| := hinner
      _ ≤ ‖x 0 1 - x 1 1‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = ‖x 0 1 - x 1 1‖ := by rw [norm_e₀, mul_one]
  refine ⟨slicePsi, fun _ ↦ 1, 1, 1, fun n : ℕ ↦ (n : ℝ), g, μ,
    fun y z ↦ lt_of_lt_of_le (by norm_num) (slicePsi_bounds y z).1,
    ⟨1, fun y z ↦ (slicePsi_bounds y z).2⟩,
    ⟨1, slicePsi_lip⟩, isWFWeight_one_unit, hg_cont, hsupp_bdd, hsol, fun C hC ↦ ?_⟩
  rw [hg_diam, mul_one]
  have hexp_lt : Real.exp (-C) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hC)
  linarith

end ContinuumCounterexamples

end Papers.arxiv_2306_07658.Errata
