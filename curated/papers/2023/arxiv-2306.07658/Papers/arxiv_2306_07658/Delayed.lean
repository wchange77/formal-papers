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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_07658.DelayedBounds

import PaperLib.Analysis.ODE.RetardedEquation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Consensus for the Delayed Hegselmann-Krause Model

Formalization of the two-step diameter contraction (`Lemma \ref{L5gen}`), exponential consensus
theorem (`Theorem \ref{consgen}`), zero-delay comparison remark, and non-degenerate global
retarded-ODE witness from Section 3 of Continelli and Pignotti, *Convergence to consensus results
for Hegselmann-Krause type models with attractive-lacking interaction* (`arXiv:2306.07658v1`).

## Main declarations

* Two-step diameter contraction (`\ref{L5gen}`, `\eqref{n-2gen}`):
  `Papers.«arxiv-2306.07658».delayedContractConst`,
  `Papers.«arxiv-2306.07658».delayedContractConst_mem_Ioo`,
  `Papers.«arxiv-2306.07658».agentDiameter_tseq_le_mul_historyDiameter_of_isDelayedSol`.
* Exponential convergence (`Theorem \ref{consgen}`, `\eqref{10gen}`–`\eqref{estgen}`) and
  zero-delay comparison: `Papers.«arxiv-2306.07658».delayedStepContractConst`,
  `Papers.«arxiv-2306.07658».delayedExpDecayRate`,
  `Papers.«arxiv-2306.07658».historyDiameter_tseq_mul_three_le_of_step_lb`,
  `Papers.«arxiv-2306.07658».delayed_exp_decay_of_step_lb`,
  `Papers.«arxiv-2306.07658».delayed_exp_decay`,
  `Papers.«arxiv-2306.07658».delayed_exp_decay_uniform`,
  `Papers.«arxiv-2306.07658».convergesToConsensus_of_isDelayedSol`,
  `Papers.«arxiv-2306.07658».delayedContractConst_zero_delay`,
  `Papers.«arxiv-2306.07658».delayed_τ0_rate_ge_undelayed_rate`,
  `Papers.«arxiv-2306.07658».delayed_zero_delay_exp_decay`.
* Non-degenerate witness: `Papers.«arxiv-2306.07658».exists_nondegenerate_isDelayedSol`.

## Source correspondence

* Section 3 (`\eqref{tnbartau}`, Lemma `\ref{L5gen}`, Theorem `\ref{consgen}`,
  `\eqref{10gen}`–`\eqref{estgen}`, and the zero-delay remark) in
  `main.tex` (`arXiv:2306.07658v1`).

## Implementation notes

* `\eqref{estgen}` with delay shift `3T - τ` requires `\eqref{tnbartau}` (`τ ≤ t_n - t_{n-1}`);
  under `(WF)` alone, grouping steps via `IsWFWeight.exists_delayed_subseq` replaces `T` by `T + τ`
  and yields the unconditional shift `3T + 2τ` (`delayed_exp_decay`, `delayed_exp_decay_uniform`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section ContractionEstimate

/-- Two-step contraction constant
`C = max (1 - exp(-K(T + τ))) (1 - ψ₀ exp(-KT) αbar)` from `\ref{L5gen}`. -/
noncomputable def delayedContractConst {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ αbar M₀ : ℝ) : ℝ :=
  max (1 - Real.exp (-(influenceSupNorm ψ * (T + τ))))
    (1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».delayedContractConst`. -/
lemma delayedContractConst_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T τ αbar M₀ : ℝ) :
    delayedContractConst ψ T τ αbar M₀ =
      max (1 - Real.exp (-(influenceSupNorm ψ * (T + τ))))
        (1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar) := rfl

private lemma psiMinOnBall_le_influenceSupNorm {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K) (hψ_cont : Continuous (Function.uncurry ψ))
    {M : ℝ} (hM : 0 ≤ M) :
    psiMinOnBall ψ M ≤ influenceSupNorm ψ :=
  (psiMinOnBall_le hψ_cont (norm_zero.le.trans hM) (norm_zero.le.trans hM)).trans
    (psi_le_influenceSupNorm hψ_bdd 0 0)

/-- Any `(WF)` weight satisfies `αbar ≤ T`. -/
theorem IsWFWeight.alphaBar_le_T {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hWF : IsWFWeight α T tseq αbar) : αbar ≤ T := by
  have hle : tseq 0 ≤ tseq 1 := (hWF.strictMono (Nat.zero_lt_one)).le
  have hcont_Icc : ContinuousOn α (uIcc (tseq 0) (tseq 1)) := by
    rw [uIcc_of_le hle]
    exact hWF.continuousOn.mono fun t ht ↦ by
      simp only [mem_Ici]; exact (hWF.tseq_nonneg 0).trans ht.1
  have hint_le : ∫ t in tseq 0..tseq 1, α t ≤ ∫ _ in tseq 0..tseq 1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hle hcont_Icc.integrableOn_Icc.intervalIntegrable
      intervalIntegrable_const fun t ht ↦ hWF.le_one ((hWF.tseq_nonneg 0).trans ht.1)
  have h1 : ∫ _ in tseq 0..tseq 1, (1 : ℝ) = tseq 1 - tseq 0 := by simp
  have hstep := hWF.step_le (n := 1) le_rfl
  have hge := hWF.integral_ge (n := 1) le_rfl
  simp only [Nat.sub_self] at hstep hge
  linarith

private lemma psiMinOnBall_mul_exp_lt_one {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M₀ : ℝ}
    (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar < 1 := by
  have hK_pos := influenceSupNorm_pos hψ_pos hψ_bdd
  have hu_pos : 0 < influenceSupNorm ψ * T := mul_pos hK_pos hT
  have hu_lt_exp : influenceSupNorm ψ * T < Real.exp (influenceSupNorm ψ * T) :=
    lt_trans (by linarith) (Real.add_one_lt_exp hu_pos.ne')
  have hprod_lt : influenceSupNorm ψ * T * Real.exp (-(influenceSupNorm ψ * T)) < 1 := by
    have hmul := mul_lt_mul_of_pos_right hu_lt_exp (Real.exp_pos (-(influenceSupNorm ψ * T)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hψ₀_le := psiMinOnBall_le_influenceSupNorm hψ_bdd hψ_cont hM₀
  have hexp := Real.exp_pos (-(influenceSupNorm ψ * T))
  have hle : psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar ≤
      influenceSupNorm ψ * Real.exp (-(influenceSupNorm ψ * T)) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_right hψ₀_le hexp.le) hαbar_le hαbar_pos.le
      (mul_nonneg hK_pos.le hexp.le)
  linarith

/-- Strict inclusion `delayedContractConst ψ T τ αbar M₀ ∈ (0, 1)`. -/
theorem delayedContractConst_mem_Ioo {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T τ αbar M₀ : ℝ}
    (hT : 0 < T) (hτ : 0 ≤ τ) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    delayedContractConst ψ T τ αbar M₀ ∈ Ioo 0 1 := by
  have hK_pos : 0 < influenceSupNorm ψ := influenceSupNorm_pos hψ_pos hψ_bdd
  have hψ₀_pos : 0 < psiMinOnBall ψ M₀ := psiMinOnBall_pos hψ_pos hψ_cont hM₀
  have h1_pos : 0 < 1 - Real.exp (-(influenceSupNorm ψ * (T + τ))) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
  have h1_lt : 1 - Real.exp (-(influenceSupNorm ψ * (T + τ))) < 1 :=
    sub_lt_self _ (Real.exp_pos _)
  have h2_pos : 0 < 1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar :=
    sub_pos.mpr (psiMinOnBall_mul_exp_lt_one hψ_pos hψ_bdd hψ_cont hT hαbar_pos hαbar_le hM₀)
  have h2_lt : 1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar < 1 :=
    sub_lt_self _ (mul_pos (mul_pos hψ₀_pos (Real.exp_pos _)) hαbar_pos)
  exact ⟨lt_max_of_lt_left h1_pos, max_lt h1_lt h2_lt⟩

private lemma integral_exp_neg_mul_sub (K a b : ℝ) :
    ∫ s in a..b, Real.exp (-(K * (b - s))) * K = 1 - Real.exp (-(K * (b - a))) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hint : ∫ s in a..b, Real.exp (-(K * (b - s))) * K =
        Real.exp (-(K * b)) * ((∫ s in a..b, Real.exp (K * s)) * K) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hint, intervalIntegral.integral_comp_mul_left Real.exp hK, integral_exp, smul_eq_mul,
      show K⁻¹ * (Real.exp (K * b) - Real.exp (K * a)) * K =
        Real.exp (K * b) - Real.exp (K * a) by field_simp, mul_sub, ← Real.exp_add, ← Real.exp_add,
      show -(K * b) + K * b = 0 by ring, Real.exp_zero]
    congr 2; ring

private lemma delayed_case2_deriv_le {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (v : EuclideanSpace ℝ (Fin d)) {n : ℕ} (i j : Fin N)
    (hpos : ∀ s ∈ Icc (tseq (n - 1) - τ) (tseq n), 0 ≤ ⟪x i s - x j s, v⟫)
    {t : ℝ} (ht : t ∈ Ioo (tseq (n - 1)) (tseq n)) :
    ((N : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i,
        α t * ψ (x i t) (x l (t - τ)) * ⟪x l (t - τ) - x i t, v⟫ -
      ((N : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase j,
        α t * ψ (x j t) (x l (t - τ)) * ⟪x l (t - τ) - x j t, v⟫ ≤
      -(influenceSupNorm ψ * ⟪x i t - x j t, v⟫) +
        (influenceSupNorm ψ - psiMinOnBall ψ (initHistoryMax x₀ τ) * α t) *
          (maxInnerHistory x (tseq (n - 1)) τ v - minInnerHistory x (tseq (n - 1)) τ v) := by
  let K := influenceSupNorm ψ
  let ψ₀ := psiMinOnBall ψ (initHistoryMax x₀ τ)
  let M := maxInnerHistory x (tseq (n - 1)) τ v
  let m := minInnerHistory x (tseq (n - 1)) τ v
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1 := fun _ hr ↦ ⟨hWF.nonneg hr, hWF.le_one hr⟩
  have ht0 : 0 ≤ t := (hWF.tseq_nonneg (n - 1)).trans ht.1.le
  have hbd_it := inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx
    (S := tseq (n - 1)) (hWF.tseq_nonneg (n - 1)) v i (t := t) (by linarith [ht.1])
  have hbd_jt := inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx
    (S := tseq (n - 1)) (hWF.tseq_nonneg (n - 1)) v j (t := t) (by linarith [ht.1])
  have hbd_ltau : ∀ l, m ≤ ⟪x l (t - τ), v⟫ ∧ ⟪x l (t - τ), v⟫ ≤ M := fun l ↦
    inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx
      (S := tseq (n - 1)) (hWF.tseq_nonneg (n - 1)) v l (t := t - τ) (by linarith [ht.1])
  have hS1_term : ∀ l ∈ Finset.univ.erase i,
      α t * ψ (x i t) (x l (t - τ)) * ⟪x l (t - τ) - x i t, v⟫ ≤
        ψ₀ * α t * (⟪x l (t - τ), v⟫ - M) + K * (M - ⟪x i t, v⟫) := fun l _ ↦ by
    have hψ_lb := psiMinOnBall_le_of_isDelayedSol hN hτ hψ_pos hψ_bdd hψ_cont hα_range hx i l ht0
    have hψ_ub := psi_le_influenceSupNorm hψ_bdd (x i t) (x l (t - τ))
    have hle1 := (mul_le_mul_of_nonneg_right hψ_lb (hWF.nonneg ht0)).trans_eq (mul_comm _ _)
    have hle2 := (mul_le_of_le_one_left (hψ_pos _ _).le (hWF.le_one ht0)).trans hψ_ub
    have h1 : α t * ψ (x i t) (x l (t - τ)) * (⟪x l (t - τ), v⟫ - M) ≤
        ψ₀ * α t * (⟪x l (t - τ), v⟫ - M) := by nlinarith [(hbd_ltau l).2]
    have h2 : α t * ψ (x i t) (x l (t - τ)) * (M - ⟪x i t, v⟫) ≤ K * (M - ⟪x i t, v⟫) := by
      nlinarith [hbd_it.2]
    rw [inner_sub_left, show ⟪x l (t - τ), v⟫ - ⟪x i t, v⟫ =
      (⟪x l (t - τ), v⟫ - M) + (M - ⟪x i t, v⟫) by ring, mul_add]
    linarith
  have hS2_term : ∀ l ∈ Finset.univ.erase j,
      -(α t * ψ (x j t) (x l (t - τ)) * ⟪x l (t - τ) - x j t, v⟫) ≤
        K * (⟪x j t, v⟫ - m) + ψ₀ * α t * (m - ⟪x l (t - τ), v⟫) := fun l _ ↦ by
    have hψ_lb := psiMinOnBall_le_of_isDelayedSol hN hτ hψ_pos hψ_bdd hψ_cont hα_range hx j l ht0
    have hψ_ub := psi_le_influenceSupNorm hψ_bdd (x j t) (x l (t - τ))
    have hle1 := (mul_le_of_le_one_left (hψ_pos _ _).le (hWF.le_one ht0)).trans hψ_ub
    have hle2 := (mul_le_mul_of_nonneg_right hψ_lb (hWF.nonneg ht0)).trans_eq (mul_comm _ _)
    have h1 : α t * ψ (x j t) (x l (t - τ)) * (⟪x j t, v⟫ - m) ≤ K * (⟪x j t, v⟫ - m) := by
      nlinarith [hbd_jt.1]
    have h2 : α t * ψ (x j t) (x l (t - τ)) * (m - ⟪x l (t - τ), v⟫) ≤
        ψ₀ * α t * (m - ⟪x l (t - τ), v⟫) := by nlinarith [(hbd_ltau l).1]
    rw [inner_sub_left, show -(α t * ψ (x j t) (x l (t - τ)) * (⟪x l (t - τ), v⟫ - ⟪x j t, v⟫)) =
      α t * ψ (x j t) (x l (t - τ)) * (⟪x j t, v⟫ - m) +
      α t * ψ (x j t) (x l (t - τ)) * (m - ⟪x l (t - τ), v⟫) by ring]
    linarith
  have hsum_i := Finset.sum_le_sum hS1_term
  have hsum_j := Finset.sum_le_sum hS2_term
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hsum_i
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hsum_j
  have hfull_i := Finset.sum_erase_add Finset.univ (fun l ↦ ⟪x l (t - τ), v⟫ - M)
    (Finset.mem_univ i)
  have hfull_j := Finset.sum_erase_add Finset.univ (fun l ↦ m - ⟪x l (t - τ), v⟫)
    (Finset.mem_univ j)
  have hfull_sum : (∑ l : Fin N, (⟪x l (t - τ), v⟫ - M)) +
      (∑ l : Fin N, (m - ⟪x l (t - τ), v⟫)) = (N : ℝ) * (m - M) := by
    rw [← Finset.sum_add_distrib]
    simp only [sub_add_sub_cancel', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have htau_nonneg : 0 ≤ ⟪x i (t - τ) - x j (t - τ), v⟫ :=
    hpos (t - τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [inner_sub_left] at htau_nonneg
  have hcomb_sum : (∑ l ∈ Finset.univ.erase i, (⟪x l (t - τ), v⟫ - M)) +
      (∑ l ∈ Finset.univ.erase j, (m - ⟪x l (t - τ), v⟫)) ≤ ((N : ℝ) - 1) * (m - M) := by
    linarith
  have hmul_sum := mul_le_mul_of_nonneg_left hcomb_sum
    (mul_nonneg (psiMinOnBall_pos hψ_pos hψ_cont (initHistoryMax_nonneg x₀ τ)).le (hWF.nonneg ht0))
  rw [mul_add] at hmul_sum
  have htot_sum : (∑ l ∈ Finset.univ.erase i,
        α t * ψ (x i t) (x l (t - τ)) * ⟪x l (t - τ) - x i t, v⟫) -
      (∑ l ∈ Finset.univ.erase j,
        α t * ψ (x j t) (x l (t - τ)) * ⟪x l (t - τ) - x j t, v⟫) ≤
      ((N : ℝ) - 1) * (-(K * ⟪x i t - x j t, v⟫) + (K - ψ₀ * α t) * (M - m)) := by
    rw [inner_sub_left]; linarith
  calc ((N : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i,
        α t * ψ (x i t) (x l (t - τ)) * ⟪x l (t - τ) - x i t, v⟫ -
      ((N : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase j,
        α t * ψ (x j t) (x l (t - τ)) * ⟪x l (t - τ) - x j t, v⟫
    _ = ((N : ℝ) - 1)⁻¹ * ((∑ l ∈ Finset.univ.erase i,
          α t * ψ (x i t) (x l (t - τ)) * ⟪x l (t - τ) - x i t, v⟫) -
        (∑ l ∈ Finset.univ.erase j,
          α t * ψ (x j t) (x l (t - τ)) * ⟪x l (t - τ) - x j t, v⟫)) := by ring
    _ ≤ ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) *
          (-(K * ⟪x i t - x j t, v⟫) + (K - ψ₀ * α t) * (M - m))) :=
        mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hN1_pos.le)
    _ = -(K * ⟪x i t - x j t, v⟫) + (K - ψ₀ * α t) * (M - m) := by
        rw [← mul_assoc, inv_mul_cancel₀ hN1_pos.ne', one_mul]

private lemma delayed_case2_gronwall {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {n : ℕ} (hn : 2 ≤ n) (i j : Fin N)
    (hpos : ∀ s ∈ Icc (tseq (n - 1) - τ) (tseq n), 0 ≤ ⟪x i s - x j s, v⟫) :
    ⟪x i (tseq n) - x j (tseq n), v⟫ ≤
      (1 - psiMinOnBall ψ (initHistoryMax x₀ τ) * Real.exp (-(influenceSupNorm ψ * T)) * αbar) *
        historyDiameter x (tseq (n - 1)) τ := by
  let K := influenceSupNorm ψ
  let ψ₀ := psiMinOnBall ψ (initHistoryMax x₀ τ)
  let M := maxInnerHistory x (tseq (n - 1)) τ v
  let m := minInnerHistory x (tseq (n - 1)) τ v
  let a := tseq (n - 1)
  let b := tseq n
  have hab_lt : a < b := hWF.strictMono (by omega : n - 1 < n)
  have ha0 : 0 ≤ a := hWF.tseq_nonneg (n - 1)
  have hψ₀_pos : 0 < ψ₀ := psiMinOnBall_pos hψ_pos hψ_cont (initHistoryMax_nonneg x₀ τ)
  have hψ₀_le : ψ₀ ≤ K :=
    psiMinOnBall_le_influenceSupNorm hψ_bdd hψ_cont (initHistoryMax_nonneg x₀ τ)
  have hα_cont_Icc : ContinuousOn α (uIcc a b) := by
    rw [uIcc_of_le hab_lt.le]
    exact hWF.continuousOn.mono fun s hs ↦ by simp only [mem_Ici]; exact ha0.trans hs.1
  have hα_cont_Icc' : ContinuousOn α (Icc a b) := by rwa [uIcc_of_le hab_lt.le] at hα_cont_Icc
  have hf_cont : ContinuousOn (fun s ↦ ⟪x i s - x j s, v⟫) (Icc a b) :=
    (((hx.continuousOn i).sub (hx.continuousOn j)).mono fun s hs ↦ by
      simp only [mem_Ici]; linarith [hs.1]).inner continuousOn_const
  have hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ ⟪x i s - x j s, v⟫)
      (((N : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i,
          α t * ψ (x i t) (x l (t - τ)) * ⟪x l (t - τ) - x i t, v⟫ -
        ((N : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase j,
          α t * ψ (x j t) (x l (t - τ)) * ⟪x l (t - τ) - x j t, v⟫) t := fun t ht ↦ by
    have hsub := (inner_hasDerivAt_of_isDelayedSol hx v i (ha0.trans_lt ht.1)).sub
      (inner_hasDerivAt_of_isDelayedSol hx v j (ha0.trans_lt ht.1))
    convert hsub using 1
    ext s
    exact inner_sub_left (x i s) (x j s) v
  have hgr := le_mul_exp_add_integral_of_hasDerivAt_le (K := K)
    (h := fun s ↦ (K - ψ₀ * α s) * (M - m)) hab_lt.le hf_cont hf_deriv
    (((continuousOn_const.sub (continuousOn_const.mul hα_cont_Icc'))).mul continuousOn_const)
    (fun t ht ↦ by
      dsimp only [K, ψ₀, M, m]
      exact (delayed_case2_deriv_le hN hτ hψ_pos hψ_bdd hψ_cont hWF hx v i j hpos
        ht).trans_eq (by ring))
    b ⟨hab_lt.le, le_rfl⟩
  have hx_Icc : ∀ k, ContinuousOn (x k) (Icc (a - τ) a) :=
    fun k ↦ (hx.continuousOn k).mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]
  have hosc :=
    maxInnerHistory_sub_minInnerHistory_le_historyDiameter (by omega) hτ hx_Icc hv.le
  have hfa_le : ⟪x i a - x j a, v⟫ ≤ historyDiameter x a τ :=
    ((real_inner_le_norm _ v).trans_eq (by rw [hv, mul_one])).trans
      (norm_sub_le_historyDiameter hx_Icc ⟨sub_le_self a hτ, le_rfl⟩ ⟨sub_le_self a hτ, le_rfl⟩)
  have hker_cont : ContinuousOn (fun s ↦ Real.exp (-(K * (b - s)))) (uIcc a b) :=
    Continuous.continuousOn (by fun_prop)
  have hker_int : IntervalIntegrable (fun s ↦ Real.exp (-(K * (b - s))) * K) volume a b :=
    (hker_cont.mul continuousOn_const).integrableOn_Icc.intervalIntegrable
  have hαker_int : IntervalIntegrable (fun s ↦ Real.exp (-(K * (b - s))) * α s) volume a b :=
    (hker_cont.mul hα_cont_Icc).integrableOn_Icc.intervalIntegrable
  have hint_pos : 0 ≤ ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) :=
    intervalIntegral.integral_nonneg hab_lt.le fun s hs ↦ mul_nonneg (Real.exp_pos _).le <| by
      have hαs := hWF.le_one (ha0.trans hs.1); nlinarith
  have hint_eq : (∫ s in a..b, Real.exp (-(K * (b - s))) * ((K - ψ₀ * α s) * (M - m))) =
      (M - m) * ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hint_split : (∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s)) =
      1 - Real.exp (-(K * (b - a))) - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
    have hcongr : (∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s)) =
        ∫ s in a..b,
          (Real.exp (-(K * (b - s))) * K - ψ₀ * (Real.exp (-(K * (b - s))) * α s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub hker_int (hαker_int.const_mul ψ₀),
      intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub]
  have hstep_ub : b - a ≤ T := hWF.step_le (n := n) (by omega)
  have hint_α_lb : Real.exp (-(K * T)) * αbar ≤ ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
    have hmono := intervalIntegral.integral_mono_on hab_lt.le
      ((hα_cont_Icc.integrableOn_Icc.intervalIntegrable).const_mul _) hαker_int fun s hs ↦ by
        have hle : b - s ≤ T := by linarith [hs.1, hstep_ub]
        have hexp : Real.exp (-(K * T)) ≤ Real.exp (-(K * (b - s))) :=
          Real.exp_le_exp.mpr (by nlinarith [(influenceSupNorm_pos hψ_pos hψ_bdd).le])
        exact mul_le_mul_of_nonneg_right hexp (hWF.nonneg (ha0.trans hs.1))
    rw [intervalIntegral.integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left (hWF.integral_ge (n := n) (by omega))
      (Real.exp_pos _).le).trans hmono
  have h1 := mul_le_mul_of_nonneg_left hfa_le (Real.exp_pos (-(K * (b - a)))).le
  have h2 := mul_le_mul_of_nonneg_right hosc hint_pos
  have h3 : 1 - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s ≤
      1 - ψ₀ * Real.exp (-(K * T)) * αbar := by nlinarith
  have hcomb : ⟪x i b - x j b, v⟫ ≤
      historyDiameter x a τ * (1 - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s) := by
    calc ⟪x i b - x j b, v⟫
      _ ≤ Real.exp (-(K * (b - a))) * ⟪x i a - x j a, v⟫ +
          ∫ s in a..b, Real.exp (-(K * (b - s))) * ((K - ψ₀ * α s) * (M - m)) := hgr
      _ = Real.exp (-(K * (b - a))) * ⟪x i a - x j a, v⟫ +
          (M - m) * ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) := by rw [hint_eq]
      _ ≤ Real.exp (-(K * (b - a))) * historyDiameter x a τ +
          historyDiameter x a τ *
            ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) := add_le_add h1 h2
      _ = historyDiameter x a τ *
            (1 - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s) := by rw [hint_split]; ring
  exact hcomb.trans
    ((mul_le_mul_of_nonneg_left h3 (historyDiameter_nonneg x a τ)).trans_eq (mul_comm _ _))

/-- Two-step diameter contraction `\ref{L5gen}` (`\eqref{n-2gen}`): under `\eqref{tnbartau}`,
`d(t_n) ≤ C D_{n-2}` for all `n ≥ 2`. -/
theorem agentDiameter_tseq_le_mul_historyDiameter_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    (hstep_lb : ∀ k, 1 ≤ k → τ ≤ tseq k - tseq (k - 1))
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {n : ℕ} (hn : 2 ≤ n) :
    agentDiameter x (tseq n) ≤
      delayedContractConst ψ T τ αbar (initHistoryMax x₀ τ) *
        historyDiameter x (tseq (n - 2)) τ := by
  let C := delayedContractConst ψ T τ αbar (initHistoryMax x₀ τ)
  have hC_nonneg : 0 ≤ C := (delayedContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos hτ
    hWF.alphaBar_pos hWF.alphaBar_le_T (initHistoryMax_nonneg x₀ τ)).1.le
  refine agentDiameter_le (mul_nonneg hC_nonneg (historyDiameter_nonneg _ _ _)) fun i j ↦ ?_
  by_cases hzero : x i (tseq n) - x j (tseq n) = 0
  · rw [hzero, norm_zero]; exact mul_nonneg hC_nonneg (historyDiameter_nonneg _ _ _)
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm hzero
  rw [← hv_eq]
  by_cases hcase : ∃ tbar ∈ Icc (tseq (n - 1) - τ) (tseq n), ⟪x i tbar - x j tbar, v⟫ < 0
  · obtain ⟨tbar, htbar, hlt⟩ := hcase
    have hlb := hstep_lb (n - 1) (by omega)
    rw [show (n - 1) - 1 = n - 2 by omega] at hlb
    have h4 := inner_sub_le_of_isDelayedSol hN hτ hψ_pos hψ_bdd hWF hx hv_norm (n - 2) i j
      (by linarith [htbar.1]) htbar.2
    have hdiff_ub : tseq n - tbar ≤ T + τ := by
      have hub := hWF.step_le (n := n) (by omega); linarith [htbar.1]
    have hexp_le : Real.exp (-(influenceSupNorm ψ * (T + τ))) ≤
        Real.exp (-(influenceSupNorm ψ * (tseq n - tbar))) :=
      Real.exp_le_exp.mpr (by nlinarith [(influenceSupNorm_pos hψ_pos hψ_bdd).le])
    have h1m_le : 1 - Real.exp (-(influenceSupNorm ψ * (tseq n - tbar))) ≤ C :=
      (sub_le_sub_left hexp_le 1).trans (le_max_left _ _)
    have hneg_term := mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos (-(influenceSupNorm ψ * (tseq n - tbar)))).le hlt.le
    exact (h4.trans (by linarith)).trans
      (mul_le_mul_of_nonneg_right h1m_le (historyDiameter_nonneg _ _ _))
  · push Not at hcase
    have hgr := delayed_case2_gronwall hN hτ hψ_pos hψ_bdd hψ_cont hWF hx hv_norm hn i j hcase
    have hD_le := historyDiameter_tseq_le_of_le hN hτ hψ_pos hψ_bdd hWF hx (m := n - 2)
      (n := n - 1) (by omega)
    have hpos1 : 0 ≤ 1 - psiMinOnBall ψ (initHistoryMax x₀ τ) *
        Real.exp (-(influenceSupNorm ψ * T)) * αbar :=
      sub_nonneg.mpr (psiMinOnBall_mul_exp_lt_one hψ_pos hψ_bdd hψ_cont hWF.T_pos hWF.alphaBar_pos
        hWF.alphaBar_le_T (initHistoryMax_nonneg x₀ τ)).le
    exact hgr.trans ((mul_le_mul_of_nonneg_left hD_le hpos1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (historyDiameter_nonneg _ _ _)))

end ContractionEstimate

section ExponentialConsensus

/-- Three-step contraction factor `C̃ = 1 - exp(-KT)(1 - C)` from `\eqref{10gen}`. -/
noncomputable def delayedStepContractConst {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ αbar M₀ : ℝ) : ℝ :=
  1 - Real.exp (-(influenceSupNorm ψ * T)) * (1 - delayedContractConst ψ T τ αbar M₀)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».delayedStepContractConst`. -/
lemma delayedStepContractConst_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T τ αbar M₀ : ℝ) :
    delayedStepContractConst ψ T τ αbar M₀ =
      1 - Real.exp (-(influenceSupNorm ψ * T)) * (1 - delayedContractConst ψ T τ αbar M₀) := rfl

/-- Strict inclusion `delayedStepContractConst ψ T τ αbar M₀ ∈ (0, 1)`. -/
theorem delayedStepContractConst_mem_Ioo {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T τ αbar M₀ : ℝ}
    (hT : 0 < T) (hτ : 0 ≤ τ) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    delayedStepContractConst ψ T τ αbar M₀ ∈ Ioo 0 1 := by
  have hC := delayedContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hT hτ hαbar_pos hαbar_le hM₀
  have hKT_pos : 0 < influenceSupNorm ψ * T := mul_pos (influenceSupNorm_pos hψ_pos hψ_bdd) hT
  have hexp_pos : 0 < Real.exp (-(influenceSupNorm ψ * T)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(influenceSupNorm ψ * T)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hprod_pos : 0 < Real.exp (-(influenceSupNorm ψ * T)) *
      (1 - delayedContractConst ψ T τ αbar M₀) := mul_pos hexp_pos (sub_pos.mpr hC.2)
  have hprod_lt : Real.exp (-(influenceSupNorm ψ * T)) *
      (1 - delayedContractConst ψ T τ αbar M₀) < 1 := by nlinarith [hC.1, hC.2]
  exact ⟨sub_pos.mpr hprod_lt, sub_lt_self _ hprod_pos⟩

/-- Explicit exponential decay rate `γ̃ = (3T)⁻¹ log (C̃⁻¹)` from `Theorem \ref{consgen}`. -/
noncomputable def delayedExpDecayRate {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T τ αbar M₀ : ℝ) : ℝ :=
  (3 * T)⁻¹ * Real.log (delayedStepContractConst ψ T τ αbar M₀)⁻¹

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».delayedExpDecayRate`. -/
lemma delayedExpDecayRate_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T τ αbar M₀ : ℝ) :
    delayedExpDecayRate ψ T τ αbar M₀ =
      (3 * T)⁻¹ * Real.log (delayedStepContractConst ψ T τ αbar M₀)⁻¹ := rfl

/-- Positivity `delayedExpDecayRate ψ T τ αbar M₀ > 0`. -/
theorem delayedExpDecayRate_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T τ αbar M₀ : ℝ}
    (hT : 0 < T) (hτ : 0 ≤ τ) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    0 < delayedExpDecayRate ψ T τ αbar M₀ := by
  have hCtilde :=
    delayedStepContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hT hτ hαbar_pos hαbar_le hM₀
  exact mul_pos (inv_pos.mpr (by linarith)) (Real.log_pos ((one_lt_inv₀ hCtilde.1).mpr hCtilde.2))

private lemma delayedStepContractConst_mono {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ)) {T τ αbar M₁ M₂ : ℝ}
    (hαbar : 0 ≤ αbar) (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    delayedStepContractConst ψ T τ αbar M₁ ≤ delayedStepContractConst ψ T τ αbar M₂ := by
  have hpsi := psiMinOnBall_antitone hψ_cont hM₁ hM
  have hexp := (Real.exp_pos (-(influenceSupNorm ψ * T))).le
  have hmul : psiMinOnBall ψ M₂ * Real.exp (-(influenceSupNorm ψ * T)) * αbar ≤
      psiMinOnBall ψ M₁ * Real.exp (-(influenceSupNorm ψ * T)) * αbar :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpsi hexp) hαbar
  have hC : delayedContractConst ψ T τ αbar M₁ ≤ delayedContractConst ψ T τ αbar M₂ :=
    max_le_max_left _ (sub_le_sub_left hmul 1)
  have hprod : Real.exp (-(influenceSupNorm ψ * T)) * (1 - delayedContractConst ψ T τ αbar M₂) ≤
      Real.exp (-(influenceSupNorm ψ * T)) * (1 - delayedContractConst ψ T τ αbar M₁) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hC 1) hexp
  dsimp only [delayedStepContractConst]
  linarith

/-- Three-step contraction `\eqref{10gen}`: `D_{n+1} ≤ C̃ D_{n-2}` for `n ≥ 2` under
`\eqref{tnbartau}`. -/
theorem historyDiameter_tseq_succ_le_mul_of_step_lb {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    (hstep_lb : ∀ k, 1 ≤ k → τ ≤ tseq k - tseq (k - 1))
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {n : ℕ} (hn : 2 ≤ n) :
    historyDiameter x (tseq (n + 1)) τ ≤
      delayedStepContractConst ψ T τ αbar (initHistoryMax x₀ τ) *
        historyDiameter x (tseq (n - 2)) τ := by
  have hstep_n1 := hstep_lb (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep_n1
  have h1 := historyDiameter_tseq_succ_le_weighted_sum hN hτ hψ_pos hψ_bdd hWF hx n hstep_n1
  have h2 := agentDiameter_tseq_le_mul_historyDiameter_of_isDelayedSol hN hτ hψ_pos hψ_bdd hψ_cont
    hWF hstep_lb hx hn
  have h3 := historyDiameter_tseq_le_of_le hN hτ hψ_pos hψ_bdd hWF hx (m := n - 2) (n := n)
    (by omega)
  have hexp_nonneg : 0 ≤ Real.exp (-(influenceSupNorm ψ * T)) := (Real.exp_pos _).le
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-(influenceSupNorm ψ * T)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    nlinarith [(influenceSupNorm_pos hψ_pos hψ_bdd).le, hWF.T_pos]
  rw [delayedStepContractConst_def]
  nlinarith

/-- Geometric decay `\eqref{11gen}` along `t_{3n}`: `D_{3n} ≤ C̃^n D_0` under `\eqref{tnbartau}`. -/
theorem historyDiameter_tseq_mul_three_le_of_step_lb {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    (hstep_lb : ∀ k, 1 ≤ k → τ ≤ tseq k - tseq (k - 1))
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x) (n : ℕ) :
    historyDiameter x (tseq (3 * n)) τ ≤
      delayedStepContractConst ψ T τ αbar (initHistoryMax x₀ τ) ^ n *
        historyDiameter x 0 τ := by
  let Ctilde := delayedStepContractConst ψ T τ αbar (initHistoryMax x₀ τ)
  have hCtilde_nonneg : 0 ≤ Ctilde :=
    (delayedStepContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos hτ hWF.alphaBar_pos
      hWF.alphaBar_le_T (initHistoryMax_nonneg x₀ τ)).1.le
  induction n with
  | zero => simp [hWF.tseq_zero]
  | succ k ih =>
    have hstep := historyDiameter_tseq_succ_le_mul_of_step_lb hN hτ hψ_pos hψ_bdd hψ_cont hWF
      hstep_lb hx (n := 3 * k + 2) (by omega)
    rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
      show 3 * k + 2 - 2 = 3 * k by omega] at hstep
    calc historyDiameter x (tseq (3 * (k + 1))) τ
      _ ≤ Ctilde * historyDiameter x (tseq (3 * k)) τ := hstep
      _ ≤ Ctilde * (Ctilde ^ k * historyDiameter x 0 τ) :=
          mul_le_mul_of_nonneg_left ih hCtilde_nonneg
      _ = Ctilde ^ (k + 1) * historyDiameter x 0 τ := by rw [pow_succ']; ring

private lemma delayed_exp_decay_of_step_lb_bound {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    (hstep_lb : ∀ k, 1 ≤ k → τ ≤ tseq k - tseq (k - 1))
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {M : ℝ} (hM : initHistoryMax x₀ τ ≤ M) {t : ℝ} (ht : -τ ≤ t) :
    agentDiameter x t ≤ historyDiameter x 0 τ *
      Real.exp (-(delayedExpDecayRate ψ T τ αbar M * (t - (3 * T - τ)))) := by
  have hM_nonneg : 0 ≤ M := (initHistoryMax_nonneg x₀ τ).trans hM
  let Ctilde := delayedStepContractConst ψ T τ αbar M
  have hCtilde_mem := delayedStepContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos hτ
    hWF.alphaBar_pos hWF.alphaBar_le_T hM_nonneg
  have hγ_pos := delayedExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hWF.T_pos hτ hWF.alphaBar_pos
    hWF.alphaBar_le_T hM_nonneg
  have h3T_pos : 0 < 3 * T := by linarith [hWF.T_pos]
  let n : ℕ := Nat.floor ((t + τ) / (3 * T))
  have ht_le_3n1 : t + τ < 3 * ((n : ℝ) + 1) * T := by
    have hm := (div_lt_iff₀ h3T_pos).mp (Nat.lt_floor_add_one ((t + τ) / (3 * T))); linarith
  have ht_ge_tseq : tseq (3 * n) - τ ≤ t := by
    have h1 := (le_div_iff₀ h3T_pos).mp
      (Nat.floor_le (div_nonneg (by linarith : 0 ≤ t + τ) h3T_pos.le))
    have hmul := hWF.tseq_le_mul (3 * n); push_cast at hmul; linarith
  have hpow_le : delayedStepContractConst ψ T τ αbar (initHistoryMax x₀ τ) ^ n ≤ Ctilde ^ n :=
    pow_le_pow_left₀ (delayedStepContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos hτ
      hWF.alphaBar_pos hWF.alphaBar_le_T (initHistoryMax_nonneg x₀ τ)).1.le
      (delayedStepContractConst_mono hψ_cont hWF.alphaBar_pos.le (initHistoryMax_nonneg x₀ τ) hM) n
  have hpow_eq : Ctilde ^ n =
      Real.exp (-((3 * (n : ℝ) * T) * delayedExpDecayRate ψ T τ αbar M)) := by
    rw [delayedExpDecayRate_def]
    have harg : -((3 * (n : ℝ) * T) * ((3 * T)⁻¹ * Real.log Ctilde⁻¹)) = Real.log (Ctilde ^ n) := by
      rw [Real.log_pow, Real.log_inv]
      calc -((3 * (n : ℝ) * T) * ((3 * T)⁻¹ * -Real.log Ctilde))
        _ = (n : ℝ) * ((3 * T) * (3 * T)⁻¹) * Real.log Ctilde := by ring
        _ = (n : ℝ) * Real.log Ctilde := by rw [mul_inv_cancel₀ h3T_pos.ne', mul_one]
    rw [harg, Real.exp_log (pow_pos hCtilde_mem.1 n)]
  have hexp_le : Real.exp (-((3 * (n : ℝ) * T) * delayedExpDecayRate ψ T τ αbar M)) ≤
      Real.exp (-(delayedExpDecayRate ψ T τ αbar M * (t - (3 * T - τ)))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hdiam_le : agentDiameter x t ≤ historyDiameter x (tseq (3 * n)) τ :=
    agentDiameter_le (historyDiameter_nonneg _ _ _) fun i j ↦
      norm_sub_le_historyDiameter_of_isDelayedSol hN hτ hψ_pos hψ_bdd hWF hx (3 * n) i j
        ht_ge_tseq ht_ge_tseq
  have hstep3 := historyDiameter_tseq_mul_three_le_of_step_lb hN hτ hψ_pos hψ_bdd hψ_cont hWF
    hstep_lb hx n
  have hD := historyDiameter_nonneg x 0 τ
  calc agentDiameter x t
    _ ≤ Ctilde ^ n * historyDiameter x 0 τ :=
        (hdiam_le.trans hstep3).trans (mul_le_mul_of_nonneg_right hpow_le hD)
    _ = historyDiameter x 0 τ *
          Real.exp (-((3 * (n : ℝ) * T) * delayedExpDecayRate ψ T τ αbar M)) := by
        rw [hpow_eq, mul_comm]
    _ ≤ historyDiameter x 0 τ *
          Real.exp (-(delayedExpDecayRate ψ T τ αbar M * (t - (3 * T - τ)))) :=
        mul_le_mul_of_nonneg_left hexp_le hD

/-- Exponential decay `\eqref{estgen}` under `\eqref{tnbartau}` for all `t ≥ -τ`, with explicit
decay rate `delayedExpDecayRate ψ T τ αbar (initHistoryMax x₀ τ)`. -/
theorem delayed_exp_decay_of_step_lb {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    (hstep_lb : ∀ k, 1 ≤ k → τ ≤ tseq k - tseq (k - 1))
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {t : ℝ} (ht : -τ ≤ t) :
    agentDiameter x t ≤ historyDiameter x 0 τ *
      Real.exp (-(delayedExpDecayRate ψ T τ αbar (initHistoryMax x₀ τ) * (t - (3 * T - τ)))) :=
  delayed_exp_decay_of_step_lb_bound hN hτ hψ_pos hψ_bdd hψ_cont hWF hstep_lb hx le_rfl ht

/-- Unconditional exponential decay `Theorem \ref{consgen}` under `(WF)` alone (with shifted delay
envelope `3T + 2τ`), extracting a grouped sequence via `IsWFWeight.exists_delayed_subseq`. -/
theorem delayed_exp_decay {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x) :
    ∃ γ > 0, ∀ t ≥ 0,
      agentDiameter x t ≤ historyDiameter x 0 τ * Real.exp (-(γ * (t - (3 * T + 2 * τ)))) := by
  obtain ⟨tseq', hWF', hstep_lb⟩ := hWF.exists_delayed_subseq hτ
  refine ⟨delayedExpDecayRate ψ (T + τ) τ αbar (initHistoryMax x₀ τ),
    delayedExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hWF'.T_pos hτ hWF'.alphaBar_pos hWF'.alphaBar_le_T
      (initHistoryMax_nonneg x₀ τ), fun t ht ↦ ?_⟩
  have hdec :=
    delayed_exp_decay_of_step_lb hN hτ hψ_pos hψ_bdd hψ_cont hWF' hstep_lb hx (by linarith)
  simpa only [show 3 * (T + τ) - τ = 3 * T + 2 * τ by ring] using hdec

/-- Uniform-in-`N` exponential decay under `(WF)` for all solutions whose initial histories satisfy
`‖x₀ i s‖ ≤ M` on `[-τ, 0]`. -/
theorem delayed_exp_decay_uniform {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar) :
    ∀ M ≥ 0, ∃ γ > 0, ∀ {N : ℕ}, 2 ≤ N →
      ∀ {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)},
        IsDelayedSol τ ψ α x₀ x → (∀ i, ∀ s ∈ Icc (-τ) 0, ‖x₀ i s‖ ≤ M) →
        ∀ t ≥ 0,
          agentDiameter x t ≤ historyDiameter x 0 τ * Real.exp (-(γ * (t - (3 * T + 2 * τ)))) := by
  intro M hM
  obtain ⟨tseq', hWF', hstep_lb⟩ := hWF.exists_delayed_subseq hτ
  refine ⟨delayedExpDecayRate ψ (T + τ) τ αbar M,
    delayedExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hWF'.T_pos hτ hWF'.alphaBar_pos hWF'.alphaBar_le_T
      hM, fun {N} hN {x₀ x} hx hx₀ t ht ↦ ?_⟩
  have hdec := delayed_exp_decay_of_step_lb_bound hN hτ hψ_pos hψ_bdd hψ_cont hWF' hstep_lb hx
    (initHistoryMax_le hM hx₀) (by linarith)
  simpa only [show 3 * (T + τ) - τ = 3 * T + 2 * τ by ring] using hdec

/-- Every solution to the delayed Hegselmann-Krause model under `(WF)` converges to consensus. -/
theorem convergesToConsensus_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x) :
    ConvergesToConsensus x := by
  obtain ⟨γ, hγ, hdec⟩ := delayed_exp_decay hN hτ hψ_pos hψ_bdd hψ_cont hWF hx
  exact convergesToConsensus_of_exp_decay hγ hdec

/-- Zero-delay specialization of `delayedContractConst` coincides with the undelayed contraction
constant. -/
theorem delayedContractConst_zero_delay {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) :
    delayedContractConst ψ T 0 αbar M₀ =
      max (1 - Real.exp (-(influenceSupNorm ψ * T)))
        (1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar) := by
  simp [delayedContractConst]

/-- Zero-delay comparison remark: for `C = delayedContractConst ψ T 0 αbar M₀` and `t ≥ 0`,
the undelayed decay envelope `exp (-log (C⁻¹) * (t / T - 1))` is at most the delayed
three-step decay envelope `exp (-log (C⁻¹) * (t / (3T) - 1))`. -/
theorem delayed_τ0_rate_ge_undelayed_rate {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M₀ t : ℝ}
    (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) (ht : 0 ≤ t) :
    let C := delayedContractConst ψ T 0 αbar M₀
    Real.exp (-(Real.log C⁻¹ * (t / T - 1))) ≤
      Real.exp (-(Real.log C⁻¹ * (t / (3 * T) - 1))) := by
  intro C
  have hC := delayedContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hT le_rfl hαbar_pos hαbar_le hM₀
  have hlog_pos : 0 < Real.log C⁻¹ := Real.log_pos ((one_lt_inv₀ hC.1).mpr hC.2)
  have hdiv_le : t / (3 * T) ≤ t / T := by
    rw [div_le_div_iff₀ (by linarith) hT]; nlinarith
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- At zero delay `τ = 0`, the delayed contraction analysis already yields `d(t) ≤ d(0)
exp(-log(C⁻¹)(t/(3T) - 1))` with `C = delayedContractConst ψ T 0 αbar (initHistoryMax x₀ 0)`. -/
theorem delayed_zero_delay_exp_decay {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol 0 ψ α x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    let C := delayedContractConst ψ T 0 αbar (initHistoryMax x₀ 0)
    agentDiameter x t ≤ agentDiameter x 0 * Real.exp (-(Real.log C⁻¹ * (t / (3 * T) - 1))) := by
  intro C
  have hC := delayedContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos le_rfl hWF.alphaBar_pos
    hWF.alphaBar_le_T (initHistoryMax_nonneg x₀ 0)
  have hstep_lb : ∀ k, 1 ≤ k → (0 : ℝ) ≤ tseq k - tseq (k - 1) := fun k hk ↦
    sub_nonneg.mpr (hWF.strictMono (by omega : k - 1 < k)).le
  have hseq : ∀ n : ℕ, agentDiameter x (tseq (3 * n)) ≤ C ^ n * agentDiameter x 0 := by
    intro n
    induction n with
    | zero => simp [hWF.tseq_zero]
    | succ k ih =>
      have h1 := historyDiameter_tseq_succ_le hN le_rfl hψ_pos hψ_bdd hWF hx (3 * k + 2)
      have h2 := agentDiameter_tseq_le_mul_historyDiameter_of_isDelayedSol hN le_rfl hψ_pos hψ_bdd
        hψ_cont hWF hstep_lb hx (n := 3 * k + 2) (by omega)
      simp only [historyDiameter_zero_delay, show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        show 3 * k + 2 - 2 = 3 * k by omega] at h1 h2
      calc agentDiameter x (tseq (3 * (k + 1)))
        _ ≤ C * agentDiameter x (tseq (3 * k)) := h1.trans h2
        _ ≤ C * (C ^ k * agentDiameter x 0) := mul_le_mul_of_nonneg_left ih hC.1.le
        _ = C ^ (k + 1) * agentDiameter x 0 := by rw [pow_succ']; ring
  have h3T_pos : 0 < 3 * T := by linarith [hWF.T_pos]
  let n : ℕ := Nat.floor (t / (3 * T))
  have hlt : t / (3 * T) - 1 < n := by linarith [Nat.lt_floor_add_one (t / (3 * T))]
  have hle : tseq (3 * n) ≤ t := by
    have h1 := (le_div_iff₀ h3T_pos).mp (Nat.floor_le (div_nonneg ht h3T_pos.le))
    have h2 := hWF.tseq_le_mul (3 * n); push_cast at h2; linarith
  have hdiam := agentDiameter_le (agentDiameter_nonneg x (tseq (3 * n))) fun i j ↦ by
    simpa only [historyDiameter_zero_delay] using
      norm_sub_le_historyDiameter_of_isDelayedSol hN le_rfl hψ_pos hψ_bdd hWF hx (3 * n) i j
        (s := t) (t := t) (by linarith) (by linarith)
  have hpow_eq : C ^ n = Real.exp (-((n : ℝ) * Real.log C⁻¹)) := by
    rw [Real.log_inv, mul_neg, neg_neg, ← Real.log_pow, Real.exp_log (pow_pos hC.1 n)]
  have hlog_pos : 0 < Real.log C⁻¹ := Real.log_pos ((one_lt_inv₀ hC.1).mpr hC.2)
  have hexp_le : C ^ n ≤ Real.exp (-(Real.log C⁻¹ * (t / (3 * T) - 1))) := by
    rw [hpow_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact (hdiam.trans (hseq n)).trans ((mul_le_mul_of_nonneg_right hexp_le
    (agentDiameter_nonneg _ _)).trans_eq (mul_comm _ _))

end ExponentialConsensus

section NondegenerateWitness

private lemma inv_one_add_norm_smul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E) : ‖(1 + ‖w‖)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), ← div_eq_inv_mul,
    div_le_one (by positivity)]
  linarith [norm_nonneg w]

private lemma inv_one_add_norm_smul_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : ‖(1 + ‖u‖)⁻¹ • u - (1 + ‖v‖)⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
  have hsplit : (1 + ‖u‖)⁻¹ • u - (1 + ‖v‖)⁻¹ • v =
      (1 + ‖u‖)⁻¹ • (u - v) + ((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  have hu_pos : 0 < 1 + ‖u‖ := by positivity
  have hv_pos : 0 < 1 + ‖v‖ := by positivity
  have h1 : ‖(1 + ‖u‖)⁻¹ • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [norm_nonneg u]))
  have hdiff : |(1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹| ≤ ‖u - v‖ / (1 + ‖v‖) := by
    have heq : (1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹ = (‖v‖ - ‖u‖) / ((1 + ‖u‖) * (1 + ‖v‖)) := by
      field_simp; ring
    rw [heq, abs_div, abs_of_pos (mul_pos hu_pos hv_pos),
      div_le_div_iff₀ (mul_pos hu_pos hv_pos) hv_pos]
    have hnorm : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := (abs_norm_sub_norm_le v u).trans_eq (norm_sub_rev v u)
    have hmul : |‖v‖ - ‖u‖| * (1 + ‖v‖) ≤ ‖u - v‖ * ((1 + ‖u‖) * (1 + ‖v‖)) := by
      have h1u : |‖v‖ - ‖u‖| ≤ ‖u - v‖ * (1 + ‖u‖) :=
        hnorm.trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg u]))
      exact (mul_le_mul_of_nonneg_right h1u hv_pos.le).trans_eq (by ring)
    exact hmul
  have h2 : ‖((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |(1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹| * ‖v‖
      _ ≤ (‖u - v‖ / (1 + ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg v)
      _ = ‖u - v‖ * (‖v‖ / (1 + ‖v‖)) := by ring
      _ ≤ ‖u - v‖ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hv_pos).mpr (by linarith [norm_nonneg v])) (norm_nonneg _)
      _ = ‖u - v‖ := mul_one _
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

private lemma isWFWeight_cos_witness :
    IsWFWeight (fun t ↦ (1 + Real.cos (Real.pi * t)) / 2) 2 (fun n : ℕ ↦ 2 * (n : ℝ)) 1 := by
  rw [isWFWeight_iff]
  refine ⟨Continuous.continuousOn (by fun_prop), fun t _ ↦ ⟨?_, ?_⟩, by norm_num, by norm_num,
    by simp, tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num),
    fun n ↦ by positivity, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · linarith [Real.neg_one_le_cos (Real.pi * t)]
  · linarith [Real.cos_le_one (Real.pi * t)]
  · rw [Nat.cast_sub hn, Nat.cast_one]; linarith
  · have hsin : ∀ k : ℕ, Real.sin (Real.pi * (2 * (k : ℝ))) = 0 := fun k ↦ by
      rw [show Real.pi * (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k)
    have hcos_int : ∫ t in (2 * ((n - 1 : ℕ) : ℝ))..(2 * (n : ℝ)), Real.cos (Real.pi * t) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero, integral_cos,
        hsin n, hsin (n - 1), sub_self, smul_zero]
    have hconst_int : ∫ _ in (2 * ((n - 1 : ℕ) : ℝ))..(2 * (n : ℝ)), (1 / 2 : ℝ) = 1 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_sub hn, Nat.cast_one]; ring
    have hcongr : ∫ t in (2 * ((n - 1 : ℕ) : ℝ))..(2 * (n : ℝ)),
          (1 + Real.cos (Real.pi * t)) / 2 =
        ∫ t in (2 * ((n - 1 : ℕ) : ℝ))..(2 * (n : ℝ)),
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (Real.pi * t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    have hc : Continuous (fun t : ℝ ↦ Real.cos (Real.pi * t)) := by fun_prop
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
      ((hc.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, hconst_int, hcos_int, mul_zero, add_zero]

private lemma witness_field_isRetardedLipschitz :
    ODE.IsRetardedLipschitz
      (fun φ : ℝ → ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)) ↦
        ((1 : ℝ), fun i : Fin 3 ↦ ((3 : ℝ) - 1)⁻¹ •
          ∑ j ∈ Finset.univ.erase i,
            (((1 + Real.cos (Real.pi * (φ 0).1)) / 2) *
              (1 + ‖(φ 0).2 i - (φ (-2)).2 j‖)⁻¹) •
                ((φ (-2)).2 j - (φ 0).2 i))) 2 6 := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨by norm_num, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hsup0 := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
    (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Icc (-(2 : ℝ)) 0)
  have hsup2 := ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂)
    (⟨le_rfl, by norm_num⟩ : (-(2 : ℝ)) ∈ Icc (-(2 : ℝ)) 0)
  have ht_diff : |(φ₁ 0).1 - (φ₂ 0).1| ≤ ODE.historySupNorm 2 (φ₁ - φ₂) :=
    (norm_fst_le ((φ₁ - φ₂) 0)).trans hsup0
  have hy_diff (i : Fin 3) : ‖(φ₁ 0).2 i - (φ₂ 0).2 i‖ ≤ ODE.historySupNorm 2 (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) 0).2 i).trans ((norm_snd_le ((φ₁ - φ₂) 0)).trans hsup0)
  have hz_diff (j : Fin 3) : ‖(φ₁ (-2)).2 j - (φ₂ (-2)).2 j‖ ≤ ODE.historySupNorm 2 (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) (-2)).2 j).trans ((norm_snd_le ((φ₁ - φ₂) (-2))).trans hsup2)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  refine max_le (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _)) ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _))).2
    fun i ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [← smul_sub, norm_smul, show ‖((3 : ℝ) - 1)⁻¹‖ = 2⁻¹ by norm_num, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖(((1 + Real.cos (Real.pi * (φ₁ 0).1)) / 2) * (1 + ‖(φ₁ 0).2 i - (φ₁ (-2)).2 j‖)⁻¹) •
          ((φ₁ (-2)).2 j - (φ₁ 0).2 i) -
        (((1 + Real.cos (Real.pi * (φ₂ 0).1)) / 2) * (1 + ‖(φ₂ 0).2 i - (φ₂ (-2)).2 j‖)⁻¹) •
          ((φ₂ (-2)).2 j - (φ₂ 0).2 i)‖ ≤ 6 * ODE.historySupNorm 2 (φ₁ - φ₂) := fun j _ ↦ by
    let α₁ := (1 + Real.cos (Real.pi * (φ₁ 0).1)) / 2
    let α₂ := (1 + Real.cos (Real.pi * (φ₂ 0).1)) / 2
    let u₁ := (φ₁ (-2)).2 j - (φ₁ 0).2 i
    let u₂ := (φ₂ (-2)).2 j - (φ₂ 0).2 i
    let g (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (1 + ‖w‖)⁻¹ • w
    have hg1 : (α₁ * (1 + ‖(φ₁ 0).2 i - (φ₁ (-2)).2 j‖)⁻¹) • u₁ = α₁ • g u₁ := by
      rw [smul_smul, norm_sub_rev]
    have hg2 : (α₂ * (1 + ‖(φ₂ 0).2 i - (φ₂ (-2)).2 j‖)⁻¹) • u₂ = α₂ • g u₂ := by
      rw [smul_smul, norm_sub_rev]
    have hα_diff : |α₁ - α₂| ≤ 2 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      have hcos := Real.abs_cos_sub_cos_le (Real.pi * (φ₁ 0).1) (Real.pi * (φ₂ 0).1)
      have hpi_le := Real.pi_le_four
      have habs : 0 ≤ |(φ₁ 0).1 - (φ₂ 0).1| := abs_nonneg _
      calc |α₁ - α₂|
        _ = |Real.cos (Real.pi * (φ₁ 0).1) - Real.cos (Real.pi * (φ₂ 0).1)| / 2 := by
            rw [show α₁ - α₂ = (Real.cos (Real.pi * (φ₁ 0).1) -
              Real.cos (Real.pi * (φ₂ 0).1)) / 2 by ring, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ |Real.pi * (φ₁ 0).1 - Real.pi * (φ₂ 0).1| / 2 :=
            div_le_div_of_nonneg_right hcos (by norm_num)
        _ = (Real.pi / 2) * |(φ₁ 0).1 - (φ₂ 0).1| := by
            rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]; ring
        _ ≤ 2 * ODE.historySupNorm 2 (φ₁ - φ₂) := by nlinarith
    have hα₂_abs : |α₂| ≤ 1 := by
      dsimp only [α₂]
      exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (Real.pi * (φ₂ 0).1)],
        by linarith [Real.cos_le_one (Real.pi * (φ₂ 0).1)]⟩
    have hu_diff : ‖u₁ - u₂‖ ≤ 2 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      rw [show u₁ - u₂ = ((φ₁ (-2)).2 j - (φ₂ (-2)).2 j) - ((φ₁ 0).2 i - (φ₂ 0).2 i) by
        dsimp only [u₁, u₂]; abel]
      exact (norm_sub_le _ _).trans (by linarith [hz_diff j, hy_diff i])
    have hsplit : α₁ • g u₁ - α₂ • g u₂ = (α₁ - α₂) • g u₁ + α₂ • (g u₁ - g u₂) := by
      rw [sub_smul, smul_sub]; abel
    rw [hg1, hg2, hsplit]
    have hpart1 : ‖(α₁ - α₂) • g u₁‖ ≤ 2 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (inv_one_add_norm_smul_norm_le u₁) (abs_nonneg _)).trans
        (by linarith)
    have hpart2 : ‖α₂ • (g u₁ - g u₂)‖ ≤ 4 * ODE.historySupNorm 2 (φ₁ - φ₂) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hα₂_abs (inv_one_add_norm_smul_lipschitz u₁ u₂)
        (norm_nonneg _) zero_le_one).trans (by linarith)
    exact (norm_add_le _ _).trans (by linarith)
  have hsum := (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]))
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)

/-- Non-degenerate witness: there exist a positive bounded continuous influence function `ψ`, a
`(WF)` oscillating weight `α`, a non-constant continuous initial history `x₀` on `[-2, 0]`, and a
classical delayed Hegselmann-Krause solution `x` with `0 < d(0)`, `0 < D₀`, and
`ConvergesToConsensus x`. -/
theorem exists_nondegenerate_isDelayedSol :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (α : ℝ → ℝ) (tseq : ℕ → ℝ) (x₀ x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ y z, 0 < ψ y z) ∧ (∃ K, ∀ y z, ψ y z ≤ K) ∧ Continuous (Function.uncurry ψ) ∧
      IsWFWeight α 2 tseq 1 ∧ (∀ i, ContinuousOn (x₀ i) (Icc (-2) 0)) ∧
      x₀ 0 0 ≠ x₀ 0 (-2) ∧ IsDelayedSol 2 ψ α x₀ x ∧
      0 < agentDiameter x 0 ∧ 0 < historyDiameter x 0 2 ∧ ConvergesToConsensus x := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y z ↦ (1 + ‖y - z‖)⁻¹
  let α : ℝ → ℝ := fun t ↦ (1 + Real.cos (Real.pi * t)) / 2
  let tseq : ℕ → ℝ := fun n ↦ 2 * (n : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i θ ↦ if i = 0 then (1 + θ) • e₀ else 0
  have hx₀_cont : ∀ i, ContinuousOn (x₀ i) (Icc (-2) 0) := fun i ↦ by
    by_cases hi : i = 0
    · simp only [x₀, hi, ↓reduceIte]
      exact (continuous_const.add continuous_id).continuousOn.smul continuousOn_const
    · simp only [x₀, hi, ↓reduceIte]; exact continuousOn_const
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (τ := 2) (by norm_num)
    witness_field_isRetardedLipschitz (continuousOn_id.prodMk (continuousOn_pi.mpr hx₀_cont))
  have hy_fst : ∀ t ≥ 0, (y t).1 = t := fun t ht ↦ by
    have hcont : ContinuousOn (fun s ↦ (y s).1 - s) (Icc 0 t) :=
      (continuous_fst.comp_continuousOn (hy.continuousOn.mono fun s hs ↦ by
        simp only [mem_Ici]; linarith [hs.1])).sub continuousOn_id
    have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ (y r).1 - r) 0 s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun r ↦ (y r).1) 1 s :=
        (ContinuousLinearMap.fst ℝ ℝ
          (Fin 3 → EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt s (hy.hasDerivAt hs.1)
      convert hd1.sub (hasDerivAt_id s) using 1
      · rfl
      · ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have hy0 : (y 0).1 = 0 := by simp [hy.apply_zero (by norm_num)]
    linarith
  let x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t ↦ (y t).2 i
  have hψ_pos : ∀ p q, 0 < ψ p q := fun p q ↦ by dsimp only [ψ]; positivity
  have hψ_bdd : ∃ K, ∀ p q, ψ p q ≤ K := ⟨1, fun p q ↦ by
    dsimp only [ψ]; exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg (p - q)])⟩
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    Continuous.inv₀ (continuous_const.add (continuous_fst.sub continuous_snd).norm)
      fun p ↦ by positivity
  have hWF : IsWFWeight α 2 tseq 1 := isWFWeight_cos_witness
  have hx_sol : IsDelayedSol 2 ψ α x₀ x := by
    rw [isDelayedSol_iff]
    refine ⟨fun i t ht ↦ ?_, fun i ↦ ?_, fun i t ht ↦ ?_⟩
    · dsimp only [x, x₀]; simp [hy.eqOn ht]
    · exact (continuous_apply i).comp_continuousOn
        (continuous_snd.comp_continuousOn hy.continuousOn)
    · have hsnd : HasDerivAt (fun r ↦ (y r).2) _ t :=
        (ContinuousLinearMap.snd ℝ ℝ
          (Fin 3 → EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t (hy.hasDerivAt ht)
      have hcomp := (hasDerivAt_pi.mp hsnd) i
      have hy_t := hy_fst t ht.le
      convert hcomp using 1
      dsimp only [ψ, α, x]
      simp_rw [ODE.historySegment_apply]
      rw [add_zero, sub_eq_add_neg, hy_t]
      simp [sub_eq_add_neg]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx₀_ne : x₀ 0 0 ≠ x₀ 0 (-2) := by
    intro h
    have hnorm : ‖x₀ 0 0 - x₀ 0 (-2)‖ = 0 := by rw [h, sub_self, norm_zero]
    have h2 : ‖x₀ 0 0 - x₀ 0 (-2)‖ = 2 := by
      simp only [x₀, ↓reduceIte, add_zero, one_smul]
      rw [show (1 + (-2 : ℝ)) = -1 by norm_num, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ e₀,
        norm_smul, Real.norm_of_nonneg zero_le_two, he₀_norm, mul_one]
    linarith
  have hd0 : 0 < agentDiameter x 0 := by
    have h1 : ‖x 0 0 - x 1 0‖ = 1 := by
      rw [hx_sol.apply_zero (by norm_num) 0, hx_sol.apply_zero (by norm_num) 1]
      simp [x₀, he₀_norm]
    exact lt_of_lt_of_le zero_lt_one (h1.symm.trans_le (norm_sub_le_agentDiameter x 0 0 1))
  have hD0 : 0 < historyDiameter x 0 2 :=
    hd0.trans_le (agentDiameter_le_historyDiameter (by norm_num)
      fun i ↦ (hx_sol.continuousOn i).mono fun s hs ↦ by
        simp only [mem_Ici]; linarith [hs.1])
  exact ⟨ψ, α, tseq, x₀, x, hψ_pos, hψ_bdd, hψ_cont, hWF, hx₀_cont, hx₀_ne, hx_sol, hd0, hD0,
    convergesToConsensus_of_isDelayedSol (by norm_num) (by norm_num) hψ_pos hψ_bdd hψ_cont hWF
      hx_sol⟩

end NondegenerateWitness

end Papers.arxiv_2306_07658
