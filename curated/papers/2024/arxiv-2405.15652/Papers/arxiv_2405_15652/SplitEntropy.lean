module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simen Gaure, Stefanos Koffas, Stjepan
   Picek, Sondre Rønjom, "$$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert
   Channels", arXiv:2405.15652, https://arxiv.org/abs/2405.15652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2405_15652.Defs

import Cslib.Probability.PMF
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Split Entropy Asymptotics and Single-Split Security (`arXiv:2405.15652`, Sections 3.1 & 5)

Formalizes the analytic and information-theoretic claims connecting split entropy, Cachin's
relative-entropy security metric, and statistical distance from
`main.tex` (`main.tex:187-189, 237`):

- Twice-iterated L'Hôpital limit `lim_{δ → 0} (1 - h(δ)) / δ² = 1 / (2 log 2)` (`main.tex:188`).
- Global quadratic bounds `δ² / (2 log 2) ≤ 1 - h(δ) ≤ δ² / log 2` for all `δ ∈ [-1, 1]`.
- Exact single-split statistical distance `dist Q Q' = |1 / 2 - ∑ P₀|` (`main.tex:237`).
- Exact Cachin KL divergence `D_KL(Q' ‖ Q) / log 2 = -(1 / 2) log₂ (1 - δ²)` and quadratic upper
  bound `D_KL(Q' ‖ Q) / log 2 ≤ δ² / log 2 ≤ 2 (1 - H_s)` (`main.tex:187-188`).
- Exact reverse KL divergence `D_KL(Q ‖ Q') / log 2 = 1 - h_s`.
-/

public section

open Filter Topology Set
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace Papers.arxiv_2405_15652

/-! ### Derivatives and L'Hôpital Limit for `splitEntropyDelta` (`main.tex:188`) -/

section SplitEntropyAnalysis

/-- First derivative of `1 - splitEntropyDelta δ` on `(-1, 1)` (`main.tex:188`). -/
theorem hasDerivAt_one_sub_splitEntropyDelta {δ : ℝ} (h1 : -1 < δ) (h2 : δ < 1) :
    HasDerivAt (fun x ↦ 1 - splitEntropyDelta x)
      ((Real.log (1 + δ) - Real.log (1 - δ)) / (2 * Real.log 2)) δ := by
  have hp0 : (1 - δ) / 2 ≠ 0 := by linarith
  have hp1 : (1 - δ) / 2 ≠ 1 := by linarith
  have hinner : HasDerivAt (fun x : ℝ ↦ (1 - x) / 2) (-1 / 2) δ := by
    simpa using ((hasDerivAt_const δ (1 : ℝ)).fun_sub (hasDerivAt_id δ)).div_const (2 : ℝ)
  have hbin : HasDerivAt (fun x ↦ Real.binEntropy ((1 - x) / 2))
      ((Real.log (1 - (1 - δ) / 2) - Real.log ((1 - δ) / 2)) * (-1 / 2)) δ :=
    (Real.hasDerivAt_binEntropy hp0 hp1).comp δ hinner
  have hdiv : HasDerivAt splitEntropyDelta
      (((Real.log (1 - (1 - δ) / 2) - Real.log ((1 - δ) / 2)) * (-1 / 2)) / Real.log 2) δ := by
    have hfun : (fun x ↦ Real.binEntropy ((1 - x) / 2) / Real.log 2) = splitEntropyDelta :=
      funext fun x ↦ (splitEntropyDelta_eq_binEntropy_div x).symm
    simpa only [hfun] using hbin.div_const (Real.log 2)
  have hsplit := (hasDerivAt_const δ (1 : ℝ)).fun_sub hdiv
  have hsimp :
      0 - ((Real.log (1 - (1 - δ) / 2) - Real.log ((1 - δ) / 2)) * (-1 / 2)) / Real.log 2 =
        (Real.log (1 + δ) - Real.log (1 - δ)) / (2 * Real.log 2) := by
    have h1eq : 1 - (1 - δ) / 2 = (1 + δ) / 2 := by ring
    rw [h1eq, Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) two_ne_zero]
    ring
  simpa only [hsimp] using hsplit

/-- Second derivative of `1 - splitEntropyDelta δ` on `(-1, 1)` (`main.tex:188`). -/
theorem hasDerivAt_splitEntropyDelta_deriv {δ : ℝ} (h1 : -1 < δ) (h2 : δ < 1) :
    HasDerivAt (fun x ↦ (Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2))
      (1 / (Real.log 2 * (1 - δ ^ 2))) δ := by
  have hplus : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + δ)) δ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 δ := by
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_add (hasDerivAt_id δ)
    simpa [one_div] using hlin.log (by linarith)
  have hminus : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - δ)) δ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) δ := by
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_sub (hasDerivAt_id δ)
    simpa using hlin.log (by linarith)
  have hdiff := (hplus.fun_sub hminus).div_const (2 * Real.log 2)
  have hval : (1 / (1 + δ) - -1 / (1 - δ)) / (2 * Real.log 2) =
      1 / (Real.log 2 * (1 - δ ^ 2)) := by
    have hne1 : 1 + δ ≠ 0 := by linarith
    have hne2 : 1 - δ ≠ 0 := by linarith
    have hne3 : 1 - δ ^ 2 ≠ 0 := by nlinarith
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hne1, hne2, hne3, hlog]
    ring
  simpa only [hval] using hdiff

/-- Twice-iterated L'Hôpital limit from `main.tex:188`:
`lim_{δ → 0} (1 - h(δ)) / δ² = 1 / (2 log 2)`. -/
theorem tendsto_one_sub_splitEntropyDelta_div_sq :
    Tendsto (fun δ : ℝ ↦ (1 - splitEntropyDelta δ) / δ ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / (2 * Real.log 2))) := by
  let f : ℝ → ℝ := fun x ↦ 1 - splitEntropyDelta x
  let f' : ℝ → ℝ := fun x ↦ (Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2)
  let f'' : ℝ → ℝ := fun x ↦ 1 / (Real.log 2 * (1 - x ^ 2))
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hmemNE : Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) := nhdsWithin_le_nhds hmem
  have hstep2 : Tendsto (fun δ : ℝ ↦ f' δ / (2 * δ)) (𝓝[≠] 0) (𝓝 (1 / (2 * Real.log 2))) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := f'') (g' := fun _ ↦ 2) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem hmemNE fun x hx ↦ hasDerivAt_splitEntropyDelta_deriv hx.1 hx.2
    · exact Filter.Eventually.of_forall fun x ↦ by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    · exact Filter.Eventually.of_forall fun _ ↦ two_ne_zero
    · have hcont : ContinuousAt f' 0 :=
        (hasDerivAt_splitEntropyDelta_deriv (by norm_num) (by norm_num)).continuousAt
      have ht : Tendsto f' (𝓝 (0 : ℝ)) (𝓝 0) := by simpa [f'] using hcont.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · have hcont_mul : ContinuousAt (fun x : ℝ ↦ 2 * x) 0 :=
        continuousAt_const.fun_mul continuousAt_id
      have ht : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using hcont_mul.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · have hcont2 : ContinuousAt (fun x : ℝ ↦ f'' x / 2) 0 := by
        have hden : Real.log 2 * (1 - (0 : ℝ) ^ 2) ≠ 0 := by
          simp [(Real.log_pos one_lt_two).ne']
        exact ((continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.fun_sub (continuous_pow 2).continuousAt))
          hden).div_const 2)
      have hval2 : f'' 0 / 2 = 1 / (2 * Real.log 2) := by
        simp only [f'', sq, mul_zero, sub_zero, mul_one]
        ring
      have ht : Tendsto (fun x : ℝ ↦ f'' x / 2) (𝓝 (0 : ℝ)) (𝓝 (1 / (2 * Real.log 2))) := by
        simpa [hval2] using hcont2.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := f') (g' := fun x ↦ 2 * x) ?_ ?_ ?_ ?_ ?_ hstep2
  · exact Filter.eventually_of_mem hmemNE fun x hx ↦ hasDerivAt_one_sub_splitEntropyDelta hx.1 hx.2
  · exact Filter.Eventually.of_forall fun x ↦ by
      simpa using (hasDerivAt_pow 2 x)
  · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    exact mul_ne_zero two_ne_zero hx
  · have hcont : ContinuousAt f 0 :=
      (hasDerivAt_one_sub_splitEntropyDelta (by norm_num) (by norm_num)).continuousAt
    have ht : Tendsto f (𝓝 (0 : ℝ)) (𝓝 0) := by simpa [f] using hcont.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  · have ht : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
    exact ht.mono_left nhdsWithin_le_nhds

/-- Global Pinsker-type quadratic lower bound `δ² / (2 log 2) ≤ 1 - h(δ)` for all `δ ∈ [-1, 1]`. -/
theorem sq_div_two_mul_log_two_le_one_sub_splitEntropyDelta {δ : ℝ}
    (h1 : -1 ≤ δ) (h2 : δ ≤ 1) :
    δ ^ 2 / (2 * Real.log 2) ≤ 1 - splitEntropyDelta δ := by
  wlog h0 : 0 ≤ δ generalizing δ
  · have hneg := this (δ := -δ) (by linarith) (by linarith) (by linarith)
    simpa [splitEntropyDelta_neg] using hneg
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · simp only [one_pow, splitEntropyDelta_one, sub_zero]
    rw [div_le_one (by positivity)]
    have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  · let φ : ℝ → ℝ := fun t ↦ (1 - splitEntropyDelta t) - t ^ 2 / (2 * Real.log 2)
    let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
    have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt ψ (1 / (1 + x) - -1 / (1 - x) - 2) x := by
      intro x hx
      have h1' : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
      have h2' : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).log h1'
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).log h2'
      have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact (hd1.fun_sub hd2).fun_sub hd3
    have hψ_nonneg : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ ψ t := by
      have hψ_mono : MonotoneOn ψ (Ico 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        · intro x hx
          refine ContinuousAt.continuousWithinAt ?_
          have h1' : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
          have h2' : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
          exact (((continuousAt_const.fun_add continuousAt_id).log h1').fun_sub
            ((continuousAt_const.fun_sub continuousAt_id).log h2')).fun_sub
            (continuousAt_const.fun_mul continuousAt_id)
        · intro x hx
          rw [interior_Ico] at hx
          exact (hψ_deriv x hx).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          rw [(hψ_deriv x hx).deriv]
          have h1' : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
          have h2' : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
          have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
          have heq : 1 / (1 + x) - -1 / (1 - x) - 2 = 2 * x ^ 2 / (1 - x ^ 2) := by
            field_simp [h1', h2', hden.ne']
            ring
          rw [heq]
          positivity
      intro t ht
      have h0le := hψ_mono ⟨le_rfl, zero_lt_one⟩ ht ht.1
      simpa [ψ] using h0le
    have hφ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (ψ x / (2 * Real.log 2)) x := by
      intro x hx
      have hhd := hasDerivAt_one_sub_splitEntropyDelta (by linarith [hx.1]) hx.2
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * Real.log 2))
          ((2 * x) / (2 * Real.log 2)) x := by
        simpa using (hasDerivAt_pow 2 x).div_const (2 * Real.log 2)
      have heq : (Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2) -
          2 * x / (2 * Real.log 2) = ψ x / (2 * Real.log 2) := by
        simp only [ψ]; ring
      simpa only [heq] using hhd.fun_sub hsq
    have hφ_mono : MonotoneOn φ (Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro x hx
        have hhd := hasDerivAt_one_sub_splitEntropyDelta (by linarith [hx.1]) hx.2
        exact (hhd.continuousAt.fun_sub
          ((continuous_pow 2).continuousAt.div_const (2 * Real.log 2))).continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        exact (hφ_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hφ_deriv x hx).deriv]
        exact div_nonneg (hψ_nonneg x ⟨hx.1.le, hx.2⟩) (by positivity)
    have h0le := hφ_mono ⟨le_rfl, zero_lt_one⟩ ⟨h0, hlt⟩ h0
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0] at h0le
    linarith [h0le]

/-- Global quadratic upper bound `1 - h(δ) ≤ δ² / log 2` for all `δ ∈ [-1, 1]`. -/
theorem one_sub_splitEntropyDelta_le_sq_div_log_two {δ : ℝ}
    (h1 : -1 ≤ δ) (h2 : δ ≤ 1) :
    1 - splitEntropyDelta δ ≤ δ ^ 2 / Real.log 2 := by
  wlog h0 : 0 ≤ δ generalizing δ
  · have hneg := this (δ := -δ) (by linarith) (by linarith) (by linarith)
    simpa [splitEntropyDelta_neg] using hneg
  let F : ℝ → ℝ := fun t ↦ t ^ 2 / Real.log 2 - (1 - splitEntropyDelta t)
  let F' : ℝ → ℝ := fun t ↦
    (4 * t - (Real.log (1 + t) - Real.log (1 - t))) / (2 * Real.log 2)
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have hfun : splitEntropyDelta = fun x ↦ Real.binEntropy ((1 - x) / 2) / Real.log 2 :=
      funext splitEntropyDelta_eq_binEntropy_div
    have hcont_h : Continuous splitEntropyDelta := by
      rw [hfun]
      exact (Real.binEntropy_continuous.comp
        ((continuous_const.sub continuous_id).div_const 2)).div_const (Real.log 2)
    exact (((continuous_pow 2).div_const (Real.log 2)).sub
      (continuous_const.sub hcont_h)).continuousOn
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have h1' : HasDerivAt (fun y : ℝ ↦ y ^ 2 / Real.log 2) (2 * t / Real.log 2) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (Real.log 2)
    have h2' := hasDerivAt_one_sub_splitEntropyDelta (by linarith [ht.1]) ht.2
    have heq : 2 * t / Real.log 2 -
        (Real.log (1 + t) - Real.log (1 - t)) / (2 * Real.log 2) = F' t := by
      simp only [F']; ring
    simpa only [heq] using h1'.fun_sub h2'
  have hF'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F' ((1 - 2 * t ^ 2) / (Real.log 2 * (1 - t ^ 2))) t := by
    intro t ht
    have hlin : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have h2' := hasDerivAt_splitEntropyDelta_deriv (by linarith [ht.1]) ht.2
    have hcomb : HasDerivAt (fun y : ℝ ↦ 4 * y / (2 * Real.log 2) -
        (Real.log (1 + y) - Real.log (1 - y)) / (2 * Real.log 2))
        (4 / (2 * Real.log 2) - 1 / (Real.log 2 * (1 - t ^ 2))) t :=
      (hlin.div_const (2 * Real.log 2)).fun_sub h2'
    have hfun : (fun y : ℝ ↦ 4 * y / (2 * Real.log 2) -
        (Real.log (1 + y) - Real.log (1 - y)) / (2 * Real.log 2)) = F' := by
      ext y; simp only [F']; ring
    rw [hfun] at hcomb
    have hval : 4 / (2 * Real.log 2) - 1 / (Real.log 2 * (1 - t ^ 2)) =
        (1 - 2 * t ^ 2) / (Real.log 2 * (1 - t ^ 2)) := by
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hden, hlog]
      ring
    simpa only [hval] using hcomb
  set c : ℝ := 1 / Real.sqrt 2
  have hc0 : 0 < c := by positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc1 : c < 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact (div_lt_one (by positivity)).mpr this
  have hF'_nonneg : ∀ t ∈ Icc (0 : ℝ) c, 0 ≤ F' t := by
    have hmono : MonotoneOn F' (Icc 0 c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      · intro x hx
        have h1' : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
        have h2' : (1 : ℝ) - x ≠ 0 := by linarith [hx.2, hc1]
        exact (((continuousAt_const.fun_mul continuousAt_id).fun_sub
          (((continuousAt_const.fun_add continuousAt_id).log h1').fun_sub
            ((continuousAt_const.fun_sub continuousAt_id).log h2'))).div_const
          (2 * Real.log 2)).continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hF'_deriv x ⟨hx.1, lt_trans hx.2 hc1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hF'_deriv x ⟨hx.1, lt_trans hx.2 hc1⟩).deriv]
        have hx2 : x ^ 2 ≤ c ^ 2 := by nlinarith [hx.1, hx.2]
        have hnum : 0 ≤ 1 - 2 * x ^ 2 := by linarith [hc_sq]
        have hden : 0 < Real.log 2 * (1 - x ^ 2) := by
          have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hc1]
          exact mul_pos (Real.log_pos one_lt_two) this
        exact div_nonneg hnum hden.le
    intro t ht
    have h0le := hmono ⟨le_rfl, hc0.le⟩ ht ht.1
    simpa [F'] using h0le
  have hF_on_left : ∀ t ∈ Icc (0 : ℝ) c, 0 ≤ F t := by
    have hmono : MonotoneOn F (Icc 0 c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      · exact hF_cont.mono (Icc_subset_Icc_right hc1.le)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hF_deriv x ⟨hx.1, lt_trans hx.2 hc1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hF_deriv x ⟨hx.1, lt_trans hx.2 hc1⟩).deriv]
        exact hF'_nonneg x ⟨hx.1.le, hx.2.le⟩
    intro t ht
    have h0le := hmono ⟨le_rfl, hc0.le⟩ ht ht.1
    have hF0 : F 0 = 0 := by simp [F]
    linarith [h0le]
  have hF1 : 0 ≤ F 1 := by
    simp only [F, one_pow, splitEntropyDelta_one, sub_zero, sub_nonneg]
    rw [one_le_div (Real.log_pos one_lt_two)]
    exact le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hF_nonneg : 0 ≤ F δ := by
    rcases le_total δ c with hδc | hcδ
    · exact hF_on_left δ ⟨h0, hδc⟩
    · rcases eq_or_lt_of_le h2 with rfl | hδ1
      · exact hF1
      · by_contra hneg
        push Not at hneg
        have hcδ_lt : c < δ := lt_of_le_of_ne hcδ (by
          rintro rfl
          exact not_lt.mpr (hF_on_left c ⟨hc0.le, le_rfl⟩) hneg)
        have hF'_anti : AntitoneOn F' (Ico c 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ico c 1)
          · intro x hx
            have h1' : (1 : ℝ) + x ≠ 0 := by linarith [hx.1, hc0]
            have h2' : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
            exact (((continuousAt_const.fun_mul continuousAt_id).fun_sub
              (((continuousAt_const.fun_add continuousAt_id).log h1').fun_sub
                ((continuousAt_const.fun_sub continuousAt_id).log h2'))).div_const
              (2 * Real.log 2)).continuousWithinAt
          · intro x hx
            rw [interior_Ico] at hx
            exact (hF'_deriv x ⟨lt_trans hc0 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Ico] at hx
            rw [(hF'_deriv x ⟨lt_trans hc0 hx.1, hx.2⟩).deriv]
            have hx2 : c ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, hc0]
            have hnum : 1 - 2 * x ^ 2 ≤ 0 := by linarith [hc_sq]
            have hden : 0 < Real.log 2 * (1 - x ^ 2) := by
              have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hc0]
              exact mul_pos (Real.log_pos one_lt_two) this
            exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
        obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope F F' hcδ_lt
          (hF_cont.mono (Icc_subset_Icc hc0.le h2))
          (fun x hx ↦ hF_deriv x ⟨lt_trans hc0 hx.1, lt_trans hx.2 hδ1⟩)
        obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope F F' hδ1
          (hF_cont.mono (Icc_subset_Icc h0 le_rfl))
          (fun x hx ↦ hF_deriv x ⟨lt_trans hc0 (lt_trans hcδ_lt hx.1), hx.2⟩)
        have hslope1 : F' ξ₁ < 0 := by
          rw [hξ₁_eq]
          exact div_neg_of_neg_of_pos (by linarith [hF_on_left c ⟨hc0.le, le_rfl⟩]) (by linarith)
        have hslope2 : 0 < F' ξ₂ := by
          rw [hξ₂_eq]
          exact div_pos (by linarith) (by linarith)
        have hcomp := hF'_anti ⟨hξ₁_mem.1.le, lt_trans hξ₁_mem.2 hδ1⟩
          ⟨le_trans hcδ hξ₂_mem.1.le, hξ₂_mem.2⟩ (lt_trans hξ₁_mem.2 hξ₂_mem.1).le
        linarith
  linarith [hF_nonneg]

/-- Any partition difference `δ ∈ [-1, 1]` satisfying split entropy `H_s ≤ h(δ)` obeys the exact
quadratic bound `δ² / log 2 ≤ 2 (1 - H_s)` (`main.tex:188`). -/
theorem sq_div_log_two_le_of_splitEntropyDelta_ge {δ H_s : ℝ}
    (h1 : -1 ≤ δ) (h2 : δ ≤ 1) (hH : H_s ≤ splitEntropyDelta δ) :
    δ ^ 2 / Real.log 2 ≤ 2 * (1 - H_s) := by
  have hlb := sq_div_two_mul_log_two_le_one_sub_splitEntropyDelta h1 h2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep : δ ^ 2 / Real.log 2 = 2 * (δ ^ 2 / (2 * Real.log 2)) := by
    field_simp [hlog.ne']
  linarith

/-- Half-imbalance `|δ| / 2` (the single-split statistical distance) is bounded by
`√(log 2 / 2 * (1 - H_s))` whenever `H_s ≤ h(δ)`. -/
theorem abs_div_two_le_sqrt_of_splitEntropyDelta_ge {δ H_s : ℝ}
    (h1 : -1 ≤ δ) (h2 : δ ≤ 1) (hH : H_s ≤ splitEntropyDelta δ) :
    |δ| / 2 ≤ Real.sqrt (Real.log 2 / 2 * (1 - H_s)) := by
  have hsq := sq_div_log_two_le_of_splitEntropyDelta_ge h1 h2 hH
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq' : (|δ| / 2) ^ 2 ≤ Real.log 2 / 2 * (1 - H_s) := by
    have hδ2 : δ ^ 2 ≤ 2 * Real.log 2 * (1 - H_s) := by
      have := (div_le_iff₀ hlog).mp hsq
      linarith
    rw [div_pow, sq_abs]
    linarith
  calc |δ| / 2 = Real.sqrt ((|δ| / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (Real.log 2 / 2 * (1 - H_s)) := Real.sqrt_le_sqrt hsq'

/-! ### Cachin's KL Divergence Function and Quadratic Bound (`main.tex:187-188`) -/

/-- Exact Cachin relative entropy (in bits) of a single binary split with probability difference
`δ = ∑ P₁ - ∑ P₀`: `-(1 / 2) log₂ (1 - δ²)`. -/
noncomputable def cachinKLBits (δ : ℝ) : ℝ :=
  -Real.logb 2 (1 - δ ^ 2) / 2

/-- Formula for `cachinKLBits δ`. -/
theorem cachinKLBits_eq (δ : ℝ) : cachinKLBits δ = -Real.logb 2 (1 - δ ^ 2) / 2 := by
  rfl

/-- For all `|δ| < 1`, `cachinKLBits δ ≥ δ² / (2 log 2)`. -/
theorem sq_div_two_mul_log_two_le_cachinKLBits {δ : ℝ} (hδ : δ ^ 2 < 1) :
    δ ^ 2 / (2 * Real.log 2) ≤ cachinKLBits δ := by
  rw [cachinKLBits, Real.logb]
  have hpos : 0 < 1 - δ ^ 2 := by linarith
  have hle : Real.log (1 - δ ^ 2) ≤ -δ ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hneg : δ ^ 2 ≤ -Real.log (1 - δ ^ 2) := by linarith
  have heq : -((Real.log (1 - δ ^ 2)) / Real.log 2) / 2 =
      (-Real.log (1 - δ ^ 2)) / (2 * Real.log 2) := by ring
  rw [heq]
  exact div_le_div_of_nonneg_right hneg (by positivity)

/-- Cachin's quadratic upper bound (`main.tex:187`): whenever `δ² ≤ 1 / 2` (i.e., `|δ| ≤ 1 / √2`),
`-(1 / 2) log₂ (1 - δ²) ≤ δ² / log 2`. -/
theorem cachinKLBits_le_sq_div_log_two {δ : ℝ} (hδ : δ ^ 2 ≤ 1 / 2) :
    cachinKLBits δ ≤ δ ^ 2 / Real.log 2 := by
  set x : ℝ := δ ^ 2
  have hx0 : 0 ≤ x := sq_nonneg δ
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [cachinKLBits, Real.logb]
  have heq : -(Real.log (1 - x) / Real.log 2) / 2 = (-Real.log (1 - x) / 2) / Real.log 2 := by ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ hlog.le
  have hexp : Real.exp (-2 * x) ≤ 1 - x := by
    let g : ℝ → ℝ := fun t ↦ 1 - t - Real.exp (-2 * t)
    let g' : ℝ → ℝ := fun t ↦ -1 + 2 * Real.exp (-2 * t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * y)) (Real.exp (-2 * t) * (-2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      have heq' : -1 - Real.exp (-2 * t) * -2 = g' t := by simp only [g']; ring
      simpa only [heq'] using h1.fun_sub h2
    have hg'_anti : Antitone g' := by
      intro a b hab
      simp only [g']
      have : Real.exp (-2 * b) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hg0 : g 0 = 0 := by simp [g]
    have hg_half : 0 ≤ g (1 / 2) := by
      simp only [g]
      have hmul : (-2 : ℝ) * (1 / 2) = -1 := by ring
      rw [hmul, Real.exp_neg]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two he2
      linarith
    have hg_nonneg : 0 ≤ g x := by
      rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
      · rw [← hx_eq, hg0]
      · rcases eq_or_lt_of_le hδ with hx_half | hx_lt
        · rw [hx_half]; exact hg_half
        · by_contra hneg
          push Not at hneg
          obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope g g' hx_pos
            (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ hg_deriv t)
          obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope g g' hx_lt
            (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ hg_deriv t)
          have h1 : g' ξ₁ < 0 := by
            rw [hξ₁_eq, hg0]
            exact div_neg_of_neg_of_pos (by linarith) (by linarith)
          have h2 : 0 < g' ξ₂ := by
            rw [hξ₂_eq]
            exact div_pos (by linarith) (by linarith)
          have hcomp := hg'_anti (lt_trans hξ₁_mem.2 hξ₂_mem.1).le
          linarith
    linarith [hg_nonneg]
  have hlog_le : -2 * x ≤ Real.log (1 - x) := by
    rw [← Real.log_exp (-2 * x)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  linarith

/-- Whenever `H_s` satisfies `1 - H_s ≤ 1 / (4 log 2)` (covering all `H_s ≥ 0.64`, including the
paper's entire operating range `[0.9, 0.9999]`), every split with `h(δ) ≥ H_s` automatically
satisfies `δ² ≤ 1 / 2` and hence `cachinKLBits δ ≤ δ² / log 2 ≤ 2 (1 - H_s)`. -/
theorem cachinKLBits_le_two_mul_one_sub {δ H_s : ℝ}
    (h1 : -1 ≤ δ) (h2 : δ ≤ 1) (hH : H_s ≤ splitEntropyDelta δ)
    (hHs_close : 1 - H_s ≤ 1 / (4 * Real.log 2)) :
    cachinKLBits δ ≤ 2 * (1 - H_s) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq_div := sq_div_log_two_le_of_splitEntropyDelta_ge h1 h2 hH
  have hsq : δ ^ 2 ≤ 1 / 2 := by
    have hδ2 : δ ^ 2 ≤ 2 * Real.log 2 * (1 - H_s) := by
      have := (div_le_iff₀ hlog).mp hsq_div
      linarith
    have hmul : 2 * Real.log 2 * (1 - H_s) ≤ 2 * Real.log 2 * (1 / (4 * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hHs_close (by positivity)
    have hsimp : 2 * Real.log 2 * (1 / (4 * Real.log 2)) = 1 / 2 := by
      field_simp [hlog.ne']
      ring
    linarith
  exact le_trans (cachinKLBits_le_sq_div_log_two hsq) hsq_div

/-- Asymptotic equivalence of Cachin's exact KL divergence and `1 - h(δ)` as `δ → 0`:
`lim_{δ → 0} cachinKLBits δ / δ² = 1 / (2 log 2)`. -/
theorem tendsto_cachinKLBits_div_sq :
    Tendsto (fun δ : ℝ ↦ cachinKLBits δ / δ ^ 2) (𝓝[≠] 0) (𝓝 (1 / (2 * Real.log 2))) := by
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun x ↦ x / (Real.log 2 * (1 - x ^ 2))) (g' := fun x ↦ 2 * x) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.eventually_of_mem hmem fun x hx ↦ ?_
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
    have hlog := hinner.log hne
    have hcomb := ((hlog.div_const (Real.log 2)).fun_neg).div_const (2 : ℝ)
    have hfun : (fun y : ℝ ↦ -(Real.log (1 - y ^ 2) / Real.log 2) / 2) = cachinKLBits := by
      ext y; simp [cachinKLBits, Real.logb]
    rw [hfun] at hcomb
    have hval : -((-2 * x / (1 - x ^ 2)) / Real.log 2) / 2 =
        x / (Real.log 2 * (1 - x ^ 2)) := by
      field_simp [hne, (Real.log_pos one_lt_two).ne']
    simpa only [hval] using hcomb
  · exact Filter.Eventually.of_forall fun x ↦ by simpa using hasDerivAt_pow 2 x
  · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    exact mul_ne_zero two_ne_zero hx
  · have hcont : ContinuousAt cachinKLBits 0 := by
      have hne : (1 : ℝ) - 0 ^ 2 ≠ 0 := by norm_num
      have h1 : ContinuousAt (fun x : ℝ ↦ Real.log (1 - x ^ 2)) 0 :=
        (continuousAt_const.fun_sub (continuous_pow 2).continuousAt).log hne
      have hfun : (fun y : ℝ ↦ -(Real.log (1 - y ^ 2) / Real.log 2) / 2) = cachinKLBits := by
        ext y; simp [cachinKLBits, Real.logb]
      rw [← hfun]
      exact ((h1.div_const (Real.log 2)).fun_neg).div_const 2
    have ht : Tendsto cachinKLBits (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [cachinKLBits] using hcont.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  · have ht : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  · have hcongr : (fun x : ℝ ↦ (x / (Real.log 2 * (1 - x ^ 2))) / (2 * x)) =ᶠ[𝓝[≠] 0]
        (fun x : ℝ ↦ 1 / (2 * Real.log 2 * (1 - x ^ 2))) := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
      have hx0 : x ≠ 0 := hx
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      by_cases h1x : 1 - x ^ 2 = 0
      · simp [h1x]
      · field_simp [hx0, hlog, h1x]
    rw [tendsto_congr' hcongr]
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 / (2 * Real.log 2 * (1 - x ^ 2))) 0 := by
      have hden : 2 * Real.log 2 * (1 - (0 : ℝ) ^ 2) ≠ 0 := by
        simp [(Real.log_pos one_lt_two).ne']
      exact continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.fun_sub (continuous_pow 2).continuousAt)) hden
    have hval : (1 : ℝ) / (2 * Real.log 2 * (1 - (0 : ℝ) ^ 2)) = 1 / (2 * Real.log 2) := by
      simp
    have ht : Tendsto (fun x : ℝ ↦ 1 / (2 * Real.log 2 * (1 - x ^ 2)))
        (𝓝 (0 : ℝ)) (𝓝 (1 / (2 * Real.log 2))) := by
      simpa [hval] using hcont.tendsto
    exact ht.mono_left nhdsWithin_le_nhds

end SplitEntropyAnalysis

/-! ### Single-Split Distribution: Exact Statistical Distance and KL Divergence
(`main.tex:187-189, 237`) -/

section SingleSplitSecurity

variable {α : Type*}

/-- Distribution induced by a single binary split `(S₀, S₁)` of `Q` under a uniform random
message bit: pick `b ~ Uniform(Bool)`, then sample proportionally from `Q` restricted to `S_b`
(`main.tex:129, 187, 237`). -/
noncomputable def oneStepSplitPMF (Q : PMF α) (S₀ S₁ : Finset α)
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) : PMF α :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
    if b then Q.filter (S₁ : Set α) h₁ else Q.filter (S₀ : Set α) h₀

/-- Unfolding formula for `oneStepSplitPMF` as a uniform mixture of the two conditional halves. -/
theorem oneStepSplitPMF_eq (Q : PMF α) (S₀ S₁ : Finset α)
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    oneStepSplitPMF Q S₀ S₁ h₀ h₁ =
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
        if b then Q.filter (S₁ : Set α) h₁ else Q.filter (S₀ : Set α) h₀ := by
  rfl

/-- Exact probability assigned to token `a` by `oneStepSplitPMF Q S₀ S₁`. -/
theorem oneStepSplitPMF_apply_toReal [Finite α] [DecidableEq α] (Q : PMF α) {S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁)
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) (a : α) :
    (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal =
      if a ∈ S₀ then (Q a).toReal / (2 * subsetMass Q S₀)
      else if a ∈ S₁ then (Q a).toReal / (2 * subsetMass Q S₁)
      else 0 := by
  rw [oneStepSplitPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true,
    Cslib.Probability.PMF.filter_apply_toReal, Finset.mem_coe, ← subsetMass_eq_toOuterMeasure]
  by_cases ha0 : a ∈ S₀
  · have ha1 : a ∉ S₁ := Finset.disjoint_left.mp hdisj ha0
    simp only [ha0, ha1, ↓reduceIte, mul_zero, zero_add]
    ring
  · by_cases ha1 : a ∈ S₁
    · simp only [ha0, ha1, ↓reduceIte, mul_zero, add_zero]
      ring
    · simp [ha0, ha1]

/-- `oneStepSplitPMF` preserves the support of `Q` whenever `Q.support ⊆ S₀ ∪ S₁`. -/
theorem support_oneStepSplitPMF [Finite α] [DecidableEq α] (Q : PMF α) {S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hcov : Q.support ⊆ (S₀ ∪ S₁ : Finset α))
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    (oneStepSplitPMF Q S₀ S₁ h₀ h₁).support = Q.support := by
  have hm0 : 0 < subsetMass Q S₀ := (subsetMass_pos_iff Q S₀).mpr h₀
  have hm1 : 0 < subsetMass Q S₁ := (subsetMass_pos_iff Q S₁).mpr h₁
  ext a
  simp only [PMF.mem_support_iff]
  have hiff : ∀ p : PMF α, p a ≠ 0 ↔ 0 < (p a).toReal := fun p ↦
    ⟨fun h ↦ ENNReal.toReal_pos h (PMF.apply_ne_top p a),
     fun h h0 ↦ by simp [h0] at h⟩
  rw [hiff, hiff, oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
  by_cases ha0 : a ∈ S₀
  · simp only [ha0, ↓reduceIte]
    exact div_pos_iff_of_pos_right (by positivity)
  · by_cases ha1 : a ∈ S₁
    · simp only [ha0, ha1, ↓reduceIte]
      exact div_pos_iff_of_pos_right (by positivity)
    · simp only [ha0, ha1, ↓reduceIte, lt_self_iff_false, false_iff, not_lt]
      have hnot : a ∉ Q.support := fun haQ ↦ by
        have hmem := hcov haQ
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hmem
        exact hmem.elim ha0 ha1
      have hQa : Q a = 0 := by simpa [PMF.mem_support_iff] using hnot
      simp [hQa]

private theorem oneStepSplit_masses [Finite α] [DecidableEq α] (Q : PMF α) {S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hcov : Q.support ⊆ (S₀ ∪ S₁ : Finset α))
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    0 < subsetMass Q S₀ ∧ 0 < subsetMass Q S₁ ∧ subsetMass Q S₀ + subsetMass Q S₁ = 1 := by
  refine ⟨(subsetMass_pos_iff Q S₀).mpr h₀, (subsetMass_pos_iff Q S₁).mpr h₁, ?_⟩
  rw [← subsetMass_union_of_disjoint Q hdisj]
  exact subsetMass_eq_one_of_support_subset Q hcov

/-- Exact statistical distance of a single binary split (`main.tex:237`):
if `∑ P₀ = p = 1/2 - δ` and `∑ P₁ = 1 - p`, then `dist Q Q' = |1/2 - p| = |δ|`. -/
theorem dist_oneStepSplitPMF_eq [Fintype α] [DecidableEq α] (Q : PMF α) {S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hcov : Q.support ⊆ (S₀ ∪ S₁ : Finset α))
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    dist Q (oneStepSplitPMF Q S₀ S₁ h₀ h₁) = |1 / 2 - subsetMass Q S₀| := by
  obtain ⟨hm0, hm1, hsum1⟩ := oneStepSplit_masses Q hdisj hcov h₀ h₁
  rw [Cslib.Probability.PMF.dist_eq]
  have hsum_restrict :
      ∑ a : α, |(Q a).toReal - (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal| =
        ∑ a ∈ S₀ ∪ S₁, |(Q a).toReal - (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have ha0 : a ∉ S₀ := fun h ↦ ha (Finset.mem_union_left S₁ h)
    have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_union_right S₀ h)
    have hQa : Q a = 0 := by
      have : a ∉ Q.support := fun haQ ↦ ha (hcov haQ)
      simpa [PMF.mem_support_iff] using this
    rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
    simp [ha0, ha1, hQa]
  rw [hsum_restrict, Finset.sum_union hdisj]
  have hpart0 :
      ∑ a ∈ S₀, |(Q a).toReal - (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal| =
        |subsetMass Q S₀ - 1 / 2| := by
    have hpt : ∀ a ∈ S₀, |(Q a).toReal - (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal| =
        (Q a).toReal * |1 - 1 / (2 * subsetMass Q S₀)| := by
      intro a ha
      rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
      simp only [ha, ↓reduceIte]
      have hfac : (Q a).toReal - (Q a).toReal / (2 * subsetMass Q S₀) =
          (Q a).toReal * (1 - 1 / (2 * subsetMass Q S₀)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← subsetMass_eq_sum]
    have hmul : subsetMass Q S₀ * |1 - 1 / (2 * subsetMass Q S₀)| =
        |subsetMass Q S₀ * (1 - 1 / (2 * subsetMass Q S₀))| := by
      rw [abs_mul, abs_of_pos hm0]
    rw [hmul]
    congr 1
    field_simp [hm0.ne']
  have hpart1 :
      ∑ a ∈ S₁, |(Q a).toReal - (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal| =
        |subsetMass Q S₁ - 1 / 2| := by
    have hpt : ∀ a ∈ S₁, |(Q a).toReal - (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal| =
        (Q a).toReal * |1 - 1 / (2 * subsetMass Q S₁)| := by
      intro a ha
      have ha0 : a ∉ S₀ := Finset.disjoint_right.mp hdisj ha
      rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
      simp only [ha0, ha, ↓reduceIte]
      have hfac : (Q a).toReal - (Q a).toReal / (2 * subsetMass Q S₁) =
          (Q a).toReal * (1 - 1 / (2 * subsetMass Q S₁)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← subsetMass_eq_sum]
    have hmul : subsetMass Q S₁ * |1 - 1 / (2 * subsetMass Q S₁)| =
        |subsetMass Q S₁ * (1 - 1 / (2 * subsetMass Q S₁))| := by
      rw [abs_mul, abs_of_pos hm1]
    rw [hmul]
    congr 1
    field_simp [hm1.ne']
  rw [hpart0, hpart1]
  have hsym : subsetMass Q S₁ - 1 / 2 = 1 / 2 - subsetMass Q S₀ := by linarith
  rw [hsym, abs_sub_comm (subsetMass Q S₀) (1 / 2)]
  ring

/-- Single-split statistical distance upper bound from a split-entropy threshold `H_s`
(`main.tex:188, 237`). -/
theorem dist_oneStepSplitPMF_le_of_splitEntropy [Fintype α] [DecidableEq α]
    (Q : PMF α) {S₀ S₁ : Finset α} {H_s : ℝ}
    (hdisj : Disjoint S₀ S₁) (hcov : Q.support ⊆ (S₀ ∪ S₁ : Finset α))
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support)
    (hH : H_s ≤ splitEntropy Q S₀ S₁) :
    dist Q (oneStepSplitPMF Q S₀ S₁ h₀ h₁) ≤ Real.sqrt (Real.log 2 / 2 * (1 - H_s)) := by
  obtain ⟨hm0, hm1, hsum1⟩ := oneStepSplit_masses Q hdisj hcov h₀ h₁
  set δ : ℝ := subsetMass Q S₁ - subsetMass Q S₀
  have hsplit : splitEntropy Q S₀ S₁ = splitEntropyDelta δ := by
    rw [splitEntropy_eq_splitEntropyDelta Q (by linarith), hsum1, div_one]
  rw [hsplit] at hH
  rw [dist_oneStepSplitPMF_eq Q hdisj hcov h₀ h₁]
  have habs_eq : |1 / 2 - subsetMass Q S₀| = |δ| / 2 := by
    have : 1 / 2 - subsetMass Q S₀ = δ / 2 := by linarith
    rw [this, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [habs_eq]
  exact abs_div_two_le_sqrt_of_splitEntropyDelta_ge (by linarith) (by linarith) hH

/-- Exact Cachin KL divergence (in bits) of a single binary split (`main.tex:187`):
`D_KL(Q' ‖ Q) / log 2 = -(1 / 2) log₂ (1 - δ²)` where `δ = ∑ P₁ - ∑ P₀`. -/
theorem klDiv_oneStepSplitPMF_eq [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : PMF α) {S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hcov : Q.support ⊆ (S₀ ∪ S₁ : Finset α))
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    (InformationTheory.klDiv (oneStepSplitPMF Q S₀ S₁ h₀ h₁).toMeasure Q.toMeasure).toReal /
        Real.log 2 =
      cachinKLBits (subsetMass Q S₁ - subsetMass Q S₀) := by
  let _ := Fintype.ofFinite α
  obtain ⟨hm0, hm1, hsum1⟩ := oneStepSplit_masses Q hdisj hcov h₀ h₁
  have hsupp : (oneStepSplitPMF Q S₀ S₁ h₀ h₁).support ⊆ Q.support :=
    (support_oneStepSplitPMF Q hdisj hcov h₀ h₁).subset
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp]
  have hsum_restrict :
      ∑ a : α, (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal *
          Real.log ((oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal / (Q a).toReal) =
        ∑ a ∈ S₀ ∪ S₁, (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal *
          Real.log ((oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal / (Q a).toReal) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have ha0 : a ∉ S₀ := fun h ↦ ha (Finset.mem_union_left S₁ h)
    have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_union_right S₀ h)
    rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
    simp [ha0, ha1]
  rw [hsum_restrict, Finset.sum_union hdisj]
  have hpart0 :
      ∑ a ∈ S₀, (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal *
          Real.log ((oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal / (Q a).toReal) =
        -(1 / 2) * Real.log (2 * subsetMass Q S₀) := by
    have hpt : ∀ a ∈ S₀,
        (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal *
          Real.log ((oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal / (Q a).toReal) =
        ((Q a).toReal / (2 * subsetMass Q S₀)) * (-Real.log (2 * subsetMass Q S₀)) := by
      intro a ha
      rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
      simp only [ha, ↓reduceIte]
      by_cases hQa : (Q a).toReal = 0
      · simp [hQa]
      · have hratio : ((Q a).toReal / (2 * subsetMass Q S₀)) / (Q a).toReal =
            (2 * subsetMass Q S₀)⁻¹ := by
          field_simp [hQa, hm0.ne']
        rw [hratio, Real.log_inv]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Finset.sum_div, ← subsetMass_eq_sum]
    have hfrac : subsetMass Q S₀ / (2 * subsetMass Q S₀) = 1 / 2 := by
      field_simp [hm0.ne']
    rw [hfrac]
    ring
  have hpart1 :
      ∑ a ∈ S₁, (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal *
          Real.log ((oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal / (Q a).toReal) =
        -(1 / 2) * Real.log (2 * subsetMass Q S₁) := by
    have hpt : ∀ a ∈ S₁,
        (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal *
          Real.log ((oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal / (Q a).toReal) =
        ((Q a).toReal / (2 * subsetMass Q S₁)) * (-Real.log (2 * subsetMass Q S₁)) := by
      intro a ha
      have ha0 : a ∉ S₀ := Finset.disjoint_right.mp hdisj ha
      rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
      simp only [ha0, ha, ↓reduceIte]
      by_cases hQa : (Q a).toReal = 0
      · simp [hQa]
      · have hratio : ((Q a).toReal / (2 * subsetMass Q S₁)) / (Q a).toReal =
            (2 * subsetMass Q S₁)⁻¹ := by
          field_simp [hQa, hm1.ne']
        rw [hratio, Real.log_inv]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Finset.sum_div, ← subsetMass_eq_sum]
    have hfrac : subsetMass Q S₁ / (2 * subsetMass Q S₁) = 1 / 2 := by
      field_simp [hm1.ne']
    rw [hfrac]
    ring
  rw [hpart0, hpart1, cachinKLBits, Real.logb]
  have hprod : (2 * subsetMass Q S₀) * (2 * subsetMass Q S₁) =
      1 - (subsetMass Q S₁ - subsetMass Q S₀) ^ 2 := by
    nlinarith [hsum1]
  have hlog_prod :
      Real.log (1 - (subsetMass Q S₁ - subsetMass Q S₀) ^ 2) =
        Real.log (2 * subsetMass Q S₀) + Real.log (2 * subsetMass Q S₁) := by
    rw [← hprod, Real.log_mul (by positivity) (by positivity)]
  rw [hlog_prod]
  ring

/-- Exact reverse KL divergence (in bits) equals the split-entropy defect `1 - h_s`
(`main.tex:188`): `D_KL(Q ‖ Q') / log 2 = 1 - splitEntropy Q S₀ S₁`. -/
theorem klDiv_cover_oneStepSplitPMF_eq [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : PMF α) {S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hcov : Q.support ⊆ (S₀ ∪ S₁ : Finset α))
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    (InformationTheory.klDiv Q.toMeasure (oneStepSplitPMF Q S₀ S₁ h₀ h₁).toMeasure).toReal /
        Real.log 2 =
      1 - splitEntropy Q S₀ S₁ := by
  let _ := Fintype.ofFinite α
  obtain ⟨hm0, hm1, hsum1⟩ := oneStepSplit_masses Q hdisj hcov h₀ h₁
  have hsupp : Q.support ⊆ (oneStepSplitPMF Q S₀ S₁ h₀ h₁).support :=
    (support_oneStepSplitPMF Q hdisj hcov h₀ h₁).symm.subset
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp]
  have hsum_restrict :
      ∑ a : α, (Q a).toReal *
          Real.log ((Q a).toReal / (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal) =
        ∑ a ∈ S₀ ∪ S₁, (Q a).toReal *
          Real.log ((Q a).toReal / (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hQa : Q a = 0 := by
      have : a ∉ Q.support := fun haQ ↦ ha (hcov haQ)
      simpa [PMF.mem_support_iff] using this
    simp [hQa]
  rw [hsum_restrict, Finset.sum_union hdisj]
  have hpart0 :
      ∑ a ∈ S₀, (Q a).toReal *
          Real.log ((Q a).toReal / (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal) =
        subsetMass Q S₀ * Real.log (2 * subsetMass Q S₀) := by
    have hpt : ∀ a ∈ S₀,
        (Q a).toReal * Real.log ((Q a).toReal / (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal) =
        (Q a).toReal * Real.log (2 * subsetMass Q S₀) := by
      intro a ha
      rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
      simp only [ha, ↓reduceIte]
      by_cases hQa : (Q a).toReal = 0
      · simp [hQa]
      · congr 2
        field_simp [hQa, hm0.ne']
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← subsetMass_eq_sum]
  have hpart1 :
      ∑ a ∈ S₁, (Q a).toReal *
          Real.log ((Q a).toReal / (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal) =
        subsetMass Q S₁ * Real.log (2 * subsetMass Q S₁) := by
    have hpt : ∀ a ∈ S₁,
        (Q a).toReal * Real.log ((Q a).toReal / (oneStepSplitPMF Q S₀ S₁ h₀ h₁ a).toReal) =
        (Q a).toReal * Real.log (2 * subsetMass Q S₁) := by
      intro a ha
      have ha0 : a ∉ S₀ := Finset.disjoint_right.mp hdisj ha
      rw [oneStepSplitPMF_apply_toReal Q hdisj h₀ h₁]
      simp only [ha0, ha, ↓reduceIte]
      by_cases hQa : (Q a).toReal = 0
      · simp [hQa]
      · congr 2
        field_simp [hQa, hm1.ne']
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← subsetMass_eq_sum]
  rw [hpart0, hpart1, splitEntropy_eq_binaryEntropyBits, hsum1, div_one, binaryEntropyBits_eq,
    Real.logb, Real.logb]
  have h1m : 1 - subsetMass Q S₀ = subsetMass Q S₁ := by linarith
  rw [h1m, Real.log_mul two_ne_zero hm0.ne', Real.log_mul two_ne_zero hm1.ne']
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog_sum : subsetMass Q S₀ * Real.log 2 + subsetMass Q S₁ * Real.log 2 = Real.log 2 := by
    rw [← add_mul, hsum1, one_mul]
  field_simp [hlog]
  linarith [hlog_sum]

/-- Cachin security upper bound in terms of the split-entropy threshold `H_s` (`main.tex:187-188`):
whenever `1 - H_s ≤ 1 / (4 log 2)` and `H_s ≤ splitEntropy Q S₀ S₁`,
`D_KL(Q' ‖ Q) / log 2 ≤ δ² / log 2 ≤ 2 (1 - H_s)`. -/
theorem klDiv_oneStepSplitPMF_le_two_mul_one_sub [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : PMF α) {S₀ S₁ : Finset α} {H_s : ℝ}
    (hdisj : Disjoint S₀ S₁) (hcov : Q.support ⊆ (S₀ ∪ S₁ : Finset α))
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support)
    (hH : H_s ≤ splitEntropy Q S₀ S₁)
    (hHs_close : 1 - H_s ≤ 1 / (4 * Real.log 2)) :
    (InformationTheory.klDiv (oneStepSplitPMF Q S₀ S₁ h₀ h₁).toMeasure Q.toMeasure).toReal /
        Real.log 2 ≤
      2 * (1 - H_s) := by
  obtain ⟨hm0, hm1, hsum1⟩ := oneStepSplit_masses Q hdisj hcov h₀ h₁
  rw [klDiv_oneStepSplitPMF_eq Q hdisj hcov h₀ h₁]
  rw [splitEntropy_eq_splitEntropyDelta Q (by linarith), hsum1, div_one] at hH
  exact cachinKLBits_le_two_mul_one_sub (by linarith) (by linarith) hH hHs_close

end SingleSplitSecurity

end Papers.arxiv_2405_15652
