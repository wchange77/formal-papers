module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_04731.CsvrgConvergence

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Genuine-Carrier `CSVRG` and `FUM` Source-Discrepancy Counterexamples (`arXiv:2406.04731v1`)

Provides concrete, compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` satisfying all standing
compactness, convexity, nontriviality, strong-convexity, smoothness, and Lipschitz assumptions
(`IsContinualComponent`) for the `CSVRG` and `FUM` discrepancies documented in
`README.md#formalization-notes`
(complemented by `exists_natural_stageFoComplexity_le_half_prob_unqueried_eq_zero` in `LowerBound`
and the `SGD`/`SGD-sparse` counterexamples in `SgdErrata`):

1. **`erratum_alg1_initPrev_zero_unbiased_counterexample`** (Erratum 1 —
   `sections_updated/Algorithm.tex`, `\label{alg:1}` lines 8–10, and
   `\label{l:unbias}`): when `prev ← 0` is not updated to `1` after Stage `1` and `1 < α`, Stage `2`
   retains `prev = 0` (`csvrgFumPrevRaw α 0 2 = 0`), violating the control-variate identity
   `tildeGrad₁ = ∇f₁(xHat_{prev})` and making the Stage-`2` `FUM` estimator biased.
2. **`erratum_fum_raw_normalizer_counterexample`** (Erratum 2 —
   `sections_updated/Algorithm.tex`, `\label{alg:frequent}` line 50, and
   `appendix_updated/ConvergenceBound.tex`, `\label{lemm:convergebound}` line 10): normalizing the
   `FUM` weighted iterate sum by `fumWeightSumRaw` (`T_i (T_i - 1) / 2 + (T_i + 1) (β - 1)`) instead
   of `fumWeightSum` (`T_i (T_i - 1) / 2 + T_i (β - 1)`) violates feasibility (`xHat_2 ∉ D`) on
   `[1, 2]` and violates the Stage-`2` convergence inequality `\label{eq:convergencebound}` on
   `unitHypercube 1`.
3. **`erratum_bounded_variance_early_stage_counterexample` and
   `erratum_accuracy_paper_steps_early_stage_counterexample`** (Erratum 3 —
   `sections_updated/Algorithm.tex`, `\label{l:bounded_variance}` and `\label{t:accuracy}`, and
   `appendix_updated/Variance.tex`, line 28): when `α * i < 1` at `i = 3`, the integer snapshot lag
   `i - prev = 1 > α * i` causes both the unadjusted variance bound `\label{l:bounded_variance}` and
   expected `ε`-optimality under `csvrgStepsPaper` to fail on
   `unitHypercube 1`.

## Main declarations

* `erratum_alg1_initPrev_zero_unbiased_counterexample`
* `erratum_fum_raw_normalizer_counterexample`
* `erratum3Comp`
* `erratum_bounded_variance_early_stage_counterexample`
* `erratum_accuracy_paper_steps_early_stage_counterexample`
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### One-dimensional Euclidean interval and quadratic component helpers -/

section Quad1dHelpers

private noncomputable def vec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![r]

private lemma vec1_apply (r : ℝ) : vec1 r 0 = r := rfl

private lemma ext_fin1 {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma apply_finset_sum_fin1 {ι : Type*} (S : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin 1)) :
    (∑ s ∈ S, F s) 0 = ∑ s ∈ S, F s 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma isClosed_box1d (lo hi : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact isClosed_Icc.preimage hcont

private lemma convex_box1d (lo hi : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y) 0 ∈ Icc lo hi
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact convex_Icc lo hi hx hy ha hb hab

private lemma isCompact_box1d (lo hi : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_box1d lo hi) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max |lo| |hi|, fun x hx ↦ ?_⟩
  rw [norm_fin1]
  rcases hx with ⟨hlo, hhi⟩
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le lo, le_max_left |lo| |hi|],
    by linarith [le_abs_self hi, le_max_right |lo| |hi|]⟩

private lemma nontrivial_box1d {lo hi : ℝ} (h : lo < hi) :
    ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi}).Nontrivial := by
  refine ⟨vec1 lo, ⟨le_rfl, h.le⟩, vec1 hi, ⟨h.le, le_rfl⟩, fun heq ↦ ?_⟩
  have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
  change lo = hi at hv
  linarith

private lemma diam_box1d {lo hi : ℝ} (h : lo ≤ hi) :
    Metric.diam {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} = hi - lo := by
  let D := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi}
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy ↦ ?_
    rw [dist_eq_norm, norm_fin1, PiLp.sub_apply]
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hlo_mem : vec1 lo ∈ D := ⟨le_rfl, h⟩
    have hhi_mem : vec1 hi ∈ D := ⟨h, le_rfl⟩
    calc hi - lo = |hi - lo| := (abs_of_nonneg (by linarith)).symm
      _ = ‖vec1 hi - vec1 lo‖ := by
          rw [norm_fin1, PiLp.sub_apply, vec1_apply, vec1_apply]
      _ = dist (vec1 hi) (vec1 lo) := (dist_eq_norm _ _).symm
      _ ≤ Metric.diam D :=
          Metric.dist_le_diam_of_mem (isCompact_box1d lo hi).isBounded hhi_mem hlo_mem

private lemma metricProj_unitHypercube_one_of_mem {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    metricProj (unitHypercube 1) (vec1 r) = vec1 r :=
  metricProj_eq_self (by
    rw [mem_unitHypercube_iff]
    intro l
    fin_cases l
    exact hr)

private lemma ridgeLoss_vec1_apply (a b lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ridgeLoss (vec1 a) b lam x = (a * x 0 - b) ^ 2 + lam * (x 0) ^ 2 := by
  rw [ridgeLoss_def, inner_fin1, norm_fin1, sq_abs]
  rfl

private lemma gradient_ridgeLoss_vec1_apply (a b lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (ridgeLoss (vec1 a) b lam) x =
      vec1 (2 * (a ^ 2 + lam) * x 0 - 2 * a * b) := by
  apply ext_fin1
  rw [gradient_ridgeLoss, inner_fin1]
  change (2 * (a * x 0 - b)) * a + (2 * lam) * x 0 = 2 * (a ^ 2 + lam) * x 0 - 2 * a * b
  ring

private lemma isContinualComponent_ridgeLoss_vec1 {D : Set (EuclideanSpace ℝ (Fin 1))}
    (hD_conv : Convex ℝ D) {μ L G a b lam : ℝ}
    (hμ : 0 < μ) (hμ_le : μ ≤ 2 * (a ^ 2 + lam)) (hL : 2 * (a ^ 2 + lam) ≤ L) (hG_nn : 0 ≤ G)
    (hG : ∀ x ∈ D, |2 * (a ^ 2 + lam) * x 0 - 2 * a * b| ≤ G) :
    IsContinualComponent D μ L G (ridgeLoss (vec1 a) b lam) := by
  have hdiff := differentiable_ridgeLoss (vec1 a) b lam
  refine ⟨hμ, by linarith, hG_nn, hdiff, ?_, ?_, ?_⟩
  · rw [strongConvexOn_iff_inner_gradient_le hD_conv hdiff]
    intro x _ y _
    rw [ridgeLoss_vec1_apply, ridgeLoss_vec1_apply, gradient_ridgeLoss_vec1_apply, inner_fin1,
      norm_fin1]
    change (a * y 0 - b) ^ 2 + lam * (y 0) ^ 2 +
        (2 * (a ^ 2 + lam) * y 0 - 2 * a * b) * (x 0 - y 0) +
        μ / 2 * |x 0 - y 0| ^ 2 ≤
      (a * x 0 - b) ^ 2 + lam * (x 0) ^ 2
    rw [sq_abs]
    have hdiff_sq : 0 ≤ (a ^ 2 + lam - μ / 2) * (x 0 - y 0) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith [show (a * x 0 - b) ^ 2 + lam * (x 0) ^ 2 -
        ((a * y 0 - b) ^ 2 + lam * (y 0) ^ 2 +
          (2 * (a ^ 2 + lam) * y 0 - 2 * a * b) * (x 0 - y 0) +
          μ / 2 * (x 0 - y 0) ^ 2) =
        (a ^ 2 + lam - μ / 2) * (x 0 - y 0) ^ 2 by ring]
  · intro x _ y _
    rw [gradient_ridgeLoss_vec1_apply, gradient_ridgeLoss_vec1_apply, norm_fin1, norm_fin1]
    change |2 * (a ^ 2 + lam) * x 0 - 2 * a * b - (2 * (a ^ 2 + lam) * y 0 - 2 * a * b)| ≤
      L * |x 0 - y 0|
    rw [show 2 * (a ^ 2 + lam) * x 0 - 2 * a * b - (2 * (a ^ 2 + lam) * y 0 - 2 * a * b) =
        2 * (a ^ 2 + lam) * (x 0 - y 0) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 2 * (a ^ 2 + lam))]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
  · intro x hx
    rw [gradient_ridgeLoss_vec1_apply, norm_fin1, vec1_apply]
    exact hG x hx

end Quad1dHelpers

/-! ### Errata 1 and 2: `initPrev = 0` bias and `fumWeightSumRaw` normalization -/

section Errata1And2

/-- **Erratum 1 counterexample** (`sections_updated/Algorithm.tex`, `\label{alg:1}` lines 8–10,
and `\label{l:unbias}`): on `unitHypercube 1` with `n = 2`,
`f_0(x) = f_1(x) = ‖x‖^2` (`IsContinualComponent (unitHypercube 1) 2 2 2`),
`x₀ = WithLp.toLp 2 ![1]`, and `ε = 10 ^ 6` (`1 < α = csvrgAlpha 2 2 2 ε`), one Stage-`1`
projected gradient step moves `x₀` to `xHat_1 = 0` (`g_1(xHat_1) - g_1(x_1^⋆) = 0 ≤ ε`). Because
Algorithm 1 initializes `prev ← 0` without updating `prev ← 1` after Stage `1`,
`csvrgFumPrevRaw α 0 2 = 0`: the control-variate identity `tildeGrad_1 = ∇f_1(xHat_{prev})` fails
at `xHat_0 = x₀`, and the Stage-`2` `FUM` estimator has nonzero bias `≠ prefixGrad f 2 xHat_1`. -/
theorem erratum_alg1_initPrev_zero_unbiased_counterexample :
    let D := unitHypercube 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ridgeLoss 0 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ε : ℝ := (10 : ℝ) ^ 6
    let α : ℝ := csvrgAlpha 2 2 2 ε
    let xHat₁ : EuclideanSpace ℝ (Fin 1) := projGdStep D (f 0) (1 / 2) x₀
    let tildeGrad₁ : EuclideanSpace ℝ (Fin 1) := gradient (f 0) xHat₁
    IsCompact D ∧ Convex ℝ D ∧ D.Nontrivial ∧ x₀ ∈ D ∧
      (∀ j : Fin 2, IsContinualComponent D 2 2 2 (f j)) ∧
      1 < α ∧
      IsEpsOptimalOn D (prefixObj f 1) ε xHat₁ ∧
      csvrgFumPrevRaw α 0 2 = 0 ∧
      tildeGrad₁ ≠ gradient (f 0) x₀ ∧
      (∑ u : Fin 1, fumEstimator (fun j ↦ gradient (f j)) 2 x₀ tildeGrad₁ xHat₁ u.1) ≠
        prefixGrad f 2 xHat₁ := by
  intro D f x₀ ε α xHat₁ tildeGrad₁
  have hx₀ : x₀ ∈ D := by
    rw [mem_unitHypercube_iff]
    intro l; fin_cases l
    change (1 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num
  have hf_comp : ∀ j : Fin 2, IsContinualComponent D 2 2 2 (f j) := by
    intro j
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := ext_fin1 rfl
    dsimp only [f]
    rw [h0]
    refine isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
    rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hε_cuberoot : ε ^ (1 / 3 : ℝ) = 100 := by
    dsimp only [ε]
    rw [show (10 : ℝ) ^ 6 = (100 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
    norm_num
  have h2_pow_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h1
  have hα_gt_one : 1 < α := by
    dsimp only [α]
    rw [csvrgAlpha_def, hε_cuberoot]
    have h2_pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hden_le : 20 * (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 80 := by nlinarith
    have hden_pos : 0 < 20 * (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    rw [one_lt_div hden_pos]
    linarith
  have hgrad_f0 : ∀ x, gradient (f 0) x = (2 : ℝ) • x := fun x ↦ by
    dsimp only [f]
    rw [gradient_ridgeLoss, inner_zero_left, sub_zero, mul_zero, zero_smul, zero_add]
    norm_num
  have hxHat₁_eq : xHat₁ = 0 := by
    dsimp only [xHat₁]
    rw [projGdStep_def, hgrad_f0, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      sub_self]
    exact metricProj_eq_self (zero_mem_unitHypercube 1)
  have hf0_min : ∀ y ∈ D, f 0 0 ≤ f 0 y := fun y _ ↦ by
    dsimp only [f]
    rw [ridgeLoss_def, ridgeLoss_def]
    simp only [inner_zero_left, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, one_mul, norm_zero]
    positivity
  have hxHat₁_opt : IsEpsOptimalOn D (prefixObj f 1) ε xHat₁ := by
    rw [isEpsOptimalOn_iff]
    refine ⟨hxHat₁_eq ▸ zero_mem_unitHypercube 1, fun y hy ↦ ?_⟩
    rw [hxHat₁_eq, prefixObj_one f (by omega) 0, prefixObj_one f (by omega) y]
    linarith [hf0_min y hy, show (0 : ℝ) ≤ ε by dsimp only [ε]; positivity]
  have hprev_zero : csvrgFumPrevRaw α 0 2 = 0 := csvrgFumPrevRaw_zero_two_of_one_lt hα_gt_one
  have htg_zero : tildeGrad₁ = 0 := by
    dsimp only [tildeGrad₁]
    rw [hxHat₁_eq, hgrad_f0, smul_zero]
  have htg_ne : tildeGrad₁ ≠ gradient (f 0) x₀ := by
    intro heq
    rw [htg_zero, hgrad_f0] at heq
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    change (0 : ℝ) = 2 * 1 at hv
    norm_num at hv
  have hest_ne :
      (∑ u : Fin 1, fumEstimator (fun j ↦ gradient (f j)) 2 x₀ tildeGrad₁ xHat₁ u.1) ≠
        prefixGrad f 2 xHat₁ := by
    rw [Fin.sum_univ_one, fumEstimator_of_lt _ (by omega) (by omega) _ _ _ (by simp),
      hxHat₁_eq, htg_zero]
    have hgrad_f1 : gradient (f 1) 0 = 0 := by
      dsimp only [f]
      rw [gradient_ridgeLoss]
      simp
    have hpref2_zero : prefixGrad f 2 0 = 0 := by
      rw [prefixGrad_def]
      have h0_grad : ∀ k : Fin 2, gradient (f k) 0 = 0 := fun k ↦ by
        fin_cases k
        · rw [hgrad_f0, smul_zero]
        · exact hgrad_f1
      simp [h0_grad]
    rw [hgrad_f0 0, smul_zero, hgrad_f0 x₀, hpref2_zero]
    intro heq
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    change (1 - 1 / (2 : ℝ)) * (0 - 2 * 1 + 0) + 1 / (2 : ℝ) * 0 = 0 at hv
    norm_num at hv
  exact ⟨isCompact_unitHypercube 1, convex_unitHypercube 1, nontrivial_unitHypercube zero_lt_one,
    hx₀, hf_comp, hα_gt_one, hxHat₁_opt, hprev_zero, htg_ne, hest_ne⟩

/-- **Erratum 2 counterexample** (`sections_updated/Algorithm.tex`, `\label{alg:frequent}` line 50,
and `appendix_updated/ConvergenceBound.tex`, `\label{lemm:convergebound}` line 10):
1. *Feasibility failure*: on `D₁ = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 1 2}` with `n = 2`,
   `f_0(x) = f_1(x) = (x 0 - 1)^2` (`IsContinualComponent D₁ 2 2 2`), and
   `x₀ = WithLp.toLp 2 ![1] ∈ D₁`, every Stage-`2` `FUM` iterate equals `x₀`, so normalizing by
   `fumWeightSumRaw 2 2 T₂` (`1 ≤ T₂`) produces an output outside `D₁`.
2. *Convergence-bound failure*: on `unitHypercube 1` with the same objectives
   (`IsContinualComponent (unitHypercube 1) 2 2 4`), `x₀ = WithLp.toLp 2 ![1]`, `T₂ = 1`,
   `α = 1 / 1000`, and `ε = 1 / 100000`, Stage `1` is `0`-optimal (`≤ ε`) and
   `‖x_2^0 - x_2^⋆‖^2 = 0`, yet the `fumWeightSumRaw`-normalized Stage-`2` output
   `WithLp.toLp 2 ![1 / 2]` strictly violates `\label{eq:convergencebound}`. -/
theorem erratum_fum_raw_normalizer_counterexample :
    (let D₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc 1 2}
     let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
       fun _ ↦ ridgeLoss (WithLp.toLp 2 ![1]) 1 0
     let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     IsCompact D₁ ∧ Convex ℝ D₁ ∧ D₁.Nontrivial ∧ x₀ ∈ D₁ ∧
       (∀ j : Fin 2, IsContinualComponent D₁ 2 2 2 (f j)) ∧
       ∀ T₂ : ℕ, 1 ≤ T₂ →
         let xSeq := fumTraj D₁ (fun j ↦ gradient (f j)) 2 2 2 x₀ x₀ (gradient (f 0) x₀)
           (fun _ ↦ 0)
         (fumWeightSumRaw 2 2 T₂)⁻¹ •
           (∑ s ∈ Finset.range T₂, fumWeight 2 2 s • xSeq (s + 1)) ∉ D₁) ∧
    (let D₂ := unitHypercube 1
     let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
       fun _ ↦ ridgeLoss (WithLp.toLp 2 ![1]) 1 0
     let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     let α : ℝ := 1 / 1000
     let ε : ℝ := 1 / 100000
     let xSeq := fumTraj D₂ (fun j ↦ gradient (f j)) 2 2 2 x₀ x₀ (gradient (f 0) x₀) (fun _ ↦ 0)
     let xHat₂Raw :=
       (fumWeightSumRaw 2 2 1)⁻¹ • ∑ s ∈ Finset.range 1, fumWeight 2 2 s • xSeq (s + 1)
     IsCompact D₂ ∧ Convex ℝ D₂ ∧ D₂.Nontrivial ∧ x₀ ∈ D₂ ∧
       (∀ j : Fin 2, IsContinualComponent D₂ 2 2 4 (f j)) ∧
       prefixObj f 1 x₀ - prefixObj f 1 (prefixMinimizer D₂ f 1) ≤ ε ∧
       (fumWeightSumRaw 2 2 1)⁻¹ *
           (2 / 8 * (fumBeta 2 2 - 1) * (fumBeta 2 2 - 2) *
               ‖xSeq 0 - prefixMinimizer D₂ f 2‖ ^ 2 +
             (fumKappa 2 2) ^ 2 * 4 ^ 2 * α ^ 2 * (1 / 2) * 1 +
             2 * (fumKappa 2 2) ^ 2 * ε * 1) <
         prefixObj f 2 xHat₂Raw - prefixObj f 2 (prefixMinimizer D₂ f 2)) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ridgeLoss (vec1 1) 1 0
  let x₀ := vec1 1
  have hgrad_x0 : ∀ j : Fin 2, gradient (f j) x₀ = 0 := fun _ ↦ by
    dsimp only [f, x₀]
    rw [gradient_ridgeLoss_vec1_apply]
    apply ext_fin1
    change 2 * (1 ^ 2 + 0) * 1 - 2 * 1 * 1 = 0
    ring
  have htraj_const : ∀ (D : Set (EuclideanSpace ℝ (Fin 1))), x₀ ∈ D →
      ∀ k : ℕ, fumTraj D (fun j ↦ gradient (f j)) 2 2 2 x₀ x₀ (gradient (f 0) x₀) (fun _ ↦ 0) k =
        x₀ := by
    intro D hx₀ k
    induction k with
    | zero => rfl
    | succ s ih =>
      rw [fumTraj_succ, ih, fumEstimator_of_lt _ (by omega) (by omega) _ _ _ (by omega)]
      change metricProj D (x₀ - _ •
        ((1 - 1 / (2 : ℝ)) • (gradient (f 0) x₀ - gradient (f 0) x₀ + gradient (f 0) x₀) +
          (1 / (2 : ℝ)) • gradient (f 1) x₀)) = x₀
      rw [hgrad_x0 0]
      simp only [sub_self, add_zero, smul_zero, sub_zero]
      exact metricProj_eq_self hx₀
  constructor
  · let D₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc 1 2}
    have hx₀_D₁ : x₀ ∈ D₁ := ⟨le_rfl, by change (1 : ℝ) ≤ 2; norm_num⟩
    have hf_D₁ : ∀ j : Fin 2, IsContinualComponent D₁ 2 2 2 (f j) := fun _ ↦
      isContinualComponent_ridgeLoss_vec1 (convex_box1d 1 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ by
        rcases hx with ⟨hlo, hhi⟩
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
    refine ⟨isCompact_box1d 1 2, convex_box1d 1 2, nontrivial_box1d one_lt_two, hx₀_D₁, hf_D₁,
      fun T₂ hT₂ ↦ ?_⟩
    dsimp only
    intro hmem
    have hsum_eq :
        (∑ s ∈ Finset.range T₂,
            fumWeight 2 2 s •
              fumTraj D₁ (fun j ↦ gradient (f j)) 2 2 2 x₀ x₀ (gradient (f 0) x₀) (fun _ ↦ 0)
                (s + 1)) =
          (fumWeightSum 2 2 T₂) • x₀ := by
      simp_rw [htraj_const D₁ hx₀_D₁, ← Finset.sum_smul, sum_fumWeight_eq]
    have hmem' : (fumWeightSumRaw 2 2 T₂)⁻¹ • (fumWeightSum 2 2 T₂ • x₀) ∈ D₁ := by
      rw [← hsum_eq]
      exact hmem
    rw [smul_smul] at hmem'
    have hcoord : 1 ≤ (fumWeightSumRaw 2 2 T₂)⁻¹ * fumWeightSum 2 2 T₂ * 1 := hmem'.1
    have hZ_pos : 0 < fumWeightSum 2 2 T₂ :=
      fumWeightSum_pos zero_lt_two le_rfl hT₂
    have hbeta : fumBeta 2 2 = 72 := by rw [fumBeta_def]; norm_num
    have hraw_gt : fumWeightSum 2 2 T₂ < fumWeightSumRaw 2 2 T₂ := by
      rw [fumWeightSumRaw_eq_add, hbeta]
      linarith
    have hraw_pos : 0 < fumWeightSumRaw 2 2 T₂ := hZ_pos.trans hraw_gt
    have hlt_one : (fumWeightSumRaw 2 2 T₂)⁻¹ * fumWeightSum 2 2 T₂ * 1 < 1 := by
      rw [mul_one, inv_mul_lt_iff₀ hraw_pos, mul_one]
      exact hraw_gt
    linarith
  · let D₂ := unitHypercube 1
    have hx₀_D₂ : x₀ ∈ D₂ := by
      rw [mem_unitHypercube_iff]
      intro l; fin_cases l
      change (1 : ℝ) ∈ Icc (-1 : ℝ) 1
      norm_num
    have hf_D₂ : ∀ j : Fin 2, IsContinualComponent D₂ 2 2 4 (f j) := fun _ ↦
      isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ by
        rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
    have hpref_val : ∀ (i : ℕ), 1 ≤ i → i ≤ 2 → ∀ y : EuclideanSpace ℝ (Fin 1),
        prefixObj f i y = (y 0 - 1) ^ 2 := by
      intro i hi hin y
      interval_cases i
      · rw [prefixObj_one f (by omega)]
        dsimp only [f]
        rw [ridgeLoss_vec1_apply]
        ring
      · rw [prefixObj_last f y, TauCeti.finiteSumObj_def, Fin.sum_univ_two]
        dsimp only [f]
        rw [ridgeLoss_vec1_apply]
        ring
    have hmin_eq : ∀ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ 2), prefixMinimizer D₂ f i = x₀ := by
      intro i hi hin
      apply Eq.symm
      rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 1) (isCompact_unitHypercube 1) hf_D₂
        hi hin]
      refine ⟨hx₀_D₂, fun y _ ↦ ?_⟩
      change prefixObj f i x₀ ≤ prefixObj f i y
      rw [hpref_val i hi hin x₀, hpref_val i hi hin y, vec1_apply, sub_self, sq]
      nlinarith [sq_nonneg (y 0 - 1)]
    refine ⟨isCompact_unitHypercube 1, convex_unitHypercube 1, nontrivial_unitHypercube zero_lt_one,
      hx₀_D₂, hf_D₂, ?_, ?_⟩
    · change prefixObj f 1 x₀ - prefixObj f 1 (prefixMinimizer D₂ f 1) ≤ 1 / 100000
      rw [hmin_eq 1 le_rfl (by omega), sub_self]
      norm_num
    · change (fumWeightSumRaw 2 2 1)⁻¹ *
          (2 / 8 * (fumBeta 2 2 - 1) * (fumBeta 2 2 - 2) *
              ‖fumTraj D₂ (fun j ↦ gradient (f j)) 2 2 2 x₀ x₀ (gradient (f 0) x₀) (fun _ ↦ 0) 0 -
                  prefixMinimizer D₂ f 2‖ ^ 2 +
            (fumKappa 2 2) ^ 2 * 4 ^ 2 * ((1 / 1000 : ℝ) ^ 2) * (1 / 2) * 1 +
            2 * (fumKappa 2 2) ^ 2 * (1 / 100000 : ℝ) * 1) <
        prefixObj f 2
            ((fumWeightSumRaw 2 2 1)⁻¹ •
              ∑ s ∈ Finset.range 1,
                fumWeight 2 2 s •
                  fumTraj D₂ (fun j ↦ gradient (f j)) 2 2 2 x₀ x₀ (gradient (f 0) x₀) (fun _ ↦ 0)
                    (s + 1)) -
          prefixObj f 2 (prefixMinimizer D₂ f 2)
      rw [hmin_eq 2 (by omega) le_rfl, htraj_const D₂ hx₀_D₂ 0, sub_self, norm_zero,
        Finset.sum_range_one, htraj_const D₂ hx₀_D₂ 1, hpref_val 2 (by omega) le_rfl,
        hpref_val 2 (by omega) le_rfl x₀]
      have hcoord :
          ((fumWeightSumRaw 2 2 1)⁻¹ • (fumWeight 2 2 0 • x₀)) 0 = 1 / 2 := by
        rw [smul_smul, PiLp.smul_apply, smul_eq_mul, vec1_apply, fumWeightSumRaw_def, fumWeight_def,
          fumBeta_def]
        norm_num
      rw [hcoord, vec1_apply, fumWeightSumRaw_def, fumBeta_def, fumKappa_def]
      norm_num

end Errata1And2

/-! ### Erratum 3: Early-stage snapshot lag in Lemma `\label{l:bounded_variance}` and
Theorem `\label{t:accuracy}` -/

section Erratum3

/-- Three-component strongly convex quadratic family on `EuclideanSpace ℝ (Fin 1)` witnessing the
early-stage snapshot-lag discrepancy at Stage `i = 3`:
`f_0(x) = 2 (x 0)^2`, `f_1(x) = (7 / 2) (x 0)^2`, and `f_2(x) = (x 0 - 2)^2 + (x 0)^2`. -/
noncomputable def erratum3Comp : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ
  | ⟨0, _⟩ => ridgeLoss 0 0 2
  | ⟨1, _⟩ => ridgeLoss 0 0 (7 / 2)
  | ⟨2, _⟩ => ridgeLoss (WithLp.toLp 2 ![1]) 2 1

private lemma erratum3Comp_zero : erratum3Comp 0 = ridgeLoss (vec1 0) 0 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := ext_fin1 rfl
  rw [← h0]; rfl

private lemma erratum3Comp_one : erratum3Comp 1 = ridgeLoss (vec1 0) 0 (7 / 2) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := ext_fin1 rfl
  rw [← h0]; rfl

private lemma erratum3Comp_two : erratum3Comp 2 = ridgeLoss (vec1 1) 2 1 := rfl

private def p5Poly (t : ℕ) : ℝ :=
  ((t : ℝ) + 283) * ((t : ℝ) + 284) * ((t : ℝ) + 285) * ((t : ℝ) + 286) * ((t : ℝ) + 287)

private def q4Poly (t : ℕ) : ℝ :=
  ((t : ℝ) + 284) * ((t : ℝ) + 285) * ((t : ℝ) + 286) * ((t : ℝ) + 287)

private lemma p5Poly_pos (t : ℕ) : 0 < p5Poly t := by
  dsimp only [p5Poly]; positivity

private lemma q4Poly_pos (t : ℕ) : 0 < q4Poly t := by
  dsimp only [q4Poly]; positivity

private lemma p5Poly_succ (t : ℕ) : p5Poly (t + 1) = q4Poly t * ((t : ℝ) + 288) := by
  dsimp only [p5Poly, q4Poly]; push_cast; ring

private lemma p5Poly_eq_mul_q4Poly (t : ℕ) : p5Poly t = ((t : ℝ) + 283) * q4Poly t := by
  dsimp only [p5Poly, q4Poly]; ring

private lemma isContinualComponent_erratum3Comp (j : Fin 3) :
    IsContinualComponent (unitHypercube 1) 4 8 8 (erratum3Comp j) := by
  fin_cases j <;> dsimp only
  · change IsContinualComponent (unitHypercube 1) 4 8 8 (erratum3Comp 0)
    rw [erratum3Comp_zero]
    refine isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
    rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · change IsContinualComponent (unitHypercube 1) 4 8 8 (erratum3Comp 1)
    rw [erratum3Comp_one]
    refine isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
    rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · change IsContinualComponent (unitHypercube 1) 4 8 8 (erratum3Comp 2)
    rw [erratum3Comp_two]
    refine isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
    rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma erratum3_fractional_params :
    let ε : ℝ := 1 / (10 : ℝ) ^ 30
    csvrgAlpha 4 8 8 ε = 1 / (8 * (10 : ℝ) ^ 11) ∧
      csvrgStepsPaper 4 8 8 ε 3 = 384 * 10 ^ 16 + 36 * 10 ^ 10 + 3456 := by
  intro ε
  have h8_pow : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h4_pow : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hε_cuberoot : ε ^ (1 / 3 : ℝ) = 1 / (10 : ℝ) ^ 10 := by
    dsimp only [ε]
    rw [show (1 / (10 : ℝ) ^ 30 : ℝ) = (1 / (10 : ℝ) ^ 10) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hε_sqrt : Real.sqrt ε = 1 / (10 : ℝ) ^ 15 := by
    dsimp only [ε]
    rw [show (1 / (10 : ℝ) ^ 30 : ℝ) = (1 / (10 : ℝ) ^ 15) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  constructor
  · rw [csvrgAlpha_def, h8_pow, hε_cuberoot]
    norm_num
  · rw [csvrgStepsPaper_def, h8_pow, h4_pow, hε_cuberoot, hε_sqrt, Nat.cast_ofNat]
    have hexact :
        (720 * 8 * 8 ^ 2 / (32 * 3 * (1 / (10 : ℝ) ^ 15)) +
          9 * 4 * 4 / (1 / (10 : ℝ) ^ 10 * 4) +
          864 * 8 ^ 2 / 4 ^ 2 : ℝ) =
        ((384 * 10 ^ 16 + 36 * 10 ^ 10 + 3456 : ℕ) : ℝ) := by
      push_cast; norm_num
    rw [hexact, Nat.ceil_natCast]

private lemma erratum3_prefix_minimizers :
    prefixMinimizer (unitHypercube 1) erratum3Comp 1 = 0 ∧
      prefixMinimizer (unitHypercube 1) erratum3Comp 2 = 0 ∧
      prefixMinimizer (unitHypercube 1) erratum3Comp 3 = vec1 (4 / 15) ∧
      ∀ y : EuclideanSpace ℝ (Fin 1),
        prefixObj erratum3Comp 3 y - prefixObj erratum3Comp 3 (vec1 (4 / 15)) =
          (5 / 2 : ℝ) * (y 0 - 4 / 15) ^ 2 := by
  have hf := isContinualComponent_erratum3Comp
  have h0_mem := zero_mem_unitHypercube 1
  have h415_mem : vec1 (4 / 15) ∈ unitHypercube 1 := by
    rw [mem_unitHypercube_iff]
    intro l; fin_cases l
    change (4 / 15 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num
  have hpref1 : ∀ y, prefixObj erratum3Comp 1 y = 2 * (y 0) ^ 2 := fun y ↦ by
    rw [prefixObj_one erratum3Comp (by omega)]
    change erratum3Comp 0 y = _
    rw [erratum3Comp_zero, ridgeLoss_vec1_apply]
    ring
  have hpref2 : ∀ y, prefixObj erratum3Comp 2 y = (11 / 4 : ℝ) * (y 0) ^ 2 := fun y ↦ by
    rw [prefixObj_def]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ j.1 < 2) = {0, 1} := by decide
    rw [hfilt, Finset.sum_pair (by decide), erratum3Comp_zero, erratum3Comp_one,
      ridgeLoss_vec1_apply, ridgeLoss_vec1_apply]
    ring
  have hpref3 : ∀ y,
      prefixObj erratum3Comp 3 y = (5 / 2 : ℝ) * (y 0) ^ 2 - (4 / 3 : ℝ) * y 0 + 4 / 3 := fun y ↦ by
    rw [prefixObj_last erratum3Comp y, TauCeti.finiteSumObj_def, Fin.sum_univ_three,
      erratum3Comp_zero, erratum3Comp_one, erratum3Comp_two, ridgeLoss_vec1_apply,
      ridgeLoss_vec1_apply, ridgeLoss_vec1_apply]
    ring
  refine ⟨?_, ?_, ?_, fun y ↦ ?_⟩
  · apply Eq.symm
    rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 1) (isCompact_unitHypercube 1) hf
      le_rfl (by omega)]
    refine ⟨h0_mem, fun y _ ↦ ?_⟩
    change prefixObj erratum3Comp 1 0 ≤ prefixObj erratum3Comp 1 y
    rw [hpref1 0, hpref1 y]; simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (y 0)]
  · apply Eq.symm
    rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 1) (isCompact_unitHypercube 1) hf
      (by omega) (by omega)]
    refine ⟨h0_mem, fun y _ ↦ ?_⟩
    change prefixObj erratum3Comp 2 0 ≤ prefixObj erratum3Comp 2 y
    rw [hpref2 0, hpref2 y]; simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (y 0)]
  · apply Eq.symm
    rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 1) (isCompact_unitHypercube 1) hf
      (by omega) le_rfl]
    refine ⟨h415_mem, fun y _ ↦ ?_⟩
    change prefixObj erratum3Comp 3 (vec1 (4 / 15)) ≤ prefixObj erratum3Comp 3 y
    rw [hpref3 (vec1 (4 / 15)), hpref3 y, vec1_apply]
    nlinarith [sq_nonneg (y 0 - 4 / 15)]
  · rw [hpref3 y, hpref3 (vec1 (4 / 15)), vec1_apply]
    ring

private lemma erratum3_grad_apply :
    (∀ x, gradient (erratum3Comp 0) x = vec1 (4 * x 0)) ∧
      (∀ x, gradient (erratum3Comp 1) x = vec1 (7 * x 0)) ∧
      (∀ x, gradient (erratum3Comp 2) x = vec1 (4 * x 0 - 4)) ∧
      (∀ x, prefixGrad erratum3Comp 3 x = vec1 (5 * x 0 - 4 / 3)) := by
  have hg0 : ∀ x, gradient (erratum3Comp 0) x = vec1 (4 * x 0) := fun x ↦ by
    rw [erratum3Comp_zero, gradient_ridgeLoss_vec1_apply]; congr 1; ring
  have hg1 : ∀ x, gradient (erratum3Comp 1) x = vec1 (7 * x 0) := fun x ↦ by
    rw [erratum3Comp_one, gradient_ridgeLoss_vec1_apply]; congr 1; ring
  have hg2 : ∀ x, gradient (erratum3Comp 2) x = vec1 (4 * x 0 - 4) := fun x ↦ by
    rw [erratum3Comp_two, gradient_ridgeLoss_vec1_apply]; congr 1; ring
  refine ⟨hg0, hg1, hg2, fun x ↦ ?_⟩
  rw [prefixGrad_def]
  have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ j.1 < 3) = Finset.univ := by decide
  rw [hfilt, Fin.sum_univ_three, hg0, hg1, hg2]
  apply ext_fin1
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vec1_apply]
  ring

private lemma erratum3_stages_one_two_zero {ε α : ℝ} (hα_pos : 0 < α) (hα_lt : 3 * α < 1)
    (T : ℕ → ℕ) (ω : CsvrgSampleSpace 3 T) :
    let g := fun j : Fin 3 ↦ gradient (erratum3Comp j)
    csvrgOutput (unitHypercube 1) g 4 8 8 ε α T 0 1 ω = 0 ∧
      csvrgOutput (unitHypercube 1) g 4 8 8 ε α T 0 2 ω = 0 ∧
      csvrgFumPrev α 3 = 2 ∧
      csvrgTildeGradBefore (unitHypercube 1) g 4 8 8 ε α T 0 3 ω = 0 := by
  intro g
  obtain ⟨hg0, hg1, _, _⟩ := erratum3_grad_apply
  have hg0_zero : g 0 0 = 0 := by
    dsimp only [g]; rw [hg0]; exact ext_fin1 (by simp [vec1])
  have hg1_zero : g 1 0 = 0 := by
    dsimp only [g]; rw [hg1]; exact ext_fin1 (by simp [vec1])
  let gdStep0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ metricProj (unitHypercube 1) (x - (1 / (8 : ℝ)) • g 0 x)
  have hgd_step : gdStep0 0 = 0 := by
    dsimp only [gdStep0]
    rw [hg0_zero, smul_zero, sub_zero]
    exact metricProj_eq_self (zero_mem_unitHypercube 1)
  have hgd_iter : ∀ k, (gdStep0^[k]) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hgd_step]
  have hx1 : csvrgOutput (unitHypercube 1) g 4 8 8 ε α T 0 1 ω = 0 := by
    rw [csvrgOutput_one (by omega : 0 < 3)]
    exact hgd_iter _
  have hprev2_eq1 : csvrgFumPrev α 2 = 1 := by
    have htrig2 : csvrgTrigger α (csvrgPrevBefore α 2) 2 = true := by
      rw [csvrgPrevBefore_two, csvrgTrigger_eq_true_iff]
      push_cast
      linarith
    exact csvrgFumPrev_of_trigger_true htrig2
  have hprev3 : csvrgFumPrev α 3 = 2 := by
    have htrig2 : csvrgTrigger α (csvrgPrevBefore α 2) 2 = true := by
      rw [csvrgPrevBefore_two, csvrgTrigger_eq_true_iff]
      push_cast
      linarith
    have hprev3_before : csvrgPrevBefore α 3 = 2 := by
      rw [csvrgPrevBefore_add_one α le_rfl, csvrgPrevAfter_of_trigger_true htrig2]
    have htrig3 : csvrgTrigger α (csvrgPrevBefore α 3) 3 = true := by
      rw [hprev3_before, csvrgTrigger_eq_true_iff]
      push_cast
      linarith
    exact csvrgFumPrev_of_trigger_true htrig3
  have htg_before2 : csvrgTildeGradBefore (unitHypercube 1) g 4 8 8 ε α T 0 2 ω = 0 := by
    rw [csvrgTildeGradBefore_eq_prefixGrad (unitHypercube 1) erratum3Comp 4 8 8 ε α T 0
        (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) ω,
      hprev2_eq1, hx1, prefixGrad_one erratum3Comp (by omega) 0]
    exact hg0_zero
  have htraj2_zero : ∀ k,
      fumTraj (unitHypercube 1) g 4 8 2 0 0 0 (csvrgRoundSample ω 2) k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ s ih =>
      rw [fumTraj_succ, ih, fumEstimator_def, dite_eq_left ⟨le_rfl, by omega⟩]
      have hmod : csvrgRoundSample ω 2 s % (2 - 1) = 0 := Nat.mod_one _
      simp only [hmod]
      change metricProj (unitHypercube 1) (0 - _ • ((1 - 1 / (2 : ℝ)) •
        (g 0 0 - g 0 0 + 0) + (1 / (2 : ℝ)) • g 1 0)) = 0
      rw [hg0_zero, hg1_zero]
      simp only [sub_self, add_zero, smul_zero]
      exact metricProj_eq_self (zero_mem_unitHypercube 1)
  have hx2 : csvrgOutput (unitHypercube 1) g 4 8 8 ε α T 0 2 ω = 0 := by
    rw [csvrgOutput_of_two_le _ _ _ _ _ _ _ _ _ (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) ω,
      hprev2_eq1, hx1, htg_before2, fumOutput_def]
    dsimp only
    split_ifs
    · rfl
    · simp_rw [htraj2_zero, smul_zero, Finset.sum_const_zero, smul_zero]
  have htg_before3 : csvrgTildeGradBefore (unitHypercube 1) g 4 8 8 ε α T 0 3 ω = 0 := by
    dsimp only [g]
    rw [csvrgTildeGradBefore_eq_prefixGrad (unitHypercube 1) erratum3Comp 4 8 8 ε α T 0
        (by omega : 2 ≤ 3) le_rfl ω,
      hprev3, hx2, prefixGrad_def]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ j.1 < 2) = {0, 1} := by decide
    rw [hfilt, Finset.sum_pair (by decide)]
    change ((3 - 1 : ℕ) : ℝ)⁻¹ • (gradient (erratum3Comp 0) 0 + gradient (erratum3Comp 1) 0) = 0
    rw [show gradient (erratum3Comp 0) 0 = 0 from hg0_zero,
      show gradient (erratum3Comp 1) 0 = 0 from hg1_zero, add_zero, smul_zero]
  exact ⟨hx1, hx2, hprev3, htg_before3⟩

private def sigmaSign (u : ℕ) : ℝ :=
  if u = 0 then -1 else 1

private lemma sigmaSign_sq {u : ℕ} : sigmaSign u ^ 2 = 1 := by
  dsimp only [sigmaSign]; split_ifs <;> norm_num

private lemma sum_fin2_sigmaSign : ∑ u : Fin 2, sigmaSign u.1 = 0 := by
  rw [Fin.sum_univ_two]; dsimp only [sigmaSign]; norm_num

private lemma erratum3_stage3_traj {ε α : ℝ} (hα_pos : 0 < α) (hα_lt : 3 * α < 1)
    (T : ℕ → ℕ) (ω : CsvrgSampleSpace 3 T) :
    let g := fun j : Fin 3 ↦ gradient (erratum3Comp j)
    let y : ℕ → ℝ := fun t ↦ csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 t ω 0
    (∀ t, 0 ≤ y t ∧ y t ≤ 1 / 3) ∧
      (∀ t < T 3,
        csvrgRoundEst (unitHypercube 1) g 4 8 8 ε α T 0 3 t ω -
            prefixGrad erratum3Comp 3
              (csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 t ω) =
          vec1 (sigmaSign (csvrgRoundSample ω 3 t) * y t)) ∧
      (∀ s ≤ T 3,
        p5Poly s * (y s - 4 / 15) =
          p5Poly 0 * (-4 / 15) -
            ∑ r ∈ Finset.range s, q4Poly r * sigmaSign (csvrgRoundSample ω 3 r) * y r) := by
  intro g y
  obtain ⟨_, hx2, hprev3, htg3⟩ := erratum3_stages_one_two_zero (ε := ε) hα_pos hα_lt T ω
  obtain ⟨hg0, hg1, hg2, hpref3⟩ := erratum3_grad_apply
  have hiter_eq : ∀ t,
      csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 t ω =
        fumTraj (unitHypercube 1) g 4 8 3 0 0 0 (csvrgRoundSample ω 3) t := fun t ↦ by
    rw [csvrgRoundIter_def, hprev3, hx2, htg3]
  have hest_val : ∀ (x : EuclideanSpace ℝ (Fin 1)) (u : ℕ), u < 2 →
      fumEstimator g 3 0 0 x u = vec1 ((5 * x 0 - 4 / 3) + sigmaSign u * x 0) := by
    intro x u hu
    rw [fumEstimator_of_lt g (by omega) le_rfl 0 0 x hu]
    interval_cases u
    · change (1 - 1 / (3 : ℝ)) • (g 0 x - g 0 0 + 0) + (1 / (3 : ℝ)) • g 2 x = _
      dsimp only [g]
      rw [hg0 x, hg0 0, hg2 x]
      apply ext_fin1
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        vec1_apply, sigmaSign, ↓reduceIte]
      ring
    · change (1 - 1 / (3 : ℝ)) • (g 1 x - g 1 0 + 0) + (1 / (3 : ℝ)) • g 2 x = _
      dsimp only [g]
      rw [hg1 x, hg1 0, hg2 x]
      apply ext_fin1
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        vec1_apply, sigmaSign, one_ne_zero, ↓reduceIte]
      ring
  have hest_mod : ∀ (x : EuclideanSpace ℝ (Fin 1)) (u : ℕ),
      fumEstimator g 3 0 0 x u =
        vec1 ((5 * x 0 - 4 / 3) + sigmaSign (u % 2) * x 0) := by
    intro x u
    have hmod_eq : fumEstimator g 3 0 0 x u = fumEstimator g 3 0 0 x (u % 2) := by
      rw [fumEstimator_def, fumEstimator_def, dite_eq_left ⟨by omega, le_rfl⟩,
        dite_eq_left ⟨by omega, le_rfl⟩]
      have hm : u % 2 % (3 - 1) = u % (3 - 1) := Nat.mod_mod u 2
      simp only [hm]
    rw [hmod_eq, hest_val x (u % 2) (Nat.mod_lt u zero_lt_two)]
  have hstep_mod : ∀ t,
      0 ≤ y t ∧ y t ≤ 1 / 3 ∧
        y (t + 1) =
          y t - (1 / ((t : ℝ) + 288)) *
            ((5 * y t - 4 / 3) + sigmaSign (csvrgRoundSample ω 3 t % 2) * y t) := by
    have hinv_box : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3) (t : ℕ) (u : ℕ),
        let nv := r - (1 / ((t : ℝ) + 288)) * ((5 * r - 4 / 3) + sigmaSign (u % 2) * r)
        0 ≤ nv ∧ nv ≤ 1 / 3 := by
      intro r hr0 hr1 t u nv
      have hden : (0 : ℝ) < (t : ℝ) + 288 := by positivity
      have hσ : sigmaSign (u % 2) = -1 ∨ sigmaSign (u % 2) = 1 := by
        dsimp only [sigmaSign]; split_ifs <;> simp
      rcases hσ with h | h
      · have hrew : nv = (((t : ℝ) + 284) * r + 4 / 3) / ((t : ℝ) + 288) := by
          dsimp only [nv]; rw [h]; field_simp [hden.ne']; ring
        rw [hrew]
        exact ⟨div_nonneg (by nlinarith) hden.le, (div_le_iff₀ hden).mpr (by nlinarith)⟩
      · have hrew : nv = (((t : ℝ) + 282) * r + 4 / 3) / ((t : ℝ) + 288) := by
          dsimp only [nv]; rw [h]; field_simp [hden.ne']; ring
        rw [hrew]
        exact ⟨div_nonneg (by nlinarith) hden.le, (div_le_iff₀ hden).mpr (by nlinarith)⟩
    have hrec_eq : ∀ t, 0 ≤ y t → y t ≤ 1 / 3 →
        y (t + 1) =
          y t - (1 / ((t : ℝ) + 288)) *
            ((5 * y t - 4 / 3) + sigmaSign (csvrgRoundSample ω 3 t % 2) * y t) := by
      intro t hlo hhi
      obtain ⟨hnv0, hnv1⟩ := hinv_box (y t) hlo hhi t (csvrgRoundSample ω 3 t)
      dsimp only [y]
      rw [hiter_eq (t + 1), fumTraj_succ, hest_mod]
      set xt := fumTraj (unitHypercube 1) g 4 8 3 0 0 0 (csvrgRoundSample ω 3) t
      have hxt_eq : xt 0 = y t := by dsimp only [y]; rw [hiter_eq t]
      let nv := y t - (1 / ((t : ℝ) + 288)) *
        ((5 * y t - 4 / 3) + sigmaSign (csvrgRoundSample ω 3 t % 2) * y t)
      have hinside :
          xt - (4 / (4 * ((t : ℝ) + 72 * 8 ^ 2 / 4 ^ 2))) •
              vec1 ((5 * xt 0 - 4 / 3) + sigmaSign (csvrgRoundSample ω 3 t % 2) * xt 0) =
            vec1 nv := by
        apply ext_fin1
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply, hxt_eq, nv]
        have h72 : (4 / (4 * ((t : ℝ) + 72 * 8 ^ 2 / 4 ^ 2)) : ℝ) = 1 / ((t : ℝ) + 288) := by
          have hden : (t : ℝ) + 288 ≠ 0 := by positivity
          field_simp [hden]
          ring
        rw [h72]
      rw [hinside,
        metricProj_unitHypercube_one_of_mem ⟨by dsimp only [nv]; linarith [hnv0],
          by dsimp only [nv]; linarith [hnv1]⟩,
        vec1_apply]
    have hbounds : ∀ t, 0 ≤ y t ∧ y t ≤ 1 / 3 := by
      intro t
      induction t with
      | zero =>
        have hy0 : y 0 = 0 := by dsimp only [y]; rw [hiter_eq 0, fumTraj_zero, PiLp.zero_apply]
        rw [hy0]; exact ⟨le_rfl, by norm_num⟩
      | succ s ih =>
        rw [hrec_eq s ih.1 ih.2]
        exact hinv_box (y s) ih.1 ih.2 s (csvrgRoundSample ω 3 s)
    exact fun t ↦ ⟨(hbounds t).1, (hbounds t).2, hrec_eq t (hbounds t).1 (hbounds t).2⟩
  refine ⟨fun t ↦ ⟨(hstep_mod t).1, (hstep_mod t).2.1⟩, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rw [csvrgRoundEst_def, hprev3, hx2, htg3]
    have hu : csvrgRoundSample ω 3 t < 2 :=
      csvrgRoundSample_lt_sub_one ω (by omega) le_rfl ht
    rw [hest_val _ _ hu, hpref3]
    apply ext_fin1
    simp only [PiLp.sub_apply, vec1_apply, y]
    ring
  · induction s with
    | zero =>
      have hy0 : y 0 = 0 := by dsimp only [y]; rw [hiter_eq 0, fumTraj_zero, PiLp.zero_apply]
      rw [hy0, Finset.range_zero, Finset.sum_empty]
      ring
    | succ r ihr =>
      have hr_lt : r < T 3 := Nat.lt_of_succ_le hs
      have hu_lt : csvrgRoundSample ω 3 r < 2 :=
        csvrgRoundSample_lt_sub_one ω (by omega) le_rfl hr_lt
      have hrec := (hstep_mod r).2.2
      rw [Nat.mod_eq_of_lt hu_lt] at hrec
      have hstep_poly :
          p5Poly (r + 1) * (y (r + 1) - 4 / 15) =
            p5Poly r * (y r - 4 / 15) -
              q4Poly r * sigmaSign (csvrgRoundSample ω 3 r) * y r := by
        have hden_pos : (0 : ℝ) < (r : ℝ) + 288 := by positivity
        rw [p5Poly_succ, p5Poly_eq_mul_q4Poly, hrec]
        field_simp [hden_pos.ne']
        ring
      rw [hstep_poly, ihr (by omega), Finset.sum_range_succ]
      ring

private lemma erratum3_iter_indep {ε α : ℝ} (T : ℕ → ℕ) {s r : ℕ} (hsr : s ≤ r)
    (hr : r < T 3) (ω : CsvrgSampleSpace 3 T) (u : Fin 2) :
    let g := fun j : Fin 3 ↦ gradient (erratum3Comp j)
    csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 s
        (Function.update ω 2 (Function.update (ω 2) ⟨r, hr⟩ u)) =
      csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 s ω :=
  csvrgRoundIter_update_of_le (unitHypercube 1) _ 4 8 8 ε α T 0 ω 2 ⟨r, hr⟩ u (Or.inr ⟨rfl, hsr⟩)

private lemma erratum3_orthogonality {ε α : ℝ} (T : ℕ → ℕ) :
    let P := csvrgMeasure 3 T
    let g := fun j : Fin 3 ↦ gradient (erratum3Comp j)
    let y : ℕ → CsvrgSampleSpace 3 T → ℝ :=
      fun t ω ↦ csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 t ω 0
    let ξ : ℕ → CsvrgSampleSpace 3 T → ℝ :=
      fun r ω ↦ sigmaSign (csvrgRoundSample ω 3 r) * y r ω
    (∀ r < T 3, ∫ ω, ξ r ω ∂P = 0) ∧
      (∀ r₁ < T 3, ∀ r₂ < T 3, r₁ ≠ r₂ → ∫ ω, ξ r₁ ω * ξ r₂ ω ∂P = 0) := by
  intro P g y ξ
  have hmean0 : ∀ r (hr : r < T 3) (ψ : CsvrgSampleSpace 3 T → ℝ),
      (∀ ω (u : Fin 2),
        ψ (Function.update ω 2 (Function.update (ω 2) ⟨r, hr⟩ u)) = ψ ω) →
      ∫ ω, ψ ω * sigmaSign (csvrgRoundSample ω 3 r) ∂P = 0 := by
    intro r hr ψ hψ
    have hrew : ∀ ω : CsvrgSampleSpace 3 T,
        ψ ω * sigmaSign (csvrgRoundSample ω 3 r) =
          ψ ω * sigmaSign (ω (2 : Fin 3) ⟨r, hr⟩).1 := fun ω ↦ by
      rw [csvrgRoundSample_of_lt ω (by omega) le_rfl hr]; rfl
    simp_rw [hrew]
    have hind := integral_csvrgMeasure_indep_coord (2 : Fin 3) ⟨r, hr⟩ ψ hψ
      (fun (v : ℝ) (u : Fin (max 1 ((2 : Fin 3).1))) ↦ v * sigmaSign u.1)
    rw [hind]
    have hzero : ∀ v : ℝ,
        ((max 1 ((2 : Fin 3).1) : ℝ))⁻¹ *
          ∑ u : Fin (max 1 ((2 : Fin 3).1)), v * sigmaSign u.1 = 0 := by
      intro v
      rw [← Finset.mul_sum]
      have hsum0 : (∑ u : Fin (max 1 ((2 : Fin 3).1)), sigmaSign u.1) = 0 := sum_fin2_sigmaSign
      rw [hsum0, mul_zero, mul_zero]
    simp_rw [hzero]
    exact integral_zero _ _
  have hpair_lt : ∀ r₁ r₂, r₁ < r₂ → r₂ < T 3 → ∫ ω, ξ r₁ ω * ξ r₂ ω ∂P = 0 := by
    intro r₁ r₂ hlt hr₂
    have hr₁ : r₁ < T 3 := hlt.trans hr₂
    have h := hmean0 r₂ hr₂ (fun ω ↦ ξ r₁ ω * y r₂ ω) fun ω u ↦ by
      dsimp only [ξ, y]
      have hiter1 := erratum3_iter_indep (ε := ε) (α := α) T hlt.le hr₂ ω u
      have hiter2 := erratum3_iter_indep (ε := ε) (α := α) T le_rfl hr₂ ω u
      have hsample1 :
          csvrgRoundSample (Function.update ω 2 (Function.update (ω 2) ⟨r₂, hr₂⟩ u)) 3 r₁ =
            csvrgRoundSample ω 3 r₁ := by
        rw [csvrgRoundSample_of_lt _ (by omega) le_rfl hr₁,
          csvrgRoundSample_of_lt _ (by omega) le_rfl hr₁]
        have hne_fin : (⟨r₁, hr₁⟩ : Fin (T 3)) ≠ ⟨r₂, hr₂⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv; omega
        change (Function.update ω 2 (Function.update (ω 2) ⟨r₂, hr₂⟩ u) 2 ⟨r₁, hr₁⟩).1 = _
        rw [Function.update_self, Function.update_of_ne hne_fin]
        rfl
      rw [hsample1, hiter1, hiter2]
    have hrew : ∀ ω, ξ r₁ ω * ξ r₂ ω = (ξ r₁ ω * y r₂ ω) * sigmaSign (csvrgRoundSample ω 3 r₂) :=
      fun ω ↦ by dsimp only [ξ]; ring
    simp_rw [hrew]
    exact h
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
  · have h := hmean0 r hr (fun ω ↦ y r ω) fun ω u ↦
      congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (erratum3_iter_indep (ε := ε) (α := α) T le_rfl hr ω u)
    have hcomm : ∀ ω, ξ r ω = y r ω * sigmaSign (csvrgRoundSample ω 3 r) :=
      fun _ ↦ mul_comm _ _
    simp_rw [hcomm]
    exact h
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair_lt r₁ r₂ hlt hr₂
    · have hcomm : ∀ ω, ξ r₁ ω * ξ r₂ ω = ξ r₂ ω * ξ r₁ ω := fun _ ↦ mul_comm _ _
      simp_rw [hcomm]
      exact hpair_lt r₂ r₁ hgt hr₁

private lemma integral_sum_finite {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Finset ι) (F : ι → Ω → ℝ) :
    ∫ ω, (∑ i ∈ S, F i ω) ∂μ = ∑ i ∈ S, ∫ ω, F i ω ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_sum_sq_orthog {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℕ) (c : ℝ) (φ : ℕ → Ω → ℝ)
    (hmean : ∀ r < s, ∫ ω, φ r ω ∂P = 0)
    (horth : ∀ r₁ < s, ∀ r₂ < s, r₁ ≠ r₂ → ∫ ω, φ r₁ ω * φ r₂ ω ∂P = 0) :
    ∫ ω, (c - ∑ r ∈ Finset.range s, φ r ω) ^ 2 ∂P =
      c ^ 2 + ∑ r ∈ Finset.range s, ∫ ω, (φ r ω) ^ 2 ∂P := by
  induction s with
  | zero =>
    simp [integral_const, probReal_univ]
  | succ k ih =>
    have hsplit : ∀ ω,
        (c - ∑ r ∈ Finset.range (k + 1), φ r ω) ^ 2 =
          (c - ∑ r ∈ Finset.range k, φ r ω) ^ 2 -
            2 * ((c - ∑ r ∈ Finset.range k, φ r ω) * φ k ω) + (φ k ω) ^ 2 := fun ω ↦ by
      rw [Finset.sum_range_succ]; ring
    simp_rw [hsplit]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      ih (fun r hr ↦ hmean r (Nat.lt_succ_of_lt hr))
        (fun r₁ hr₁ r₂ hr₂ hne ↦ horth r₁ (Nat.lt_succ_of_lt hr₁) r₂ (Nat.lt_succ_of_lt hr₂) hne)]
    have hcross : ∫ ω, (c - ∑ r ∈ Finset.range k, φ r ω) * φ k ω ∂P = 0 := by
      have hexp : ∀ ω,
          (c - ∑ r ∈ Finset.range k, φ r ω) * φ k ω =
            c * φ k ω - ∑ r ∈ Finset.range k, φ r ω * φ k ω := fun ω ↦ by
        rw [sub_mul, Finset.sum_mul]
      simp_rw [hexp]
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
        hmean k (Nat.lt_succ_self k), mul_zero, integral_sum_finite P _ _]
      have hsum0 : ∑ r ∈ Finset.range k, ∫ ω, φ r ω * φ k ω ∂P = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr_lt : r < k := Finset.mem_range.mp hr
          exact horth r (Nat.lt_succ_of_lt hr_lt) k (Nat.lt_succ_self k) hr_lt.ne
      rw [hsum0, sub_zero]
    rw [hcross, mul_zero, sub_zero, Finset.sum_range_succ, add_assoc]

private lemma erratum3_mean_y_gt_quarter {ε α : ℝ} (hα_pos : 0 < α) (hα_lt : 3 * α < 1)
    (T : ℕ → ℕ) {r : ℕ} (hr_lo : 10000 ≤ r) (hr_lt : r < T 3) :
    let P := csvrgMeasure 3 T
    let g := fun j : Fin 3 ↦ gradient (erratum3Comp j)
    (1 / 16 : ℝ) < ∫ ω, (csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 r ω 0) ^ 2 ∂P := by
  intro P g
  obtain ⟨hmean_ξ, _⟩ := erratum3_orthogonality (ε := ε) (α := α) T
  let y : ℕ → CsvrgSampleSpace 3 T → ℝ :=
    fun s ω ↦ csvrgRoundIter (unitHypercube 1) g 4 8 8 ε α T 0 3 s ω 0
  let φ : ℕ → CsvrgSampleSpace 3 T → ℝ :=
    fun k ω ↦ q4Poly k * (sigmaSign (csvrgRoundSample ω 3 k) * y k ω)
  have hφ_mean : ∀ k < r, ∫ ω, φ k ω ∂P = 0 := fun k hk ↦ by
    dsimp only [φ]
    rw [integral_const_mul, hmean_ξ k (hk.trans hr_lt), mul_zero]
  have htele : ∀ ω,
      p5Poly r * (y r ω - 4 / 15) = p5Poly 0 * (-4 / 15) - ∑ k ∈ Finset.range r, φ k ω :=
    fun ω ↦ by
      have h := (erratum3_stage3_traj (ε := ε) hα_pos hα_lt T ω).2.2 r hr_lt.le
      simpa only [y, φ, mul_assoc] using h
  have hp5_pos := p5Poly_pos r
  have hmean_yr : ∫ ω, y r ω ∂P = (4 / 15 : ℝ) * (1 - p5Poly 0 / p5Poly r) := by
    have hint := congrArg (fun F : CsvrgSampleSpace 3 T → ℝ ↦ ∫ ω, F ω ∂P) (funext htele)
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
      integral_sub (integrable_const _) Integrable.of_finite, integral_sum_finite P _ _,
      Finset.sum_eq_zero (fun k hk ↦ hφ_mean k (Finset.mem_range.mp hk)), sub_zero,
      integral_const, integral_const, probReal_univ, one_smul, one_smul] at hint
    have hint' : (∫ ω, y r ω ∂P - 4 / 15) * p5Poly r = p5Poly 0 * (-4 / 15) := by
      rw [mul_comm]
      exact hint
    have hdiv : ∫ ω, y r ω ∂P - 4 / 15 = p5Poly 0 * (-4 / 15) / p5Poly r :=
      (eq_div_iff hp5_pos.ne').mpr hint'
    linarith [show p5Poly 0 * (-4 / 15) / p5Poly r = -(4 / 15 : ℝ) * (p5Poly 0 / p5Poly r) by ring]
  have hp5_mono : p5Poly 10000 ≤ p5Poly r := by
    dsimp only [p5Poly]
    have hrc : (10000 : ℝ) ≤ r := Nat.cast_le.mpr hr_lo
    gcongr
  have hratio_lt : p5Poly 0 / p5Poly r < 1 / 16 := by
    have hle : p5Poly 0 / p5Poly r ≤ p5Poly 0 / p5Poly 10000 :=
      div_le_div_of_nonneg_left (p5Poly_pos 0).le (p5Poly_pos 10000) hp5_mono
    refine hle.trans_lt ?_
    dsimp only [p5Poly]; norm_num
  have hyr_gt : (1 / 4 : ℝ) < ∫ ω, y r ω ∂P := by
    rw [hmean_yr]; linarith
  let μy := ∫ ω, y r ω ∂P
  have hcauchy : μy ^ 2 ≤ ∫ ω, (y r ω) ^ 2 ∂P := by
    have hnn : 0 ≤ ∫ ω, (y r ω - μy) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (y r ω - μy) ^ 2 = (y r ω) ^ 2 - 2 * μy * y r ω + μy ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hnn
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hnn
    dsimp only [μy] at hnn ⊢
    nlinarith
  nlinarith

private lemma erratum3_bounded_variance_parametric {ε α : ℝ}
    (hα_pos : 0 < α) (hα_hi : α ≤ 1 / (10 : ℝ) ^ 6) (T : ℕ → ℕ) (ht_lt : 10000 < T 3) :
    let D := unitHypercube 1
    let f := erratum3Comp
    let P := csvrgMeasure 3 T
    let g := fun j : Fin 3 ↦ gradient (f j)
    let t : ℕ := 10000
    8 * (8 : ℝ) ^ 2 *
        (∫ ω, ‖csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω - prefixMinimizer D f 3‖ ^ 2 ∂P) +
      64 * ((8 : ℝ) ^ 2 * 8 ^ 2 / 4 ^ 2) * α ^ 2 +
      16 * (8 : ℝ) ^ 2 *
        (∫ ω, ‖prefixMinimizer D f (csvrgFumPrev α 3) -
            csvrgOutput D g 4 8 8 ε α T 0 (csvrgFumPrev α 3) ω‖ ^ 2 ∂P) <
      ∫ ω, ‖csvrgRoundEst D g 4 8 8 ε α T 0 3 t ω -
          prefixGrad f 3 (csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω)‖ ^ 2 ∂P := by
  intro D f P g t
  have hα_lt : 3 * α < 1 := by linarith
  obtain ⟨_, hmin2, hmin3, _⟩ := erratum3_prefix_minimizers
  obtain ⟨hmean_ξ, horth_ξ⟩ := erratum3_orthogonality (ε := ε) (α := α) T
  let y : ℕ → CsvrgSampleSpace 3 T → ℝ :=
    fun s ω ↦ csvrgRoundIter D g 4 8 8 ε α T 0 3 s ω 0
  let φ : ℕ → CsvrgSampleSpace 3 T → ℝ :=
    fun r ω ↦ q4Poly r * (sigmaSign (csvrgRoundSample ω 3 r) * y r ω)
  have hφ_mean : ∀ r < t, ∫ ω, φ r ω ∂P = 0 := fun r hr ↦ by
    dsimp only [φ]; rw [integral_const_mul, hmean_ξ r (hr.trans ht_lt), mul_zero]
  have hφ_orth : ∀ r₁ < t, ∀ r₂ < t, r₁ ≠ r₂ → ∫ ω, φ r₁ ω * φ r₂ ω ∂P = 0 := by
    intro r₁ hr₁ r₂ hr₂ hne
    have hrew : ∀ ω, φ r₁ ω * φ r₂ ω =
        (q4Poly r₁ * q4Poly r₂) *
          ((sigmaSign (csvrgRoundSample ω 3 r₁) * y r₁ ω) *
            (sigmaSign (csvrgRoundSample ω 3 r₂) * y r₂ ω)) := fun _ ↦ by dsimp only [φ]; ring
    simp_rw [hrew]
    rw [integral_const_mul, horth_ξ r₁ (hr₁.trans ht_lt) r₂ (hr₂.trans ht_lt) hne, mul_zero]
  have htele_t : ∀ ω,
      p5Poly t * (y t ω - 4 / 15) = p5Poly 0 * (-4 / 15) - ∑ r ∈ Finset.range t, φ r ω :=
    fun ω ↦ by
      have h := (erratum3_stage3_traj (ε := ε) hα_pos hα_lt T ω).2.2 t ht_lt.le
      simpa only [y, φ, mul_assoc] using h
  have hlhs_gt : (1 / 16 : ℝ) <
      ∫ ω, ‖csvrgRoundEst D g 4 8 8 ε α T 0 3 t ω -
          prefixGrad f 3 (csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω)‖ ^ 2 ∂P := by
    have hest_norm : ∀ ω,
        ‖csvrgRoundEst D g 4 8 8 ε α T 0 3 t ω -
            prefixGrad f 3 (csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω)‖ ^ 2 = (y t ω) ^ 2 := by
      intro ω
      rw [(erratum3_stage3_traj (ε := ε) hα_pos hα_lt T ω).2.1 t ht_lt, norm_fin1, vec1_apply,
        sq_abs, mul_pow, sigmaSign_sq, one_mul]
    simp_rw [hest_norm]
    exact erratum3_mean_y_gt_quarter hα_pos hα_lt T le_rfl ht_lt
  have hdist_t :
      ∫ ω, ‖csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω - prefixMinimizer D f 3‖ ^ 2 ∂P ≤
        1 / 50000 := by
    have hnorm_eq : ∀ ω,
        ‖csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω - prefixMinimizer D f 3‖ ^ 2 =
          (y t ω - 4 / 15) ^ 2 := fun ω ↦ by
      rw [hmin3, norm_fin1, PiLp.sub_apply, vec1_apply, sq_abs]
    simp_rw [hnorm_eq]
    have hmul_sq :
        p5Poly t ^ 2 * ∫ ω, (y t ω - 4 / 15) ^ 2 ∂P =
          (p5Poly 0 * (-4 / 15)) ^ 2 + ∑ r ∈ Finset.range t, ∫ ω, (φ r ω) ^ 2 ∂P := by
      rw [← integral_const_mul]
      have hpt : ∀ ω, p5Poly t ^ 2 * (y t ω - 4 / 15) ^ 2 =
          (p5Poly 0 * (-4 / 15) - ∑ r ∈ Finset.range t, φ r ω) ^ 2 := fun ω ↦ by
        rw [← mul_pow, htele_t ω]
      simp_rw [hpt]
      exact integral_sum_sq_orthog P t _ φ hφ_mean hφ_orth
    have hsum_phi_le :
        ∑ r ∈ Finset.range t, ∫ ω, (φ r ω) ^ 2 ∂P ≤ (t : ℝ) * (q4Poly t ^ 2 * (1 / 9)) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ q4Poly t ^ 2 * (1 / 9)) fun r hr ↦ ?_).trans_eq ?_
      · have hr_lt : r < t := Finset.mem_range.mp hr
        have hq_le : q4Poly r ≤ q4Poly t := by
          dsimp only [q4Poly]
          have hr_cast : (r : ℝ) ≤ t := Nat.cast_le.mpr hr_lt.le
          gcongr
        have hy_le : ∀ ω, (y r ω) ^ 2 ≤ 1 / 9 := fun ω ↦ by
          obtain ⟨h0, h13⟩ := (erratum3_stage3_traj (ε := ε) hα_pos hα_lt T ω).1 r
          nlinarith
        have hpt : ∀ ω, (φ r ω) ^ 2 ≤ q4Poly t ^ 2 * (1 / 9) := fun ω ↦ by
          dsimp only [φ]
          rw [mul_pow, mul_pow, sigmaSign_sq, one_mul]
          exact mul_le_mul (pow_le_pow_left₀ (q4Poly_pos r).le hq_le 2) (hy_le ω)
            (sq_nonneg _) (by positivity)
        exact (integral_mono Integrable.of_finite (integrable_const _) hpt).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp5_sq_pos : 0 < p5Poly t ^ 2 := sq_pos_of_pos (p5Poly_pos t)
    have hnum_le : p5Poly t ^ 2 * ∫ ω, (y t ω - 4 / 15) ^ 2 ∂P ≤
        (p5Poly 0 * (-4 / 15)) ^ 2 + (t : ℝ) * (q4Poly t ^ 2 * (1 / 9)) := by linarith
    refine le_of_mul_le_mul_left (hnum_le.trans ?_) hp5_sq_pos
    dsimp only [t, p5Poly, q4Poly]
    norm_num
  have hprev_zero_term :
      ∫ ω, ‖prefixMinimizer D f (csvrgFumPrev α 3) -
          csvrgOutput D g 4 8 8 ε α T 0 (csvrgFumPrev α 3) ω‖ ^ 2 ∂P = 0 := by
    have hpt0 : ∀ ω,
        ‖prefixMinimizer D f (csvrgFumPrev α 3) -
            csvrgOutput D g 4 8 8 ε α T 0 (csvrgFumPrev α 3) ω‖ ^ 2 = 0 := fun ω ↦ by
      obtain ⟨_, hx2, hprev3, _⟩ := erratum3_stages_one_two_zero (ε := ε) hα_pos hα_lt T ω
      rw [hprev3, hmin2, hx2, sub_self, norm_zero, zero_pow two_ne_zero]
    simp_rw [hpt0]
    exact integral_zero _ _
  rw [hprev_zero_term, mul_zero, add_zero]
  have hα_sq_le : α ^ 2 ≤ 1 / (10 : ℝ) ^ 12 := by nlinarith
  have hrhs_lt :
      8 * (8 : ℝ) ^ 2 *
          (∫ ω, ‖csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω - prefixMinimizer D f 3‖ ^ 2 ∂P) +
        64 * ((8 : ℝ) ^ 2 * 8 ^ 2 / 4 ^ 2) * α ^ 2 < 1 / 16 := by
    linarith
  exact hrhs_lt.trans hlhs_gt

/-- **Erratum 3a counterexample** (`sections_updated/Algorithm.tex`,
and `appendix_updated/Variance.tex`, line 28): on `unitHypercube 1` with `n = 3`,
`IsContinualComponent (unitHypercube 1) 4 8 8 (erratum3Comp j)`, `x₀ = 0`, `ε = 10 ^ (-30)`,
`α = csvrgAlpha 4 8 8 ε`, and `T = csvrgStepsPaper 4 8 8 ε`, at Stage `i = 3`
(`csvrgFumPrev α 3 = 2`, `α * 3 < 1`) and inner round `t = 10000 < T 3`, the variance bound of
Lemma `\label{l:bounded_variance}` is strictly violated. -/
theorem erratum_bounded_variance_early_stage_counterexample :
    let D := unitHypercube 1
    let f := erratum3Comp
    let ε : ℝ := 1 / (10 : ℝ) ^ 30
    let α := csvrgAlpha 4 8 8 ε
    let T := csvrgStepsPaper 4 8 8 ε
    let P := csvrgMeasure 3 T
    let g := fun j : Fin 3 ↦ gradient (f j)
    let t : ℕ := 10000
    IsCompact D ∧ Convex ℝ D ∧ D.Nontrivial ∧
      (∀ j : Fin 3, IsContinualComponent D 4 8 8 (f j)) ∧
      t < T 3 ∧
      8 * (8 : ℝ) ^ 2 *
          (∫ ω, ‖csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω - prefixMinimizer D f 3‖ ^ 2 ∂P) +
        64 * ((8 : ℝ) ^ 2 * 8 ^ 2 / 4 ^ 2) * α ^ 2 +
        16 * (8 : ℝ) ^ 2 *
          (∫ ω, ‖prefixMinimizer D f (csvrgFumPrev α 3) -
              csvrgOutput D g 4 8 8 ε α T 0 (csvrgFumPrev α 3) ω‖ ^ 2 ∂P) <
        ∫ ω, ‖csvrgRoundEst D g 4 8 8 ε α T 0 3 t ω -
            prefixGrad f 3 (csvrgRoundIter D g 4 8 8 ε α T 0 3 t ω)‖ ^ 2 ∂P := by
  intro D f ε α T P g t
  obtain ⟨hα_val, hT3_val⟩ := erratum3_fractional_params
  have hα_pos : 0 < α := by rw [show α = 1 / (8 * (10 : ℝ) ^ 11) from hα_val]; positivity
  have hα_hi : α ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [show α = 1 / (8 * (10 : ℝ) ^ 11) from hα_val]; norm_num
  have ht_lt : t < T 3 := by
    rw [show T 3 = 384 * 10 ^ 16 + 36 * 10 ^ 10 + 3456 from hT3_val]; dsimp only [t]; omega
  exact ⟨isCompact_unitHypercube 1, convex_unitHypercube 1, nontrivial_unitHypercube zero_lt_one,
    isContinualComponent_erratum3Comp, ht_lt,
    erratum3_bounded_variance_parametric hα_pos hα_hi T ht_lt⟩

private lemma double_sum_range_swap (N : ℕ) (A : ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (s + 1), A s r) =
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.Ico r N, A s r := by
  induction N with
  | zero => simp
  | succ m ihm =>
    have hIco : Finset.Ico m (m + 1) = {m} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [Finset.sum_range_succ, ihm, Finset.sum_range_succ (f := fun r ↦ A m r),
      Finset.sum_range_succ (f := fun r ↦ ∑ s ∈ Finset.Ico r (m + 1), A s r),
      hIco, Finset.sum_singleton, ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact (Finset.sum_Ico_succ_top (Finset.mem_range.mp hr).le (fun s ↦ A s r)).symm

private lemma erratum3_accuracy_parametric {ε α : ℝ}
    (hα_pos : 0 < α) (hα_lt : 3 * α < 1) (T : ℕ → ℕ)
    (hT_lo : 100000 ≤ T 3) (hε_lt : ε < 1 / ((2 : ℝ) ^ 29 * (T 3 : ℝ))) :
    let D := unitHypercube 1
    let f := erratum3Comp
    let P := csvrgMeasure 3 T
    let g := fun j : Fin 3 ↦ gradient (f j)
    ε < (∫ ω, prefixObj f 3 (csvrgOutput D g 4 8 8 ε α T 0 3 ω) ∂P) -
      prefixObj f 3 (prefixMinimizer D f 3) := by
  intro D f P g
  obtain ⟨_, _, hmin3, hquad3⟩ := erratum3_prefix_minimizers
  obtain ⟨hmean_ξ, horth_ξ⟩ := erratum3_orthogonality (ε := ε) (α := α) T
  let y : ℕ → CsvrgSampleSpace 3 T → ℝ :=
    fun s ω ↦ csvrgRoundIter D g 4 8 8 ε α T 0 3 s ω 0
  let Z : ℝ := (T 3 : ℝ) * ((T 3 : ℝ) - 1) / 2 + (T 3 : ℝ) * (72 * 8 ^ 2 / 4 ^ 2 - 1)
  have hT3_real : (100000 : ℝ) ≤ T 3 := Nat.cast_le.mpr hT_lo
  have hT3_pos : (0 : ℝ) < T 3 := by linarith
  have hZ_pos : 0 < Z := by dsimp only [Z]; nlinarith
  have hZ_le_sq : Z ≤ (T 3 : ℝ) ^ 2 := by dsimp only [Z]; nlinarith
  have hZ_eq_sum : ∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) = Z := by
    have hsum := sum_fumWeight_eq (L := 8) (μ := 4) (T 3)
    rw [fumWeightSum_def, fumBeta_def] at hsum
    convert hsum using 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [fumWeight_def, fumBeta_def]; norm_num; ring
  let C : ℕ → ℝ := fun r ↦
    Z⁻¹ * (q4Poly r * ∑ s ∈ Finset.Ico r (T 3), ((s : ℝ) + 287) / p5Poly (s + 1))
  let D0 : ℝ :=
    Z⁻¹ * ∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) * (p5Poly 0 * (-4 / 15) / p5Poly (s + 1))
  let ψ : ℕ → CsvrgSampleSpace 3 T → ℝ :=
    fun r ω ↦ C r * (sigmaSign (csvrgRoundSample ω 3 r) * y r ω)
  have hψ_mean : ∀ r < T 3, ∫ ω, ψ r ω ∂P = 0 := fun r hr ↦ by
    dsimp only [ψ]; rw [integral_const_mul, hmean_ξ r hr, mul_zero]
  have hψ_orth : ∀ r₁ < T 3, ∀ r₂ < T 3, r₁ ≠ r₂ → ∫ ω, ψ r₁ ω * ψ r₂ ω ∂P = 0 := by
    intro r₁ hr₁ r₂ hr₂ hne
    have hrew : ∀ ω, ψ r₁ ω * ψ r₂ ω =
        (C r₁ * C r₂) *
          ((sigmaSign (csvrgRoundSample ω 3 r₁) * y r₁ ω) *
            (sigmaSign (csvrgRoundSample ω 3 r₂) * y r₂ ω)) := fun _ ↦ by dsimp only [ψ]; ring
    simp_rw [hrew]
    rw [integral_const_mul, horth_ξ r₁ hr₁ r₂ hr₂ hne, mul_zero]
  have hxHat3_decomp : ∀ ω,
      csvrgOutput D g 4 8 8 ε α T 0 3 ω 0 - 4 / 15 = D0 - ∑ r ∈ Finset.range (T 3), ψ r ω := by
    intro ω
    obtain ⟨_, hx2, hprev3, htg3⟩ := erratum3_stages_one_two_zero (ε := ε) hα_pos hα_lt T ω
    have hout3 :
        csvrgOutput D g 4 8 8 ε α T 0 3 ω =
          fumOutput D g 4 8 3 (T 3) 0 0 0 (csvrgRoundSample ω 3) := by
      rw [csvrgOutput_of_two_le _ _ _ _ _ _ _ _ _ (by omega : 2 ≤ 3) le_rfl ω, hprev3, hx2, htg3]
    rw [hout3, fumOutput_def]
    dsimp only
    have hnot : ¬(T 3 = 0 ∨ Z ≤ 0) := by push Not; exact ⟨by omega, hZ_pos⟩
    have hbeta : (72 * (8 : ℝ) ^ 2 / 4 ^ 2 : ℝ) = 288 := by norm_num
    change (if T 3 = 0 ∨ Z ≤ 0 then (0 : EuclideanSpace ℝ (Fin 1))
      else Z⁻¹ • ∑ s ∈ Finset.range (T 3),
        ((s : ℝ) + (72 * (8 : ℝ) ^ 2 / 4 ^ 2) - 1) •
          fumTraj D g 4 8 3 0 0 0 (csvrgRoundSample ω 3) (s + 1)) 0 - 4 / 15 = _
    rw [ite_eq_right hnot, PiLp.smul_apply, smul_eq_mul, apply_finset_sum_fin1]
    have hcoord_sum :
        (∑ s ∈ Finset.range (T 3),
            (((s : ℝ) + (72 * (8 : ℝ) ^ 2 / 4 ^ 2) - 1) •
              fumTraj D g 4 8 3 0 0 0 (csvrgRoundSample ω 3) (s + 1)) 0) =
          ∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) * y (s + 1) ω := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, hbeta]
      have hiter_s : fumTraj D g 4 8 3 0 0 0 (csvrgRoundSample ω 3) (s + 1) 0 = y (s + 1) ω := by
        dsimp only [y]; rw [csvrgRoundIter_def, hprev3, hx2, htg3]
      rw [hiter_s]; ring
    rw [hcoord_sum]
    have hshift :
        Z⁻¹ * (∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) * y (s + 1) ω) - 4 / 15 =
          Z⁻¹ * ∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) * (y (s + 1) ω - 4 / 15) := by
      have h1 : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ_pos.ne'
      calc Z⁻¹ * (∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) * y (s + 1) ω) - 4 / 15
          = Z⁻¹ * (∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) * y (s + 1) ω) -
              Z⁻¹ * (∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287)) * (4 / 15) := by
            rw [hZ_eq_sum, h1, one_mul]
        _ = Z⁻¹ * ∑ s ∈ Finset.range (T 3), ((s : ℝ) + 287) * (y (s + 1) ω - 4 / 15) := by
            simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hshift]
    have hterm_s : ∀ s ∈ Finset.range (T 3),
        ((s : ℝ) + 287) * (y (s + 1) ω - 4 / 15) =
          ((s : ℝ) + 287) * (p5Poly 0 * (-4 / 15) / p5Poly (s + 1)) -
            ∑ r ∈ Finset.range (s + 1),
              (((s : ℝ) + 287) / p5Poly (s + 1)) *
                (q4Poly r * (sigmaSign (csvrgRoundSample ω 3 r) * y r ω)) := by
      intro s hs
      have hs_lt : s < T 3 := Finset.mem_range.mp hs
      have htele := (erratum3_stage3_traj (ε := ε) hα_pos hα_lt T ω).2.2 (s + 1) hs_lt
      have hp_pos := p5Poly_pos (s + 1)
      have htele' :
          (y (s + 1) ω - 4 / 15) * p5Poly (s + 1) =
            p5Poly 0 * (-4 / 15) -
              ∑ r ∈ Finset.range (s + 1),
                q4Poly r * sigmaSign (csvrgRoundSample ω 3 r) * y r ω := by
        rw [mul_comm]
        exact htele
      have hdiv := (eq_div_iff hp_pos.ne').mpr htele'
      rw [hdiv, sub_div, mul_sub, Finset.sum_div, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [y]; ring
    rw [Finset.sum_congr rfl hterm_s, Finset.sum_sub_distrib, mul_sub]
    dsimp only [D0]
    congr 1
    rw [double_sum_range_swap (T 3), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    dsimp only [ψ, C]
    ring
  have hsubopt_eq :
      (∫ ω, prefixObj f 3 (csvrgOutput D g 4 8 8 ε α T 0 3 ω) ∂P) -
          prefixObj f 3 (prefixMinimizer D f 3) =
        (5 / 2 : ℝ) * (D0 ^ 2 + ∑ r ∈ Finset.range (T 3), ∫ ω, (ψ r ω) ^ 2 ∂P) := by
    have hconst : ∫ _ω : CsvrgSampleSpace 3 T, prefixObj f 3 (prefixMinimizer D f 3) ∂P =
        prefixObj f 3 (prefixMinimizer D f 3) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst, ← integral_sub Integrable.of_finite (integrable_const _), hmin3]
    dsimp only [f]
    simp_rw [hquad3, hxHat3_decomp]
    rw [integral_const_mul, integral_sum_sq_orthog P (T 3) D0 ψ hψ_mean hψ_orth]
  rw [hsubopt_eq]
  have hsub_range : Finset.Ico (T 3 / 4) (T 3 / 2) ⊆ Finset.range (T 3) := by
    intro r hr
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (by omega))
  have hC_lb : ∀ r ∈ Finset.Ico (T 3 / 4) (T 3 / 2), 1 / (4096 * (T 3 : ℝ)) ≤ C r := by
    intro r hr
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp hr
    have hq_lb : ((T 3 : ℝ) / 5) ^ 4 ≤ q4Poly r := by
      dsimp only [q4Poly]
      have hr_real : (T 3 : ℝ) / 5 ≤ (r : ℝ) + 284 := by
        have hnat : T 3 ≤ 5 * (r + 284) := by omega
        have hcast : (T 3 : ℝ) ≤ 5 * ((r : ℝ) + 284) := by exact_mod_cast hnat
        linarith
      calc ((T 3 : ℝ) / 5) ^ 4
          = ((T 3 : ℝ) / 5) * ((T 3 : ℝ) / 5) * ((T 3 : ℝ) / 5) * ((T 3 : ℝ) / 5) := by ring
        _ ≤ ((r : ℝ) + 284) * ((r : ℝ) + 285) * ((r : ℝ) + 286) * ((r : ℝ) + 287) := by
            gcongr <;> linarith
    have hIco_sub : Finset.Ico r (3 * (T 3 / 4)) ⊆ Finset.Ico r (T 3) :=
      Finset.Ico_subset_Ico_right (by omega)
    have hterm_lb : ∀ s ∈ Finset.Ico r (3 * (T 3 / 4)),
        1 / (T 3 : ℝ) ^ 4 ≤ ((s : ℝ) + 287) / p5Poly (s + 1) := by
      intro s hs
      have hs_hi : s < 3 * (T 3 / 4) := (Finset.mem_Ico.mp hs).2
      have hp_eq : ((s : ℝ) + 287) / p5Poly (s + 1) =
          1 / (((s : ℝ) + 284) * ((s : ℝ) + 285) * ((s : ℝ) + 286) * ((s : ℝ) + 288)) := by
        dsimp only [p5Poly]; push_cast
        have h287_pos : (0 : ℝ) < (s : ℝ) + 287 := by positivity
        field_simp [h287_pos.ne']; ring
      rw [hp_eq]
      have hs288_le : (s : ℝ) + 288 ≤ T 3 := by exact_mod_cast (by omega : s + 288 ≤ T 3)
      have hden_le :
          ((s : ℝ) + 284) * ((s : ℝ) + 285) * ((s : ℝ) + 286) * ((s : ℝ) + 288) ≤
            (T 3 : ℝ) ^ 4 := by
        calc ((s : ℝ) + 284) * ((s : ℝ) + 285) * ((s : ℝ) + 286) * ((s : ℝ) + 288)
            ≤ (T 3 : ℝ) * (T 3 : ℝ) * (T 3 : ℝ) * (T 3 : ℝ) := by gcongr <;> linarith
          _ = (T 3 : ℝ) ^ 4 := by ring
      exact one_div_le_one_div_of_le (by positivity) hden_le
    have hsum_ico_lb :
        ((T 3 : ℝ) / 5) * (1 / (T 3 : ℝ) ^ 4) ≤
          ∑ s ∈ Finset.Ico r (T 3), ((s : ℝ) + 287) / p5Poly (s + 1) := by
      have hcard_ge : (T 3 : ℝ) / 5 ≤ ((Finset.Ico r (3 * (T 3 / 4))).card : ℝ) := by
        rw [Nat.card_Ico]
        have hcast : (T 3 : ℝ) ≤ 5 * ((3 * (T 3 / 4) - r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : T 3 ≤ 5 * (3 * (T 3 / 4) - r))
        linarith
      calc ((T 3 : ℝ) / 5) * (1 / (T 3 : ℝ) ^ 4)
          ≤ ((Finset.Ico r (3 * (T 3 / 4))).card : ℝ) * (1 / (T 3 : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _s ∈ Finset.Ico r (3 * (T 3 / 4)), (1 / (T 3 : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Finset.Ico r (3 * (T 3 / 4)), ((s : ℝ) + 287) / p5Poly (s + 1) :=
            Finset.sum_le_sum hterm_lb
        _ ≤ ∑ s ∈ Finset.Ico r (T 3), ((s : ℝ) + 287) / p5Poly (s + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun s _ _ ↦
              div_nonneg (by positivity) (p5Poly_pos (s + 1)).le
    have hZ_inv_lb : 1 / (T 3 : ℝ) ^ 2 ≤ Z⁻¹ := by rw [one_div]; exact inv_anti₀ hZ_pos hZ_le_sq
    dsimp only [C]
    refine le_trans ?_ (mul_le_mul hZ_inv_lb
      (mul_le_mul hq_lb hsum_ico_lb (by positivity) (q4Poly_pos r).le)
      (by positivity) (by positivity))
    have hsimp :
        (1 / (T 3 : ℝ) ^ 2) *
            (((T 3 : ℝ) / 5) ^ 4 * (((T 3 : ℝ) / 5) * (1 / (T 3 : ℝ) ^ 4))) =
          1 / (3125 * (T 3 : ℝ)) := by field_simp [hT3_pos.ne']; ring
    rw [hsimp]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hterm_psi_lb : ∀ r ∈ Finset.Ico (T 3 / 4) (T 3 / 2),
      (1 / (4096 * (T 3 : ℝ))) ^ 2 * (1 / 16) ≤ ∫ ω, (ψ r ω) ^ 2 ∂P := by
    intro r hr
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp hr
    have hr_10k : 10000 ≤ r := by omega
    have hr_lt : r < T 3 := by omega
    have hy_sq := erratum3_mean_y_gt_quarter (ε := ε) hα_pos hα_lt T hr_10k hr_lt
    have hψ_sq : ∫ ω, (ψ r ω) ^ 2 ∂P = (C r) ^ 2 * ∫ ω, (y r ω) ^ 2 ∂P := by
      have hpt : ∀ ω, (ψ r ω) ^ 2 = (C r) ^ 2 * (y r ω) ^ 2 := fun ω ↦ by
        simp only [ψ, mul_pow, sigmaSign_sq, one_mul]
      simp_rw [hpt]; exact integral_const_mul _ _
    rw [hψ_sq]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hC_lb r hr) 2) hy_sq.le
      (by positivity) (sq_nonneg _)
  have hsum_psi_lb :
      ((T 3 : ℝ) / 5) * ((1 / (4096 * (T 3 : ℝ))) ^ 2 * (1 / 16)) ≤
        ∑ r ∈ Finset.range (T 3), ∫ ω, (ψ r ω) ^ 2 ∂P := by
    have hcard_r : (T 3 : ℝ) / 5 ≤ ((Finset.Ico (T 3 / 4) (T 3 / 2)).card : ℝ) := by
      rw [Nat.card_Ico]
      have hcast : (T 3 : ℝ) ≤ 5 * ((T 3 / 2 - T 3 / 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : T 3 ≤ 5 * (T 3 / 2 - T 3 / 4))
      linarith
    calc ((T 3 : ℝ) / 5) * ((1 / (4096 * (T 3 : ℝ))) ^ 2 * (1 / 16))
        ≤ ((Finset.Ico (T 3 / 4) (T 3 / 2)).card : ℝ) *
            ((1 / (4096 * (T 3 : ℝ))) ^ 2 * (1 / 16)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = ∑ _r ∈ Finset.Ico (T 3 / 4) (T 3 / 2), ((1 / (4096 * (T 3 : ℝ))) ^ 2 * (1 / 16)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.Ico (T 3 / 4) (T 3 / 2), ∫ ω, (ψ r ω) ^ 2 ∂P :=
          Finset.sum_le_sum hterm_psi_lb
      _ ≤ ∑ r ∈ Finset.range (T 3), ∫ ω, (ψ r ω) ^ 2 ∂P :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun r _ _ ↦
            integral_nonneg fun _ ↦ sq_nonneg _
  have hfinal_alg :
      1 / ((2 : ℝ) ^ 29 * (T 3 : ℝ)) =
        (5 / 2 : ℝ) * (((T 3 : ℝ) / 5) * ((1 / (4096 * (T 3 : ℝ))) ^ 2 * (1 / 16))) := by
    field_simp [hT3_pos.ne']; ring
  have hD0_nn : 0 ≤ D0 ^ 2 := sq_nonneg D0
  linarith

/-- **Erratum 3b counterexample** (`sections_updated/Algorithm.tex`): on
`unitHypercube 1` with `n = 3`, `IsContinualComponent (unitHypercube 1) 4 8 8 (erratum3Comp j)`,
`x₀ = 0`, `ε = 10 ^ (-30)`, `α = csvrgAlpha 4 8 8 ε`, and the un-repaired step schedule
`T = csvrgStepsPaper 4 8 8 ε`, Stage `i = 3` strictly violates expected `ε`-optimality. -/
theorem erratum_accuracy_paper_steps_early_stage_counterexample :
    let D := unitHypercube 1
    let f := erratum3Comp
    let ε : ℝ := 1 / (10 : ℝ) ^ 30
    let α := csvrgAlpha 4 8 8 ε
    let T := csvrgStepsPaper 4 8 8 ε
    let P := csvrgMeasure 3 T
    let g := fun j : Fin 3 ↦ gradient (f j)
    IsCompact D ∧ Convex ℝ D ∧ D.Nontrivial ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ D ∧
      (∀ j : Fin 3, IsContinualComponent D 4 8 8 (f j)) ∧
      ε < (∫ ω, prefixObj f 3 (csvrgOutput D g 4 8 8 ε α T 0 3 ω) ∂P) -
        prefixObj f 3 (prefixMinimizer D f 3) := by
  intro D f ε α T P g
  obtain ⟨hα_val, hT3_val⟩ := erratum3_fractional_params
  have hα_pos : 0 < α := by rw [show α = 1 / (8 * (10 : ℝ) ^ 11) from hα_val]; positivity
  have hα_lt : 3 * α < 1 := by rw [show α = 1 / (8 * (10 : ℝ) ^ 11) from hα_val]; norm_num
  have hT_lo : 100000 ≤ T 3 := by
    rw [show T 3 = 384 * 10 ^ 16 + 36 * 10 ^ 10 + 3456 from hT3_val]; omega
  have hε_lt : ε < 1 / ((2 : ℝ) ^ 29 * (T 3 : ℝ)) := by
    rw [show T 3 = 384 * 10 ^ 16 + 36 * 10 ^ 10 + 3456 from hT3_val]
    dsimp only [ε]; push_cast; norm_num
  exact ⟨isCompact_unitHypercube 1, convex_unitHypercube 1, nontrivial_unitHypercube zero_lt_one,
    zero_mem_unitHypercube 1, isContinualComponent_erratum3Comp,
    erratum3_accuracy_parametric hα_pos hα_lt T hT_lo hε_lt⟩

end Erratum3
end Papers.arxiv_2406_04731
