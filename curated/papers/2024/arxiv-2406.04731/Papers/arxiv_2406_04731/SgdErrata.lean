module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_04731.SparseSgd

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Genuine-Carrier `SGD` and `SGD-sparse` Source-Discrepancy Counterexamples (`arXiv:2406.04731v1`)

Provides concrete, compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` satisfying all standing
compactness, convexity, nontriviality, strong-convexity, smoothness, and Lipschitz assumptions
(`IsContinualComponent`) for the Appendix I (`appendix_updated/LowAccuracyRegime.tex`) source
discrepancies documented in Item 5 of `README.md#formalization-notes`:

1. **`erratum_sgd_sampling_prefix_sub_one_counterexample`** (`\label{alg:SGD}` line 12 and
   `\label{t:SGD}`): sampling `j_t` from `{1, …, i - 1}` produces the empty range `∅` at `i = 1`,
   and at `i = 2` omits `f_2` so both uniform and linearly weighted SGD stay at `0` with constant
   suboptimality `1 / 4 > ε`.
2. **`erratum_unifSgd_log_lower_bound_counterexample`** (`\label{alg:SGD}` line 18 and
   `\label{t:SGD}` lines 48–50): even with repaired uniform sampling from `{1, …, i}`, uniform
   iterate averaging with step size `1 / (μ t)` incurs expected suboptimality `≥ log T / T` across
   all `2 ≤ T` on `unitHypercube 1`, refuting log-free `T_i = O(G^2 / (ε μ))` oracle complexity
   without linear iterate weighting (`weightedSgdOutput`).
3. **`erratum_sparseSgd_alpha_missing_eps_counterexample`** (unlabelled theorem, line 53): setting
   `α = 1 / (2 |D| G)` instead of `ε / (2 |D| G)` (`sparseSgdAlpha`) suppresses the Stage-`2`
   trigger on `[-1 / 8, 1 / 8]`, leaving `SGD-sparse` stuck at `0` with suboptimality `1 / 256 > ε`
   for every step budget `T`.

## Main declarations

* `erratum_sgd_sampling_prefix_sub_one_counterexample`
* `erratum_unifSgd_log_lower_bound_counterexample`
* `erratum_sparseSgd_alpha_missing_eps_counterexample`
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

section Helpers

private noncomputable def vec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![r]

private lemma vec1_apply (r : ℝ) : vec1 r 0 = r := rfl

private lemma ext_fin1 {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]; ring

private lemma apply_finset_sum_fin1 {ι : Type*} (S : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin 1)) :
    (∑ s ∈ S, F s) 0 = ∑ s ∈ S, F s 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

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

private lemma ridgeLoss_vec1_apply (a b lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ridgeLoss (vec1 a) b lam x = (a * x 0 - b) ^ 2 + lam * (x 0) ^ 2 := by
  rw [ridgeLoss_def, inner_fin1, norm_fin1, sq_abs]; rfl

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

private lemma log_succ_le_sum_range_inv (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ ∑ t ∈ Finset.range m, (1 / ((t : ℝ) + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hstep : Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div hk2_pos.ne' hk1_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)).trans_eq ?_
      field_simp [hk1_pos.ne']; ring
    linarith

end Helpers

/-! ### Erratum 5a: Prefix-minus-one sampling in Algorithm 3 -/

/-- **Erratum 5a counterexample** (`appendix_updated/LowAccuracyRegime.tex`, `\label{alg:SGD}`
line 12 and `\label{t:SGD}`):
1. At Stage `i = 1`, the written sampling range `{1, …, 1 - 1}` is empty
   (`Finset.Icc 1 (1 - 1) = ∅`).
2. At Stage `i = 2` on `unitHypercube 1` with `f_0(x) = (x 0)^2` and `f_1(x) = (x 0 - 1)^2`
   (`IsContinualComponent (unitHypercube 1) 2 2 4`), starting from `x₀ = 0`, any index sequence
   `jSeq` sampled from `{0}` (`< 2 - 1`) keeps both `unifSgdOutput` and `weightedSgdOutput` equal to
   `0` for every horizon `T : ℕ`, incurring suboptimality `1 / 4 > ε` for every `ε < 1 / 4`. -/
theorem erratum_sgd_sampling_prefix_sub_one_counterexample :
    Finset.Icc 1 (1 - 1) = ∅ ∧
      let D := unitHypercube 1
      let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
        ![ridgeLoss 0 0 1, ridgeLoss (WithLp.toLp 2 ![1]) 1 0]
      IsCompact D ∧ Convex ℝ D ∧ D.Nontrivial ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ D ∧
        (∀ j : Fin 2, IsContinualComponent D 2 2 4 (f j)) ∧
        (∀ ε : ℝ, 0 ≤ ε → IsEpsOptimalOn D (prefixObj f 1) ε 0) ∧
        ∀ (jSeq : ℕ → ℕ), (∀ t, jSeq t < 2 - 1) → ∀ (T : ℕ) {ε : ℝ}, ε < 1 / 4 →
          unifSgdOutput D (fun m ↦ gradient (f m)) 2 2 T 0 jSeq = 0 ∧
            weightedSgdOutput D (fun m ↦ gradient (f m)) 2 2 T 0 jSeq = 0 ∧
            ε < prefixObj f 2 0 - prefixObj f 2 (prefixMinimizer D f 2) := by
  refine ⟨by simp, ?_⟩
  intro D f
  have hf : ∀ j : Fin 2, IsContinualComponent D 2 2 4 (f j) := by
    intro j; fin_cases j
    · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := ext_fin1 rfl
      change IsContinualComponent D 2 2 4 (ridgeLoss 0 0 1)
      rw [h0]
      refine isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
      rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · exact isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ by
        rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hg0_zero : gradient (f 0) 0 = 0 := by
    change gradient (ridgeLoss 0 0 1) 0 = 0
    rw [gradient_ridgeLoss]; simp
  have htraj_zero : ∀ (η : ℕ → ℝ) (jSeq : ℕ → ℕ), (∀ t, jSeq t < 2 - 1) → ∀ k,
      sgdTraj D (fun m ↦ gradient (f m)) η 2 0 jSeq k = 0 := by
    intro η jSeq hj k
    induction k with
    | zero => rfl
    | succ t ih =>
      have hjt : jSeq t = 0 := by have := hj t; omega
      rw [sgdTraj_succ, ih, hjt, sgdStep_of_lt D _ (η t) (by omega) le_rfl 0]
      change metricProj D (0 - η t • gradient (f 0) 0) = 0
      rw [hg0_zero, smul_zero, sub_zero]
      exact metricProj_eq_self (zero_mem_unitHypercube 1)
  have hpref2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      prefixObj f 2 y = (y 0 - 1 / 2) ^ 2 + 1 / 4 := fun y ↦ by
    rw [prefixObj_def]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 2) = Finset.univ := by decide
    rw [hfilt, Fin.sum_univ_two]
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := ext_fin1 rfl
    change (2 : ℝ)⁻¹ * (ridgeLoss 0 0 1 y + ridgeLoss (vec1 1) 1 0 y) = _
    rw [h0, ridgeLoss_vec1_apply, ridgeLoss_vec1_apply]; ring
  have hmin2 : prefixMinimizer D f 2 = vec1 (1 / 2) := by
    apply Eq.symm
    rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 1) (isCompact_unitHypercube 1) hf
      (by omega) le_rfl]
    refine ⟨by rw [mem_unitHypercube_iff]; intro l; fin_cases l
               change (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1; norm_num, fun y _ ↦ ?_⟩
    change prefixObj f 2 (vec1 (1 / 2)) ≤ prefixObj f 2 y
    rw [hpref2 (vec1 (1 / 2)), hpref2 y, vec1_apply]
    nlinarith [sq_nonneg (y 0 - 1 / 2)]
  refine ⟨isCompact_unitHypercube 1, convex_unitHypercube 1, nontrivial_unitHypercube zero_lt_one,
    zero_mem_unitHypercube 1, hf, fun ε hε ↦ ?_, fun jSeq hj T ε hε_lt ↦ ?_⟩
  · rw [isEpsOptimalOn_iff]
    refine ⟨zero_mem_unitHypercube 1, fun y _ ↦ ?_⟩
    rw [prefixObj_one f (by omega) 0, prefixObj_one f (by omega) y]
    change ridgeLoss 0 0 1 0 ≤ ridgeLoss 0 0 1 y + ε
    rw [ridgeLoss_def, ridgeLoss_def]
    simp only [inner_zero_left, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, one_mul, norm_zero]
    nlinarith [sq_nonneg ‖y‖]
  · refine ⟨?_, ?_, ?_⟩
    · rw [unifSgdOutput_def]
      split_ifs
      · rfl
      · have hsum0 : (∑ t ∈ Finset.range T,
            sgdTraj D (fun m ↦ gradient (f m)) (fun t ↦ 1 / (2 * ((t : ℝ) + 1))) 2 0 jSeq t) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ htraj_zero _ jSeq hj t
        rw [hsum0, smul_zero]
    · rw [weightedSgdOutput_def]
      split_ifs
      · rfl
      · have hsum0 : (∑ t ∈ Finset.range T, ((t : ℝ) + 1) •
            sgdTraj D (fun m ↦ gradient (f m)) (fun t ↦ 2 / (2 * ((t : ℝ) + 2))) 2 0 jSeq t) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by rw [htraj_zero _ jSeq hj t, smul_zero]
        rw [hsum0, smul_zero]
    · rw [hmin2, hpref2 0, hpref2 (vec1 (1 / 2)), PiLp.zero_apply, vec1_apply]
      linarith

/-! ### Erratum 5b: Logarithmic lower bound for uniform iterate averaging -/

private def flipFin2 : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

private lemma flipFin2_invol (u : Fin 2) : flipFin2 (flipFin2 u) = u := by
  fin_cases u <;> rfl

private def flipCoord {T : ℕ} (t₀ : Fin T) : (Fin T → Fin 2) ≃ (Fin T → Fin 2) where
  toFun ω s := if s = t₀ then flipFin2 (ω s) else ω s
  invFun ω s := if s = t₀ then flipFin2 (ω s) else ω s
  left_inv ω := funext fun s ↦ by by_cases hs : s = t₀ <;> simp [hs, flipFin2_invol]
  right_inv ω := funext fun s ↦ by by_cases hs : s = t₀ <;> simp [hs, flipFin2_invol]

/-- **Erratum 5b counterexample** (`appendix_updated/LowAccuracyRegime.tex`, `\label{alg:SGD}`
line 18 and `\label{t:SGD}` lines 48–50): on `unitHypercube 1` with `n = 2`,
`f_0(x) = (x 0 + 4)^2` and `f_1(x) = (x 0 - 1)^2` (`IsContinualComponent (unitHypercube 1) 2 2 10`),
starting from the exact Stage-`1` minimizer `xInit = WithLp.toLp 2 ![-1]`, under repaired uniform
sampling `sgdMeasure T 2`:
1. Both Algorithm 3's post-step uniform iterate average and `unifSgdOutput` incur expected Stage-`2`
   suboptimality at least `Real.log (T : ℝ) / (T : ℝ)` for every `2 ≤ T`.
2. Consequently, for every constant `C > 0`, there exists `ε > 0` such that at the linear budget
   `T = ⌈C * G ^ 2 / (ε * μ)⌉₊` (`G = 10`, `μ = 2`), both uniform-averaging outputs strictly exceed
   target suboptimality `ε`. -/
theorem erratum_unifSgd_log_lower_bound_counterexample :
    let D := unitHypercube 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![ridgeLoss (WithLp.toLp 2 ![1]) (-4) 0, ridgeLoss (WithLp.toLp 2 ![1]) 1 0]
    let g := fun m : Fin 2 ↦ gradient (f m)
    let xInit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let η : ℕ → ℝ := fun t ↦ 1 / (2 * ((t : ℝ) + 1))
    let xHatPost : ∀ T : ℕ, (Fin T → Fin 2) → EuclideanSpace ℝ (Fin 1) := fun T ω ↦
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
        sgdTraj D g η 2 xInit (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) (t + 1)
    IsCompact D ∧ Convex ℝ D ∧ D.Nontrivial ∧ xInit ∈ D ∧
      (∀ j : Fin 2, IsContinualComponent D 2 2 10 (f j)) ∧
      prefixObj f 1 xInit - prefixObj f 1 (prefixMinimizer D f 1) = 0 ∧
      (∀ T : ℕ, 2 ≤ T →
        Real.log ((T : ℝ) + 1) / (T : ℝ) ≤
            (∫ ω, prefixObj f 2 (xHatPost T ω) ∂sgdMeasure T 2) -
              prefixObj f 2 (prefixMinimizer D f 2) ∧
          Real.log (T : ℝ) / (T : ℝ) ≤
            (∫ ω, prefixObj f 2
                (unifSgdOutput D g 2 2 T xInit
                  (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0)) ∂sgdMeasure T 2) -
              prefixObj f 2 (prefixMinimizer D f 2)) ∧
      ∀ C : ℝ, 0 < C → ∃ ε : ℝ, 0 < ε ∧
        let T := Nat.ceil (C * (10 : ℝ) ^ 2 / (ε * 2))
        2 ≤ T ∧
          ε < (∫ ω, prefixObj f 2 (xHatPost T ω) ∂sgdMeasure T 2) -
              prefixObj f 2 (prefixMinimizer D f 2) ∧
          ε < (∫ ω, prefixObj f 2
              (unifSgdOutput D g 2 2 T xInit
                (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0)) ∂sgdMeasure T 2) -
              prefixObj f 2 (prefixMinimizer D f 2) := by
  intro D f g xInit η xHatPost
  have hxInit : xInit ∈ D := by
    rw [mem_unitHypercube_iff]
    intro l; fin_cases l; change (-1 : ℝ) ∈ Icc (-1 : ℝ) 1; norm_num
  have hf : ∀ j : Fin 2, IsContinualComponent D 2 2 10 (f j) := by
    intro j; fin_cases j
    · exact isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ by
        rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · exact isContinualComponent_ridgeLoss_vec1 (convex_unitHypercube 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ by
        rcases (mem_unitHypercube_iff.mp hx) 0 with ⟨hlo, hhi⟩
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hpref1 : ∀ y : EuclideanSpace ℝ (Fin 1), prefixObj f 1 y = (y 0 + 4) ^ 2 := fun y ↦ by
    rw [prefixObj_one f (by omega)]
    change ridgeLoss (vec1 1) (-4) 0 y = _
    rw [ridgeLoss_vec1_apply]; ring
  have hmin1 : prefixMinimizer D f 1 = xInit := by
    apply Eq.symm
    rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 1) (isCompact_unitHypercube 1) hf
      le_rfl (by omega)]
    refine ⟨hxInit, fun y hy ↦ ?_⟩
    rcases (mem_unitHypercube_iff.mp hy) 0 with ⟨hlo, _⟩
    change prefixObj f 1 xInit ≤ prefixObj f 1 y
    rw [hpref1 xInit, hpref1 y]
    change ((-1 : ℝ) + 4) ^ 2 ≤ (y 0 + 4) ^ 2
    nlinarith
  have hpref2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      prefixObj f 2 y = (y 0) ^ 2 + 3 * y 0 + 17 / 2 := fun y ↦ by
    rw [prefixObj_def]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 2) = Finset.univ := by decide
    rw [hfilt, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * (ridgeLoss (vec1 1) (-4) 0 y + ridgeLoss (vec1 1) 1 0 y) = _
    rw [ridgeLoss_vec1_apply, ridgeLoss_vec1_apply]; ring
  have hmin2 : prefixMinimizer D f 2 = xInit := by
    apply Eq.symm
    rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 1) (isCompact_unitHypercube 1) hf
      (by omega) le_rfl]
    refine ⟨hxInit, fun y hy ↦ ?_⟩
    rcases (mem_unitHypercube_iff.mp hy) 0 with ⟨hlo, _⟩
    change prefixObj f 2 xInit ≤ prefixObj f 2 y
    rw [hpref2 xInit, hpref2 y]
    change (-1 : ℝ) ^ 2 + 3 * (-1) + 17 / 2 ≤ (y 0) ^ 2 + 3 * y 0 + 17 / 2
    nlinarith [mul_nonneg (by linarith : 0 ≤ y 0 + 1) (by linarith : 0 ≤ y 0 + 2)]
  have hsub2_ge : ∀ y ∈ D, y 0 + 1 ≤ prefixObj f 2 y - prefixObj f 2 xInit := by
    intro y hy
    rcases (mem_unitHypercube_iff.mp hy) 0 with ⟨hlo, _⟩
    rw [hpref2 y, hpref2 xInit]
    change y 0 + 1 ≤ (y 0) ^ 2 + 3 * y 0 + 17 / 2 - ((-1 : ℝ) ^ 2 + 3 * (-1) + 17 / 2)
    nlinarith
  have hstep_lb : ∀ (T t : ℕ) (ht : t < T),
      let X := fun k (ω : Fin T → Fin 2) ↦
        sgdTraj D g η 2 xInit (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) k
      1 / ((t : ℝ) + 1) ≤ ∫ ω, (X (t + 1) ω 0 + 1) ∂sgdMeasure T 2 := by
    intro T t ht X
    let t₀ : Fin T := ⟨t, ht⟩
    have hnn : ∀ ω, 0 ≤ X (t + 1) ω 0 + 1 := fun ω ↦ by
      have hmem := sgdTraj_mem (isClosed_unitHypercube 1) (convex_unitHypercube 1) g η 2 hxInit
        (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) (t + 1)
      rcases (mem_unitHypercube_iff.mp hmem) 0 with ⟨hlo, _⟩
      linarith
    have hwhen1 : ∀ ω : Fin T → Fin 2, (ω t₀).1 = 1 →
        2 / ((t : ℝ) + 1) ≤ X (t + 1) ω 0 + 1 := by
      intro ω hω1
      have hmem_t := sgdTraj_mem (isClosed_unitHypercube 1) (convex_unitHypercube 1) g η 2 hxInit
        (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) t
      rcases (mem_unitHypercube_iff.mp hmem_t) 0 with ⟨hlo, hhi⟩
      dsimp only [X]
      rw [sgdTraj_succ, dite_eq_left ht, hω1, sgdStep_of_lt D g (η t) (by omega) le_rfl]
      set yt := sgdTraj D g η 2 xInit (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) t
      have hg1 : g ⟨1, by omega⟩ yt = vec1 (2 * yt 0 - 2) := by
        change gradient (ridgeLoss (vec1 1) 1 0) yt = _
        rw [gradient_ridgeLoss_vec1_apply]; congr 1; ring
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      let nv : ℝ := yt 0 - η t * (2 * yt 0 - 2)
      have hnv_eq : nv = -1 + ((t : ℝ) * (yt 0 + 1) + 2) / ((t : ℝ) + 1) := by
        dsimp only [nv, η]; field_simp [ht1_pos.ne']; ring
      have hnv_mem : nv ∈ Icc (-1 : ℝ) 1 := by
        rw [hnv_eq]
        refine ⟨?_, ?_⟩
        · have hpos : 0 ≤ ((t : ℝ) * (yt 0 + 1) + 2) / ((t : ℝ) + 1) :=
            div_nonneg (by nlinarith) ht1_pos.le
          linarith
        · have hle2 : ((t : ℝ) * (yt 0 + 1) + 2) / ((t : ℝ) + 1) ≤ 2 :=
            (div_le_iff₀ ht1_pos).mpr (by nlinarith)
          linarith
      have hvec : yt - η t • g ⟨1, by omega⟩ yt = vec1 nv := by
        rw [hg1]; apply ext_fin1
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply, nv]
      rw [hvec, metricProj_eq_self (by
        rw [mem_unitHypercube_iff]; intro l; fin_cases l; exact hnv_mem), vec1_apply, hnv_eq]
      have hge : 2 / ((t : ℝ) + 1) ≤ ((t : ℝ) * (yt 0 + 1) + 2) / ((t : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by nlinarith) ht1_pos.le
      linarith
    have hpair : ∀ ω : Fin T → Fin 2,
        2 / ((t : ℝ) + 1) ≤ (X (t + 1) ω 0 + 1) + (X (t + 1) (flipCoord t₀ ω) 0 + 1) := by
      intro ω
      have h01 : (ω t₀).1 = 0 ∨ (ω t₀).1 = 1 := by omega
      rcases h01 with h0 | h1
      · have hflip1 : (flipCoord t₀ ω t₀).1 = 1 := by
          have hω0 : ω t₀ = 0 := Fin.ext h0
          simp [flipCoord, hω0, flipFin2]
        linarith [hnn ω, hwhen1 (flipCoord t₀ ω) hflip1]
      · linarith [hwhen1 ω h1, hnn (flipCoord t₀ ω)]
    rw [integral_sgdMeasure_eq_avg]
    have hsum2 :
        (Fintype.card (Fin T → Fin 2) : ℝ) * (2 / ((t : ℝ) + 1)) ≤
          2 * ∑ ω : Fin T → Fin 2, (X (t + 1) ω 0 + 1) := by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T → Fin 2))) fun ω _ ↦ hpair ω
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hs
      have heq_flip :
          ∑ ω : Fin T → Fin 2, (X (t + 1) (flipCoord t₀ ω) 0 + 1) =
            ∑ ω : Fin T → Fin 2, (X (t + 1) ω 0 + 1) :=
        Equiv.sum_comp (flipCoord t₀) (fun ω ↦ X (t + 1) ω 0 + 1)
      linarith
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin T → Fin 2) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv := mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.mpr hcard_pos.le)
    rw [inv_mul_cancel_left₀ hcard_pos.ne'] at hdiv
    have hrhs_eq :
        ((Fintype.card (Fin T → Fin 2) : ℝ))⁻¹ * (2 * ∑ ω : Fin T → Fin 2, (X (t + 1) ω 0 + 1)) =
          2 * (((Fintype.card (Fin T → Fin 2) : ℝ))⁻¹ *
            ∑ ω : Fin T → Fin 2, (X (t + 1) ω 0 + 1)) := by ring
    have h2div : (2 : ℝ) / ((t : ℝ) + 1) = 2 * (1 / ((t : ℝ) + 1)) := by ring
    rw [hrhs_eq, h2div] at hdiv
    linarith
  have hlog_bounds : ∀ T : ℕ, 2 ≤ T →
      Real.log ((T : ℝ) + 1) / (T : ℝ) ≤
          (∫ ω, prefixObj f 2 (xHatPost T ω) ∂sgdMeasure T 2) - prefixObj f 2 xInit ∧
        Real.log (T : ℝ) / (T : ℝ) ≤
          (∫ ω, prefixObj f 2
              (unifSgdOutput D g 2 2 T xInit
                (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0)) ∂sgdMeasure T 2) -
            prefixObj f 2 xInit := by
    intro T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    let X := fun k (ω : Fin T → Fin 2) ↦
      sgdTraj D g η 2 xInit (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) k
    constructor
    · have hpt : ∀ ω : Fin T → Fin 2,
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X (t + 1) ω 0 + 1) ≤
            prefixObj f 2 (xHatPost T ω) - prefixObj f 2 xInit := by
        intro ω
        have hmem_post : xHatPost T ω ∈ D := by
          dsimp only [xHatPost]
          rw [Finset.smul_sum]
          exact (convex_unitHypercube 1).sum_mem (fun _ _ ↦ by positivity)
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne'])
            fun t _ ↦ sgdTraj_mem (isClosed_unitHypercube 1) (convex_unitHypercube 1) g η 2 hxInit
              _ (t + 1)
        refine le_trans ?_ (hsub2_ge _ hmem_post)
        have hxHat_coord :
            xHatPost T ω 0 + 1 = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X (t + 1) ω 0 + 1) := by
          dsimp only [xHatPost, X]
          rw [PiLp.smul_apply, smul_eq_mul, apply_finset_sum_fin1, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_add,
            inv_mul_cancel₀ hT_pos.ne']
        linarith
      have hint := integral_mono (μ := sgdMeasure T 2) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_const_mul, integral_sum_finite _ _ _,
        integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul] at hint
      have hsum_ge : Real.log ((T : ℝ) + 1) ≤
          ∑ t ∈ Finset.range T, ∫ ω, (X (t + 1) ω 0 + 1) ∂sgdMeasure T 2 :=
        (log_succ_le_sum_range_inv T).trans
          (Finset.sum_le_sum fun t ht ↦ hstep_lb T t (Finset.mem_range.mp ht))
      calc Real.log ((T : ℝ) + 1) / (T : ℝ)
          = (T : ℝ)⁻¹ * Real.log ((T : ℝ) + 1) := by ring
        _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (X (t + 1) ω 0 + 1) ∂sgdMeasure T 2 :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        _ ≤ (∫ ω, prefixObj f 2 (xHatPost T ω) ∂sgdMeasure T 2) - prefixObj f 2 xInit := hint
    · obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
      have hpt : ∀ ω : Fin (m + 1) → Fin 2,
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (X (t + 1) ω 0 + 1) ≤
            prefixObj f 2
              (unifSgdOutput D g 2 2 (m + 1) xInit
                (fun s ↦ if hs : s < m + 1 then (ω ⟨s, hs⟩).1 else 0)) -
              prefixObj f 2 xInit := by
        intro ω
        have hmem_u := unifSgdOutput_mem (isClosed_unitHypercube 1) (convex_unitHypercube 1) g 2 2
          (m + 1) hxInit (fun s ↦ if hs : s < m + 1 then (ω ⟨s, hs⟩).1 else 0)
        refine le_trans ?_ (hsub2_ge _ hmem_u)
        have hunif_coord :
            unifSgdOutput D g 2 2 (m + 1) xInit
                (fun s ↦ if hs : s < m + 1 then (ω ⟨s, hs⟩).1 else 0) 0 + 1 =
              ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (X (t + 1) ω 0 + 1) := by
          rw [unifSgdOutput_of_pos D g 2 2 (by omega) xInit _, PiLp.smul_apply, smul_eq_mul,
            apply_finset_sum_fin1]
          change ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ t ∈ Finset.range (m + 1), X t ω 0) + 1 = _
          have hx0_val : X 0 ω 0 = -1 := rfl
          rw [Finset.sum_range_succ' (fun t ↦ X t ω 0) m, hx0_val, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          field_simp [hT_pos.ne']
          push_cast; ring
        linarith
      have hint := integral_mono (μ := sgdMeasure (m + 1) 2) Integrable.of_finite
        Integrable.of_finite hpt
      rw [integral_const_mul, integral_sum_finite _ _ _,
        integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul] at hint
      have hsum_ge : Real.log ((m + 1 : ℕ) : ℝ) ≤
          ∑ t ∈ Finset.range m, ∫ ω, (X (t + 1) ω 0 + 1) ∂sgdMeasure (m + 1) 2 := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (log_succ_le_sum_range_inv m).trans
          (Finset.sum_le_sum fun t ht ↦ hstep_lb (m + 1) t
            (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)))
      calc Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
          = ((m + 1 : ℕ) : ℝ)⁻¹ * Real.log ((m + 1 : ℕ) : ℝ) := by ring
        _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ *
              ∑ t ∈ Finset.range m, ∫ ω, (X (t + 1) ω 0 + 1) ∂sgdMeasure (m + 1) 2 :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        _ ≤ _ := hint
  refine ⟨isCompact_unitHypercube 1, convex_unitHypercube 1, nontrivial_unitHypercube zero_lt_one,
    hxInit, hf, ?_, ?_, fun C hC ↦ ?_⟩
  · rw [hmin1, sub_self]
  · intro T hT
    rw [hmin2]
    exact hlog_bounds T hT
  · let T₀ : ℕ := Nat.ceil (Real.exp (100 * C + 1)) + 2
    have hT₀_ge2 : 2 ≤ T₀ := by omega
    have hT₀_pos : (0 : ℝ) < T₀ := Nat.cast_pos.mpr (by omega)
    have hexp_lt : Real.exp (100 * C + 1) < (T₀ : ℝ) := by
      have hle : Real.exp (100 * C + 1) ≤ (Nat.ceil (Real.exp (100 * C + 1)) : ℝ) := Nat.le_ceil _
      have hcast : (T₀ : ℝ) = (Nat.ceil (Real.exp (100 * C + 1)) : ℝ) + 2 := by
        dsimp only [T₀]; push_cast; rfl
      linarith
    have hlog_gt : 100 * C < Real.log (T₀ : ℝ) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [Real.log_exp] at h1
      linarith
    let ε : ℝ := 50 * C / (T₀ : ℝ)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hceil_eq : Nat.ceil (C * (10 : ℝ) ^ 2 / (ε * 2)) = T₀ := by
      have hval : C * (10 : ℝ) ^ 2 / (ε * 2) = (T₀ : ℝ) := by
        dsimp only [ε]
        field_simp [hC.ne', hT₀_pos.ne']
        ring
      rw [hval, Nat.ceil_natCast]
    refine ⟨ε, hε_pos, ?_⟩
    dsimp only
    rw [hceil_eq, hmin2]
    obtain ⟨hpost_ge, hunif_ge⟩ := hlog_bounds T₀ hT₀_ge2
    have hε_lt_log : ε < Real.log (T₀ : ℝ) / (T₀ : ℝ) := by
      dsimp only [ε]
      exact div_lt_div_of_pos_right (by linarith) hT₀_pos
    have hlog_mono : Real.log (T₀ : ℝ) / (T₀ : ℝ) ≤ Real.log ((T₀ : ℝ) + 1) / (T₀ : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hT₀_pos (by linarith)) hT₀_pos.le
    exact ⟨hT₀_ge2, (hε_lt_log.trans_le hlog_mono).trans_le hpost_ge,
      hε_lt_log.trans_le hunif_ge⟩

/-! ### Erratum 5c: Missing `ε` factor in `SGD-sparse` sparsity parameter `α` -/

/-- **Erratum 5c counterexample** (`appendix_updated/LowAccuracyRegime.tex`, unlabelled theorem at
line 53): on `D = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-1 / 8) (1 / 8)}`
(`Metric.diam D = 1 / 4`) with `n = 2`, `f_0(x) = (x 0)^2`, and `f_1(x) = (x 0 - 1 / 8)^2`
(`IsContinualComponent D 2 2 1`), starting from `x₀ = 0 ∈ D`, the un-repaired sparsity parameter
`αRaw = 1 / (2 * Metric.diam D * 1)` (`= 2`) freezes `sparseSgdOutput` at `0` at Stage `2` for
every step schedule `T : ℕ → ℕ`, so expected Stage-`2` suboptimality equals `1 / 256 > ε` for all
`ε ∈ Ioo 0 (1 / 256)`. -/
theorem erratum_sparseSgd_alpha_missing_eps_counterexample :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 / 8 : ℝ) (1 / 8)}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![ridgeLoss 0 0 1, ridgeLoss (WithLp.toLp 2 ![1]) (1 / 8) 0]
    let g := fun j : Fin 2 ↦ gradient (f j)
    let αRaw : ℝ := 1 / (2 * Metric.diam D * 1)
    IsCompact D ∧ Convex ℝ D ∧ D.Nontrivial ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ D ∧
      (∀ j : Fin 2, IsContinualComponent D 2 2 1 (f j)) ∧
      ∀ (T : ℕ → ℕ) {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 256) →
        ε < (∫ ω, prefixObj f 2 (sparseSgdOutput D g 2 αRaw T 0 ω 2) ∂sparseSgdMeasure 2 T) -
          prefixObj f 2 (prefixMinimizer D f 2) := by
  intro D f g αRaw
  have hclosed : IsClosed D :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hconv : Convex ℝ D := fun x hx y hy a b ha hb hab ↦ by
    change (a • x + b • y) 0 ∈ Icc (-1 / 8 : ℝ) (1 / 8)
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact convex_Icc (-1 / 8 : ℝ) (1 / 8) hx hy ha hb hab
  have hcomp : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1 / 8, fun x hx ↦ ?_⟩
    rcases hx with ⟨hlo, hhi⟩
    rw [norm_fin1, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hlo_mem : vec1 (-1 / 8) ∈ D := by
    change (-1 / 8 : ℝ) ∈ Icc (-1 / 8 : ℝ) (1 / 8); norm_num
  have hhi_mem : vec1 (1 / 8) ∈ D := by
    change (1 / 8 : ℝ) ∈ Icc (-1 / 8 : ℝ) (1 / 8); norm_num
  have hnt : D.Nontrivial := by
    refine ⟨vec1 (-1 / 8), hlo_mem, vec1 (1 / 8), hhi_mem, fun heq ↦ ?_⟩
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    change (-1 / 8 : ℝ) = 1 / 8 at hv; norm_num at hv
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ D := by
    change (0 : ℝ) ∈ Icc (-1 / 8 : ℝ) (1 / 8); norm_num
  have hdiam : Metric.diam D = 1 / 4 := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
      rw [dist_eq_norm, norm_fin1, PiLp.sub_apply, abs_le]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    · calc (1 / 4 : ℝ) = ‖vec1 (1 / 8) - vec1 (-1 / 8)‖ := by
            rw [norm_fin1, PiLp.sub_apply, vec1_apply, vec1_apply]; norm_num
        _ = dist (vec1 (1 / 8)) (vec1 (-1 / 8)) := (dist_eq_norm _ _).symm
        _ ≤ Metric.diam D := Metric.dist_le_diam_of_mem hcomp.isBounded hhi_mem hlo_mem
  have hα_val : αRaw = 2 := by dsimp only [αRaw]; rw [hdiam]; norm_num
  have hf : ∀ j : Fin 2, IsContinualComponent D 2 2 1 (f j) := by
    intro j; fin_cases j
    · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := ext_fin1 rfl
      change IsContinualComponent D 2 2 1 (ridgeLoss 0 0 1)
      rw [h0]
      exact isContinualComponent_ridgeLoss_vec1 hconv
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ by
        rw [abs_le]; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    · exact isContinualComponent_ridgeLoss_vec1 hconv
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ by
        rw [abs_le]; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hg0_zero : g 0 0 = 0 := by
    change gradient (ridgeLoss 0 0 1) 0 = 0
    rw [gradient_ridgeLoss]; simp
  have htraj1_zero : ∀ (η : ℕ → ℝ) (jSeq : ℕ → ℕ) (k : ℕ),
      sgdTraj D g η 1 0 jSeq k = 0 := by
    intro η jSeq k
    induction k with
    | zero => rfl
    | succ t ih =>
      rw [sgdTraj_succ, ih, sgdStep_def]
      split_ifs with h
      · have hj0 : (⟨jSeq t, h.1.trans_le h.2⟩ : Fin 2) = 0 := by
          have h1 := h.1; exact Fin.ext (by dsimp; omega)
        rw [hj0, hg0_zero, smul_zero, sub_zero]
        exact metricProj_eq_self h0_mem
      · rfl
  have hout2_zero : ∀ (T : ℕ → ℕ) (ω : SparseSgdSampleSpace 2 T),
      sparseSgdOutput D g 2 αRaw T 0 ω 2 = 0 := by
    intro T ω
    have hout1 : sparseSgdOutput D g 2 αRaw T 0 ω 1 = 0 := by
      rw [sparseSgdOutput_succ_of_lt D g 2 αRaw T 0 ω (by omega), sparseSgdOutput_zero]
      simp only [Nat.zero_add]
      split_ifs
      · rw [weightedSgdOutput_def]
        split_ifs
        · rfl
        · rw [Finset.sum_eq_zero fun t _ ↦ by rw [htraj1_zero, smul_zero], smul_zero]
      · rfl
    have htrig2_false : sparseSgdTrigger αRaw (sparseSgdPrevBefore αRaw 2) 2 = false := by
      have hp2 : sparseSgdPrevBefore αRaw 2 = 1 := by
        rw [sparseSgdPrevBefore_add_one αRaw le_rfl, sparseSgdActivePrev_one]
      rw [hp2, sparseSgdTrigger_eq_false_iff, hα_val]
      norm_num
    rw [sparseSgdOutput_of_trigger_false D g 2 αRaw T 0 ω (by omega) le_rfl htrig2_false, hout1]
  have hpref2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      prefixObj f 2 y = (y 0 - 1 / 16) ^ 2 + 1 / 256 := fun y ↦ by
    rw [prefixObj_def]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 2) = Finset.univ := by decide
    rw [hfilt, Fin.sum_univ_two]
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = vec1 0 := ext_fin1 rfl
    change (2 : ℝ)⁻¹ * (ridgeLoss 0 0 1 y + ridgeLoss (vec1 1) (1 / 8) 0 y) = _
    rw [h0, ridgeLoss_vec1_apply, ridgeLoss_vec1_apply]; ring
  have hmin2 : prefixMinimizer D f 2 = vec1 (1 / 16) := by
    apply Eq.symm
    rw [eq_prefixMinimizer_iff ⟨0, h0_mem⟩ hcomp hf (by omega) le_rfl]
    refine ⟨by change (1 / 16 : ℝ) ∈ Icc (-1 / 8 : ℝ) (1 / 8); norm_num, fun y _ ↦ ?_⟩
    change prefixObj f 2 (vec1 (1 / 16)) ≤ prefixObj f 2 y
    rw [hpref2 (vec1 (1 / 16)), hpref2 y, vec1_apply]
    nlinarith [sq_nonneg (y 0 - 1 / 16)]
  refine ⟨hcomp, hconv, hnt, h0_mem, hf, fun T ε hε ↦ ?_⟩
  simp_rw [hout2_zero T]
  rw [integral_const, probReal_univ, one_smul, hmin2, hpref2 0, hpref2 (vec1 (1 / 16)),
    PiLp.zero_apply, vec1_apply]
  linarith [hε.2]

end Papers.arxiv_2406_04731
