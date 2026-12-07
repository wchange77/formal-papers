module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Gaucher, Ephraim Linder, Adam Smith,
   Jonathan Ullman, Lydia Zakynthinou, "A Simple Presentation of Robust Membership Inference
   Attacks", arXiv:2610.36458 (v1), https://arxiv.org/abs/2610.36458v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36458.GaussianGoodSet

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Membership Inference and Differential Privacy Lower Bound (`arXiv:2610.36458v1`)

This module proves the two main Gaussian mean-estimation tracing theorems and intended-domain
empirical-mean accuracy witnesses from Sections 1 and 2 of Gaucher, Linder, Smith, Ullman, and
Zakynthinou (`arXiv:2610.36458v1`), under standard Lean axioms.

## Main declarations

- **Robust membership inference (`thm:membership-score-new`, `thm:membership-gauss-informal`)**:
  `Papers.arxiv_2610_36458.gaussian_membership_inference`, combining the null-case Gaussian tail
  bound (`gaussian_out_tail_le`) with the good-realization probability and score moment bounds
  (`gaussianGoodSet_prob_and_moments`) and finite-sample Paley--Zygmund extraction
  (`card_ge_max_one_min_of_paleyZygmund`).
- **Differential privacy lower bound (`thm:DP-bound-new`)**:
  `Papers.arxiv_2610_36458.gaussian_dp_lower_bound`, combining replace-one differential-privacy
  stability (`gaussian_replaceOne_le`) on a truncated positive-part score with the null expectation
  bound (`gaussian_out_posPart_integral_le`) and the good-set score sum lower bound.
- **Intended-domain accuracy and joint non-vacuity**:
  `Papers.arxiv_2610_36458.gaussianEmpiricalMeanEstimator`,
  `Papers.arxiv_2610_36458.gaussianAccuracy_empiricalMean`, and
  `Papers.arxiv_2610_36458.gaussian_theorems_nonvacuous`.

## Source correspondence

From `arxiv-sub-2026-10-26.tex` (`arXiv:2610.36458v1`):

- Section `\label{sec:gaussian-simple-tracing}`: `gaussian_membership_inference`
  (`\label{thm:membership-score-new}`, rigorous counterpart of
  `\label{thm:membership-gauss-informal}`) and `gaussian_dp_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace NNReal ENNReal Topology Real

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Helper lemmas for threshold tests, posterior precision, and truncated sums -/

private lemma memberTest_eq_one_iff (τ s : ℝ) : memberTest τ s = 1 ↔ τ ≤ s := by
  refine ⟨fun h ↦ ?_, memberTest_of_le⟩
  by_contra hlt; rw [memberTest_of_gt (not_le.mp hlt)] at h; norm_num at h

private lemma le_max_zero_iff_of_pos {τ s : ℝ} (hτ : 0 < τ) : τ ≤ max s 0 ↔ τ ≤ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.trans (le_max_left s 0)⟩
  rcases le_total s 0 with hs | hs
  · rw [max_eq_right hs] at h; exact absurd h (not_le.mpr hτ)
  · rwa [max_eq_left hs] at h

private lemma gaussianPosteriorPrecision_le_two_mul {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ1 : 1 ≤ ρ) :
    gaussianPosteriorPrecision n ρ ≤ 2 * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv_le : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1
  have hinv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (zero_le_one.trans hρ1)
  rw [gaussianPosteriorPrecision_def]; nlinarith

private lemma precision_mul_max_le_four_mul {n : ℕ} (hn : 0 < n) {α ρ : ℝ} (hρ1 : 1 ≤ ρ)
    {L : ℝ} (hL : 1 / 2 ≤ L) :
    gaussianPosteriorPrecision n ρ * max 1 (α ^ 2) ≤
      4 * ((n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 * L) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn'_le : gaussianPosteriorPrecision n ρ ≤ 2 * (n : ℝ) :=
    gaussianPosteriorPrecision_le_two_mul hn hρ1
  rcases le_total (α ^ 2) 1 with hα2 | hα2
  · rw [max_eq_left hα2, mul_one]
    linarith [show 0 ≤ α ^ 2 * (n : ℝ) ^ 2 * L by positivity]
  · rw [max_eq_right hα2]
    have h1 := mul_le_mul_of_nonneg_right hn'_le (sq_nonneg α)
    nlinarith [sq_nonneg α, mul_nonneg (sq_nonneg α) (sq_nonneg (n : ℝ)),
      Nat.cast_nonneg (α := ℝ) n]

private lemma min_sum_le_sum_min {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) {B : ℝ}
    (hB : 0 ≤ B) : min (∑ i : Fin n, s i) B ≤ ∑ i : Fin n, min (s i) B := by
  by_cases hex : ∃ i : Fin n, B ≤ s i
  · rcases hex with ⟨i₀, hi₀⟩
    exact (min_le_right _ _).trans ((min_eq_right hi₀).symm.trans_le
      (Finset.single_le_sum (fun i _ ↦ le_min (hs i) hB) (Finset.mem_univ i₀)))
  · push Not at hex
    rw [Finset.sum_congr rfl fun i _ ↦ min_eq_left (hex i).le]
    exact min_le_left _ _

/-! ### Robust membership inference from the score (`thm:membership-score-new`) -/

/-- **Gaussian membership inference from the clipped inner-product score**
(`thm:membership-score-new`, rigorous counterpart of `thm:membership-gauss-informal`): there exist
universal constants $c, C > 0$ such that for all $n \ge 1$, $\alpha > 0$,
$\rho \ge C \max(1, \alpha)$, $\beta \in (0, 1/2)$, and
$d \ge C(n + \alpha^2 n^2 \log(1/\beta))$, the threshold test $\phi_\beta$ with threshold
$\tau_\beta = \alpha \sqrt{2 d \log(1/\beta)}$ has false-positive probability at most $\beta$ under
$\mathcal{N}(\mu, I_d)$, the good realization set $G$ has joint probability at least $c$ for every
mechanism achieving `gaussianAccuracy`, and on $G$ the test identifies at least
$\max(1, \min(c / \alpha^2, n))$ dataset members. -/
theorem gaussian_membership_inference :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n d : ℕ), 0 < n → ∀ (α ρ : ℝ), 0 < α →
        C * max 1 α ≤ ρ →
        ∀ β : ℝ, 0 < β → β < 1 / 2 →
          C * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)) ≤ d →
          (∀ μ a : EuclideanSpace ℝ (Fin d),
            (multivariateGaussian μ 1).real
                {z | memberTest (gaussThreshold α d β) (score α μ a z) = 1} ≤ β) ∧
          ∀ (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
            [IsMarkovKernel A], gaussianAccuracy n d α ρ A →
              c ≤ (gaussianJointMeasure n d ρ A).real (gaussianGoodSet n d α ρ) ∧
              ∀ μ x a, ((μ, x), a) ∈ gaussianGoodSet n d α ρ →
                max (1 : ℝ) (min (c / α ^ 2) (n : ℝ)) ≤
                  ((Finset.univ.filter fun i : Fin n ↦
                    memberTest (gaussThreshold α d β) (score α μ a (x i)) = 1).card : ℝ) := by
  obtain ⟨c₀, C₁, C₀, hc₀, hC₁, hC₀, hGood⟩ := gaussianGoodSet_prob_and_moments
  let c : ℝ := min c₀ (c₀ ^ 2 / (16 * C₀))
  let C : ℝ := max (4 * C₁) (max 1 (32 / c₀ ^ 2))
  have hc_pos : 0 < c := lt_min hc₀ (div_pos (sq_pos_of_pos hc₀) (by positivity))
  have h1_le_C : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := zero_lt_one.trans_le h1_le_C
  refine ⟨c, C, hc_pos, hC_pos, fun n d hn α ρ hα0 hCρ β hβ0 hβ_lt hCd ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h4C₁_le_C : 4 * C₁ ≤ C := le_max_left _ _
  have hC₁_le_C : C₁ ≤ C := (by linarith : C₁ ≤ 4 * C₁).trans h4C₁_le_C
  have h32_le_C : 32 / c₀ ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmax1 : (1 : ℝ) ≤ max 1 α := le_max_left 1 α
  have h1_le_ρ : 1 ≤ ρ :=
    (by linarith [mul_le_mul h1_le_C hmax1 zero_le_one hC_pos.le] : 1 ≤ C * max 1 α).trans hCρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le h1_le_ρ
  have hC₁ρ : C₁ * max 1 α ≤ ρ :=
    (mul_le_mul_of_nonneg_right hC₁_le_C (zero_le_one.trans hmax1)).trans hCρ
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2_lt : (2 : ℝ) < 1 / β := (lt_one_div (by norm_num) hβ0).mpr hβ_lt
  have hlog_gt : (1 / 2 : ℝ) < Real.log (1 / β) :=
    hlog2.trans_lt (Real.log_lt_log (by norm_num) h2_lt)
  have hlog_pos : 0 < Real.log (1 / β) := (by norm_num : (0 : ℝ) < 1 / 2).trans hlog_gt
  have hd_pos : (0 : ℝ) < d :=
    lt_of_lt_of_le (mul_pos hC_pos hn_pos)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC_pos.le).trans hCd)
  have hC₁_dim : C₁ * gaussianPosteriorPrecision n ρ * max 1 (α ^ 2) ≤ d := by
    have hprec := precision_mul_max_le_four_mul (α := α) hn h1_le_ρ hlog_gt.le
    calc C₁ * gaussianPosteriorPrecision n ρ * max 1 (α ^ 2)
        ≤ C₁ * (4 * (n + α ^ 2 * n ^ 2 * Real.log (1 / β))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprec hC₁.le
      _ ≤ C * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)) := by
          rw [← mul_assoc, mul_comm C₁ 4]
          exact mul_le_mul_of_nonneg_right h4C₁_le_C (by positivity)
      _ ≤ d := hCd
  have hτ_pos : 0 < gaussThreshold α d β := by
    rw [gaussThreshold_def]; exact mul_pos hα0 (Real.sqrt_pos.mpr (by positivity))
  refine ⟨fun μ a ↦ ?_, fun A _ hAcc ↦ ?_⟩
  · let τ := gaussThreshold α d β
    have hset : {z : Vec d | memberTest τ (score α μ a z) = 1} = {z | τ ≤ score α μ a z} := by
      ext z; exact memberTest_eq_one_iff τ (score α μ a z)
    rw [hset]
    refine (gaussian_out_tail_le μ a hα0 (gaussThreshold_nonneg hα0.le d β)).trans_eq ?_
    have harg : -τ ^ 2 / (2 * α ^ 2 * d) = -Real.log (1 / β) := by
      dsimp only [τ]; rw [gaussThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hα0.ne', hd_pos.ne']
    rw [harg, Real.exp_neg, one_div, Real.exp_log (inv_pos.mpr hβ0), inv_inv]
  · obtain ⟨hprob, hGood_mem⟩ := hGood n d hn α ρ hα0 hρ0 hC₁ρ hC₁_dim A hAcc
    refine ⟨(min_le_left _ _).trans hprob, fun μ x a hq ↦ ?_⟩
    obtain ⟨hmean, hle_pos, hM₂⟩ := hGood_mem ((μ, x), a) hq
    let s : Fin n → ℝ := fun i ↦ max (score α μ a (x i)) 0
    let m : ℝ := c₀ * d / (2 * n)
    have hm_le_mean : m ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, s i :=
      (div_le_div_of_nonneg_left (by positivity) (gaussianPosteriorPrecision_pos n hρ0)
        (gaussianPosteriorPrecision_le_two_mul hn h1_le_ρ)).trans (hmean.trans hle_pos)
    have hτ_le : gaussThreshold α d β ≤ m / 2 := by
      have hdim : 32 / c₀ ^ 2 * (α ^ 2 * n ^ 2 * Real.log (1 / β)) ≤ d :=
        (mul_le_mul_of_nonneg_right h32_le_C (by positivity)).trans
          ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pos.le) hC_pos.le).trans hCd)
      refine (sq_le_sq₀ hτ_pos.le (by positivity)).mp ?_
      rw [gaussThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
      have hfac : (m / 2) ^ 2 = (c₀ ^ 2 * d / (16 * n ^ 2)) * d := by dsimp only [m]; ring
      have hscale := mul_le_mul_of_nonneg_left hdim
        (by positivity : 0 ≤ c₀ ^ 2 * (d : ℝ) / (16 * (n : ℝ) ^ 2))
      refine (hscale.trans_eq' ?_).trans_eq hfac.symm
      field_simp [hc₀.ne', hn_pos.ne']; ring
    have hcard := card_ge_max_one_min_of_paleyZygmund hn s
      (m := m) (M₂ := C₀ * α ^ 2 * d ^ 2 / n) (q := c / (α ^ 2 * n))
      (by positivity) hτ_le hm_le_mean hM₂ (by positivity) (by positivity)
      (by
        refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
        dsimp only [m]; field_simp [hc₀.ne', hC₀.ne', hα0.ne', hn_pos.ne', hd_pos.ne']; norm_num)
    have hqn : c / (α ^ 2 * n) * (n : ℝ) = c / α ^ 2 := by field_simp [hn_pos.ne']
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ gaussThreshold α d β ≤ s i) =
        Finset.univ.filter fun i : Fin n ↦
          memberTest (gaussThreshold α d β) (score α μ a (x i)) = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      exact (le_max_zero_iff_of_pos hτ_pos).trans (memberTest_eq_one_iff _ _).symm
    rwa [hqn, hfilt] at hcard

/-! ### Gaussian tracing lower bound for differential privacy (`thm:DP-bound-new`) -/

private noncomputable def gaussianTruncScore {d : ℕ} (α L : ℝ)
    (a z μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (max (score α μ a z) 0) L

private lemma measurable_gaussianTruncScore {d : ℕ} (α L : ℝ) :
    Measurable fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      gaussianTruncScore α L q.1.1 q.1.2 q.2 := by
  have h1 : Measurable fun q : (Vec d × Vec d) × Vec d ↦ l2Clip (α * √d) (q.1.1 - q.2) :=
    (measurable_l2Clip (d := d) (α * √d)).comp (measurable_fst.fst.sub measurable_snd)
  have h2 : Measurable fun q : (Vec d × Vec d) × Vec d ↦ q.1.2 - q.2 :=
    measurable_fst.snd.sub measurable_snd
  have hsc : Measurable fun q : (Vec d × Vec d) × Vec d ↦ score α q.2 q.1.1 q.1.2 := by
    simp_rw [score_def]; exact (continuous_inner (E := Vec d)).measurable.comp (h1.prodMk h2)
  exact (hsc.max measurable_const).min measurable_const

private lemma integrable_posPart_score {d : ℕ} (α : ℝ) (μ a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ max (score α μ a z) 0) (multivariateGaussian μ 1) := by
  let v : ℝ≥0 := ‖l2Clip (α * √d) (a - μ)‖₊ ^ 2
  have hlaw := gaussian_out_score_hasLaw μ a α
  have hint_real : Integrable (fun x : ℝ ↦ max x 0) (gaussianReal 0 v) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono'
      (continuous_id.max continuous_const).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right x 0)]; exact max_le (le_abs_self x) (abs_nonneg x))
  rw [← hlaw.map_eq] at hint_real
  exact (integrable_map_measure hint_real.aestronglyMeasurable hlaw.aemeasurable).mp hint_real

private lemma gaussianOutExpectation_truncScore_le (n d : ℕ) {α ρ L : ℝ} (hα : 0 ≤ α)
    (hL : 0 ≤ L) (A : Kernel (Fin n → Vec d) (Vec d)) [IsMarkovKernel A] :
    gaussianOutExpectation n d ρ A (gaussianTruncScore α L) ≤ α * √d / √(2 * Real.pi) := by
  let F := gaussianTruncScore (d := d) α L
  have hF_bdd : ∀ a z μ, 0 ≤ F a z μ ∧ F a z μ ≤ L := fun _ _ _ ↦
    ⟨le_min (le_max_right _ _) hL, min_le_right _ _⟩
  rw [gaussianOutExpectation_def]
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun p ↦ integral_nonneg fun z ↦ (hF_bdd p.2 z p.1.1).1)
    (integrable_const (α * √d / √(2 * Real.pi))) (ae_of_all _ fun p ↦ ?_)).trans_eq (by simp)
  have hsc_z : Measurable fun z : Vec d ↦ score α p.1.1 p.2 z := by
    simp_rw [score_def]
    exact (continuous_inner (E := Vec d)).measurable.comp
      (measurable_const.prodMk (measurable_id.sub measurable_const))
  have hint_F : Integrable (fun z ↦ F p.2 z p.1.1) (multivariateGaussian p.1.1 1) :=
    Integrable.of_bound ((hsc_z.max measurable_const).min measurable_const).aestronglyMeasurable L
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hF_bdd p.2 z p.1.1).1]; exact (hF_bdd p.2 z p.1.1).2)
  exact (integral_mono hint_F (integrable_posPart_score α p.1.1 p.2)
    fun z ↦ min_le_left _ _).trans (gaussian_out_posPart_integral_le p.1.1 p.2 hα)

private lemma measurable_gaussianTruncScore_joint {n d : ℕ} (α L : ℝ) (i : Fin n) :
    Measurable fun p : (Vec d × (Fin n → Vec d)) × Vec d ↦
      gaussianTruncScore α L p.2 (p.1.2 i) p.1.1 := by
  have h1 : Measurable fun p : (Vec d × (Fin n → Vec d)) × Vec d ↦ l2Clip (α * √d) (p.2 - p.1.1) :=
    (measurable_l2Clip (d := d) (α * √d)).comp (measurable_snd.sub measurable_fst.fst)
  have h2 : Measurable fun p : (Vec d × (Fin n → Vec d)) × Vec d ↦ p.1.2 i - p.1.1 :=
    ((measurable_pi_apply i).comp measurable_fst.snd).sub measurable_fst.fst
  have hsc : Measurable fun p : (Vec d × (Fin n → Vec d)) × Vec d ↦
      score α p.1.1 p.2 (p.1.2 i) := by
    simp_rw [score_def]; exact (continuous_inner (E := Vec d)).measurable.comp (h1.prodMk h2)
  exact (hsc.max measurable_const).min measurable_const

private lemma gaussianInExpectation_truncScore_ge {n d : ℕ} (hn : 0 < n) {α ρ c₀ : ℝ}
    (hc₀ : 0 < c₀) (hρ1 : 1 ≤ ρ) (A : Kernel (Fin n → Vec d) (Vec d)) [IsMarkovKernel A]
    (hprob : c₀ ≤ (gaussianJointMeasure n d ρ A).real (gaussianGoodSet n d α ρ))
    (hscore : ∀ p ∈ gaussianGoodSet n d α ρ,
      c₀ * d / gaussianPosteriorPrecision n ρ ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, max (score α p.1.1 p.2 (p.1.2 i)) 0) :
    (c₀ ^ 2 / 2) * (d / n) ≤
      gaussianInExpectation n d ρ A (gaussianTruncScore α (c₀ / 2 * d)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  let lam : ℝ := c₀ / 2
  let L : ℝ := lam * d
  have hL_nn : 0 ≤ L := by positivity
  let F := gaussianTruncScore (d := d) α L
  have hF_bdd : ∀ a z μ, 0 ≤ F a z μ ∧ F a z μ ≤ L := fun _ _ _ ↦
    ⟨le_min (le_max_right _ _) hL_nn, min_le_right _ _⟩
  let μJ := gaussianJointMeasure n d ρ A
  let g : (Vec d × (Fin n → Vec d)) × Vec d → ℝ :=
    fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F p.2 (p.1.2 i) p.1.1
  have hg_meas : Measurable g :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_gaussianTruncScore_joint α L i)
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ (hF_bdd _ _ _).1)
  have hg_int : Integrable g μJ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable L (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn p)]
    calc g p ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, L :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hF_bdd _ _ _).2)
            (inv_nonneg.mpr hn_pos.le)
      _ = L := by simp [hn_pos.ne']
  have hG_meas : MeasurableSet (gaussianGoodSet n d α ρ) := measurableSet_gaussianGoodSet n d α ρ
  have hind_le : ∫ p, (gaussianGoodSet n d α ρ).indicator (fun _ ↦ lam * d / n) p ∂μJ ≤
      ∫ p, g p ∂μJ := by
    classical
    refine integral_mono ((integrable_const _).indicator hG_meas) hg_int fun p ↦ ?_
    by_cases hp : p ∈ gaussianGoodSet n d α ρ
    · rw [Set.indicator_of_mem hp]
      let s : Fin n → ℝ := fun i ↦ max (score α p.1.1 p.2 (p.1.2 i)) 0
      have havg_ge : lam * d / n ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, s i := by
        have h1 : lam * d / n = c₀ * d / (2 * n) := by dsimp only [lam]; ring
        rw [h1]
        exact (div_le_div_of_nonneg_left (by positivity) (gaussianPosteriorPrecision_pos n hρ0)
          (gaussianPosteriorPrecision_le_two_mul hn hρ1)).trans (hscore p hp)
      have hsum_ge : L ≤ ∑ i : Fin n, s i := by
        have hmul := mul_le_mul_of_nonneg_left havg_ge hn_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
        have hlhs : (n : ℝ) * (lam * d / n) = L := by dsimp only [L]; field_simp [hn_pos.ne']
        rwa [hlhs] at hmul
      have htrunc_ge : L ≤ ∑ i : Fin n, F p.2 (p.1.2 i) p.1.1 := by
        have hmin := min_sum_le_sum_min s (fun i ↦ le_max_right _ _) hL_nn
        rwa [min_eq_right hsum_ge] at hmin
      calc lam * d / n = (n : ℝ)⁻¹ * L := by dsimp only [L]; ring
        _ ≤ g p := mul_le_mul_of_nonneg_left htrunc_ge (inv_nonneg.mpr hn_pos.le)
    · rw [Set.indicator_of_notMem hp]; exact hg_nn p
  have hind_eq : ∫ p, (gaussianGoodSet n d α ρ).indicator (fun _ ↦ lam * d / n) p ∂μJ =
      μJ.real (gaussianGoodSet n d α ρ) * (lam * d / n) := by
    classical rw [integral_indicator hG_meas, setIntegral_const, smul_eq_mul]
  rw [gaussianInExpectation_def]
  calc (c₀ ^ 2 / 2) * (d / n) = c₀ * (lam * d / n) := by dsimp only [lam]; ring
    _ ≤ μJ.real (gaussianGoodSet n d α ρ) * (lam * d / n) :=
      mul_le_mul_of_nonneg_right hprob (by positivity)
    _ = ∫ p, (gaussianGoodSet n d α ρ).indicator (fun _ ↦ lam * d / n) p ∂μJ := hind_eq.symm
    _ ≤ ∫ p, g p ∂μJ := hind_le

/-- **Gaussian tracing lower bound for differential privacy** (`thm:DP-bound-new`): for every
$\varepsilon^* > 0$, there exist constants $c, C > 0$ such that for all $n \ge 1$, $\alpha > 0$,
$\rho \ge C \max(1, \alpha)$, and $d \ge C(n + \alpha^2 n^2)$, no Markov mechanism achieving
`gaussianAccuracy` in the Gaussian mean experiment can be $(\varepsilon^*, c/n)$-differentially
private. -/
theorem gaussian_dp_lower_bound (εStar : ℝ) (hε : 0 < εStar) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n d : ℕ), 0 < n → ∀ (α ρ : ℝ), 0 < α →
        C * max 1 α ≤ ρ →
        C * (n + α ^ 2 * n ^ 2) ≤ d →
        ∀ (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
          [IsMarkovKernel A], gaussianAccuracy n d α ρ A →
          ¬ InformationTheory.IsDifferentiallyPrivate (fun x ↦ A x) εStar (c / n) := by
  obtain ⟨c₀, C₁, _, hc₀, hC₁, _, hGood⟩ := gaussianGoodSet_prob_and_moments
  have hpi : 0 < Real.pi := Real.pi_pos
  let c : ℝ := c₀ / 4
  have hc : 0 < c := by positivity
  have hexp_sq_ge_one : 1 ≤ (Real.exp εStar) ^ 2 := one_le_pow₀ (Real.one_lt_exp_iff.mpr hε).le
  let C : ℝ := max (4 * C₁) ((Real.exp εStar) ^ 2 * max 1 (32 / (Real.pi * c₀ ^ 4)))
  have h1_le_C : 1 ≤ C := by
    have hprod : 1 * 1 ≤ (Real.exp εStar) ^ 2 * max 1 (32 / (Real.pi * c₀ ^ 4)) :=
      mul_le_mul hexp_sq_ge_one (le_max_left _ _) zero_le_one (by positivity)
    rw [one_mul] at hprod
    exact hprod.trans (le_max_right _ _)
  have hC : 0 < C := zero_lt_one.trans_le h1_le_C
  refine ⟨c, C, hc, hC, fun n d hn α ρ hα0 hCρ hCd A _ hAcc hDP ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h4C₁_le_C : 4 * C₁ ≤ C := le_max_left _ _
  have hC₁_le_C : C₁ ≤ C := (by linarith : C₁ ≤ 4 * C₁).trans h4C₁_le_C
  have hmax1 : (1 : ℝ) ≤ max 1 α := le_max_left 1 α
  have h1_le_ρ : 1 ≤ ρ :=
    (by linarith [mul_le_mul h1_le_C hmax1 zero_le_one hC.le] : 1 ≤ C * max 1 α).trans hCρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le h1_le_ρ
  have hC₁ρ : C₁ * max 1 α ≤ ρ :=
    (mul_le_mul_of_nonneg_right hC₁_le_C (zero_le_one.trans hmax1)).trans hCρ
  have hd_pos : (0 : ℝ) < d :=
    lt_of_lt_of_le (mul_pos hC hn_pos)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le).trans hCd)
  have hC₁_dim : C₁ * gaussianPosteriorPrecision n ρ * max 1 (α ^ 2) ≤ d := by
    have hprec := precision_mul_max_le_four_mul (α := α) hn h1_le_ρ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [mul_one] at hprec
    calc C₁ * gaussianPosteriorPrecision n ρ * max 1 (α ^ 2)
        ≤ C₁ * (4 * (n + α ^ 2 * n ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprec hC₁.le
      _ ≤ C * (n + α ^ 2 * n ^ 2) := by
          rw [← mul_assoc, mul_comm C₁ 4]
          exact mul_le_mul_of_nonneg_right h4C₁_le_C (by positivity)
      _ ≤ d := hCd
  obtain ⟨hprob, hGood_mem⟩ := hGood n d hn α ρ hα0 hρ0 hC₁ρ hC₁_dim A hAcc
  let L : ℝ := c₀ / 2 * d
  have hL_nn : 0 ≤ L := by positivity
  let F := gaussianTruncScore (d := d) α L
  have hRep := gaussian_replaceOne_le hn ρ A hL_nn hDP (measurable_gaussianTruncScore α L)
    (fun _ _ _ ↦ ⟨le_min (le_max_right _ _) hL_nn, min_le_right _ _⟩)
  have hOut := gaussianOutExpectation_truncScore_le n d (ρ := ρ) hα0.le hL_nn A
  have hIn := gaussianInExpectation_truncScore_ge hn hc₀ h1_le_ρ A hprob
    fun p hp ↦ (hGood_mem p hp).1.trans (hGood_mem p hp).2.1
  have hterm1 : Real.exp εStar * (α * √d / √(2 * Real.pi)) ≤ (c₀ ^ 2 / 8) * (d / n) := by
    have h32_le_C : 32 * (Real.exp εStar) ^ 2 / (Real.pi * c₀ ^ 4) ≤ C := by
      calc 32 * (Real.exp εStar) ^ 2 / (Real.pi * c₀ ^ 4)
          = (Real.exp εStar) ^ 2 * (32 / (Real.pi * c₀ ^ 4)) := by ring
        _ ≤ (Real.exp εStar) ^ 2 * max 1 (32 / (Real.pi * c₀ ^ 4)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ ≤ C := le_max_right _ _
    have h32 : 32 * (Real.exp εStar) ^ 2 / (Real.pi * c₀ ^ 4) * (α ^ 2 * n ^ 2) ≤ d :=
      (mul_le_mul_of_nonneg_right h32_le_C (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pos.le) hC.le).trans hCd)
    have hrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (8 * Real.exp εStar * α * n * √d) ^ 2 ≤ (√(2 * Real.pi) * c₀ ^ 2 * d) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h32 (by positivity : 0 ≤ 2 * Real.pi * c₀ ^ 4 * d)
      calc (8 * Real.exp εStar * α * n * √d) ^ 2
          = 64 * (Real.exp εStar) ^ 2 * α ^ 2 * n ^ 2 * d := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
        _ = 32 * (Real.exp εStar) ^ 2 / (Real.pi * c₀ ^ 4) * (α ^ 2 * n ^ 2) *
            (2 * Real.pi * c₀ ^ 4 * d) := by field_simp [hpi.ne', hc₀.ne']; ring
        _ ≤ d * (2 * Real.pi * c₀ ^ 4 * d) := hmul
        _ = (√(2 * Real.pi) * c₀ ^ 2 * d) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hlin := (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc Real.exp εStar * (α * √d / √(2 * Real.pi))
        = (8 * Real.exp εStar * α * n * √d) / (8 * n * √(2 * Real.pi)) := by
          field_simp [hn_pos.ne', hrt_pos.ne']
      _ ≤ (√(2 * Real.pi) * c₀ ^ 2 * d) / (8 * n * √(2 * Real.pi)) :=
        div_le_div_of_nonneg_right hlin (by positivity)
      _ = (c₀ ^ 2 / 8) * (d / n) := by field_simp [hn_pos.ne', hrt_pos.ne']
  have hcomb : (c₀ ^ 2 / 2) * (d / n) ≤ (c₀ ^ 2 / 4) * (d / n) := by
    calc (c₀ ^ 2 / 2) * (d / n) ≤ gaussianInExpectation n d ρ A F := hIn
      _ ≤ Real.exp εStar * gaussianOutExpectation n d ρ A F + (c / n) * L := hRep
      _ ≤ Real.exp εStar * (α * √d / √(2 * Real.pi)) + (c / n) * L :=
        add_le_add (mul_le_mul_of_nonneg_left hOut (Real.exp_pos _).le) le_rfl
      _ ≤ (c₀ ^ 2 / 8) * (d / n) + (c₀ ^ 2 / 8) * (d / n) := by
        rw [show (c / n) * L = (c₀ ^ 2 / 8) * (d / n) by dsimp only [c, L]; ring]
        exact add_le_add hterm1 le_rfl
      _ = (c₀ ^ 2 / 4) * (d / n) := by ring
  have hdn_pos : 0 < (d : ℝ) / n := div_pos hd_pos hn_pos
  have hc₀_sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
  linarith [mul_lt_mul_of_pos_right (by linarith : c₀ ^ 2 / 4 < c₀ ^ 2 / 2) hdn_pos]

/-! ### Empirical-mean accuracy and intended-domain non-vacuity -/

/-- Deterministic Markov kernel outputting the empirical sample mean $\bar{x} = \frac{1}{n}\sum_i
x_i$ on datasets in $(\mathbb{R}^d)^n$. -/
@[expose] noncomputable def gaussianEmpiricalMeanEstimator (n d : ℕ) :
    Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.deterministic sampleMean (measurable_sampleMean n d)

/-- Unfolding formula for `gaussianEmpiricalMeanEstimator`. -/
lemma gaussianEmpiricalMeanEstimator_def (n d : ℕ) :
    gaussianEmpiricalMeanEstimator n d =
      Kernel.deterministic sampleMean (measurable_sampleMean n d) := rfl

/-- Evaluation of `gaussianEmpiricalMeanEstimator` as a Dirac point mass at `sampleMean x`. -/
@[simp] lemma gaussianEmpiricalMeanEstimator_apply (n d : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianEmpiricalMeanEstimator n d x = Measure.dirac (sampleMean x) := by
  rw [gaussianEmpiricalMeanEstimator_def, Kernel.deterministic_apply]

/-- `gaussianEmpiricalMeanEstimator n d` is a Markov kernel. -/
instance isMarkovKernel_gaussianEmpiricalMeanEstimator (n d : ℕ) :
    IsMarkovKernel (gaussianEmpiricalMeanEstimator n d) := by
  rw [gaussianEmpiricalMeanEstimator_def]; infer_instance

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d := by
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmp_eval : ∀ j : Fin d, MeasurePreserving (fun v : Fin d → ℝ ↦ v j) ν (gaussianReal 0 1) :=
    fun j ↦ measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j
  have hint_1d : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hint_coord : ∀ j : Fin d, Integrable (fun v : Fin d → ℝ ↦ (v j) ^ 2) ν :=
    fun j ↦ ((hmp_eval j).integrable_comp hint_1d.aestronglyMeasurable).mpr hint_1d
  have hint_sum : Integrable (fun v : Fin d → ℝ ↦ ∑ j : Fin d, (v j) ^ 2) ν :=
    integrable_finsetSum Finset.univ fun j _ ↦ hint_coord j
  have hnorm_eq : (fun z : Vec d ↦ ‖z‖ ^ 2) ∘ WithLp.toLp 2 =
      fun v : Fin d → ℝ ↦ ∑ j : Fin d, (v j) ^ 2 := by funext v; simp [EuclideanSpace.norm_sq_eq]
  have hmeas_norm_sq : Measurable (fun z : Vec d ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  have hint_std : Integrable (fun z : Vec d ↦ ‖z‖ ^ 2) (stdGaussian (Vec d)) := by
    rw [← map_pi_eq_stdGaussian]
    exact (integrable_map_measure hmeas_norm_sq.aestronglyMeasurable
      (WithLp.measurable_toLp 2 _).aemeasurable).mpr (hnorm_eq ▸ hint_sum)
  refine ⟨hint_std, ?_⟩
  rw [← map_pi_eq_stdGaussian, integral_map (WithLp.measurable_toLp 2 _).aemeasurable
    hmeas_norm_sq.aestronglyMeasurable]
  change ∫ v : Fin d → ℝ, ((fun z : Vec d ↦ ‖z‖ ^ 2) ∘ WithLp.toLp 2) v ∂ν = d
  rw [hnorm_eq, integral_finsetSum Finset.univ fun j _ ↦ hint_coord j]
  have hcoord_int : ∀ j : Fin d, ∫ v : Fin d → ℝ, (v j) ^ 2 ∂ν = 1 := fun j ↦ by
    change ∫ v : Fin d → ℝ, (fun t : ℝ ↦ t ^ 2) (v j) ∂ν = 1
    rw [← integral_map (hmp_eval j).measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      (hmp_eval j).map_eq, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  simp [hcoord_int]

private lemma map_pi_stdGaussian_sampleMean_eq {n d : ℕ} (hn : 0 < n) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map sampleMean =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ √(n : ℝ)⁻¹ • z) := by
  have hlaw := (gaussianSampleMean_hasLaw (d := d) hn 0).map_eq
  have hprior0 : gaussianPriorMeasure d 0 = Measure.dirac 0 := by
    rw [gaussianPriorMeasure_def, sq, zero_mul, zero_smul]
    exact TauCeti.Probability.multivariateGaussian_zero_right 0
  have hmarg0 : gaussianMeanMarginal n d 0 = Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d) := by
    rw [gaussianMeanMarginal_def, hprior0, Measure.dirac_bind (gaussianSampleKernel n d).measurable,
      gaussianSampleKernel_apply]
    simp only [multivariateGaussian_zero_one]
  have hscale : multivariateGaussian (0 : Vec d)
      (((0 : ℝ) ^ 2 + (n : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (Vec d)).map (fun z ↦ √(n : ℝ)⁻¹ • z) := by
    rw [show (0 : ℝ) ^ 2 + (n : ℝ)⁻¹ = (n : ℝ)⁻¹ by ring]
    simpa [Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg n))] using
      (TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : Vec d) Matrix.PosSemidef.one 0 (√(n : ℝ)⁻¹)).symm
  rwa [hmarg0, hscale] at hlaw

private lemma sampleKernel_empiricalMean_prob_ge {n d : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hαn : 3 ≤ α ^ 2 * n) (μ : EuclideanSpace ℝ (Fin d)) :
    (2 / 3 : ℝ) ≤ (gaussianSampleKernel n d μ).real {x | ‖sampleMean x - μ‖ ≤ α * √d} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : {x : Fin n → Vec 0 | ‖sampleMean x - μ‖ ≤ α * √(0 : ℕ)} = Set.univ := by
      ext x; simp [Subsingleton.elim (sampleMean x - μ) 0]
    rw [huniv, probReal_univ]; norm_num
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    let P : Measure (Fin n → Vec d) := Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d)
    have hshift : gaussianSampleKernel n d μ = P.map (fun g i ↦ μ + g i) := by
      rw [gaussianSampleKernel_apply]; simp_rw [multivariateGaussian_one_eq_map_stdGaussian]
      rw [Measure.pi_map_pi fun _ ↦ (measurable_const_add μ).aemeasurable]
    have hm_shift : Measurable (fun (g : Fin n → Vec d) (i : Fin n) ↦ μ + g i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_const_add μ).comp (measurable_pi_apply i)
    have hsm_sub : ∀ g : Fin n → Vec d, sampleMean (fun i ↦ μ + g i) - μ = sampleMean g :=
      fun g ↦ by
        rw [sampleMean_def, sampleMean_def, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
          inv_mul_cancel₀ hn_pos.ne', one_smul, add_sub_cancel_left]
    have h_gt_meas : MeasurableSet {x : Fin n → Vec d | α * √d < ‖sampleMean x - μ‖} :=
      measurableSet_lt measurable_const
        (continuous_norm.measurable.comp ((measurable_sampleMean n d).sub measurable_const))
    rw [show {x : Fin n → Vec d | ‖sampleMean x - μ‖ ≤ α * √d} =
        {x | α * √d < ‖sampleMean x - μ‖}ᶜ from by ext x; simp,
      probReal_compl_eq_one_sub h_gt_meas]
    suffices htail : (gaussianSampleKernel n d μ).real {x | α * √d < ‖sampleMean x - μ‖} ≤ 1 / 3 by
      linarith
    have h_ball_meas : MeasurableSet {y : Vec d | α * √d < ‖y‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    have hred1 : (gaussianSampleKernel n d μ).real {x | α * √d < ‖sampleMean x - μ‖} =
        P.real (sampleMean ⁻¹' {y : Vec d | α * √d < ‖y‖}) := by
      rw [hshift, map_measureReal_apply hm_shift h_gt_meas]; congr 1; ext g; simp [hsm_sub g]
    have hred2 : P.real (sampleMean ⁻¹' {y : Vec d | α * √d < ‖y‖}) =
        (stdGaussian (Vec d)).real {z | α * √d < ‖√(n : ℝ)⁻¹ • z‖} := by
      rw [← map_measureReal_apply (measurable_sampleMean n d) h_ball_meas,
        map_pi_stdGaussian_sampleMean_eq hn,
        map_measureReal_apply (continuous_const_smul (√(n : ℝ)⁻¹)).measurable h_ball_meas]
      rfl
    rw [hred1, hred2]
    let E : Set (Vec d) := {z | 3 * (d : ℝ) ≤ ‖z‖ ^ 2}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const (continuous_norm.pow 2).measurable
    have hsub : {z : Vec d | α * √d < ‖√(n : ℝ)⁻¹ • z‖} ⊆ E := fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), E] at hz ⊢
      have hsq := pow_lt_pow_left₀ hz (by positivity) two_ne_zero
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt (inv_nonneg.mpr hn_pos.le)] at hsq
      have hmul := mul_lt_mul_of_pos_left hsq hn_pos
      rw [show (n : ℝ) * (α ^ 2 * d) = (α ^ 2 * n) * d by ring,
        show (n : ℝ) * ((n : ℝ)⁻¹ * ‖z‖ ^ 2) = ‖z‖ ^ 2 by field_simp [hn_pos.ne']] at hmul
      exact (mul_le_mul_of_nonneg_right hαn hd_pos.le).trans hmul.le
    obtain ⟨hint_sq, h_int_eq⟩ := integral_norm_sq_stdGaussian d
    have hmarkov : (3 * (d : ℝ)) * (stdGaussian (Vec d)).real E ≤ d := by
      classical
      have hind_le : ∫ z, E.indicator (fun _ ↦ 3 * (d : ℝ)) z ∂stdGaussian (Vec d) ≤
          ∫ z, ‖z‖ ^ 2 ∂stdGaussian (Vec d) := by
        refine integral_mono ((integrable_const _).indicator hE_meas) hint_sq fun z ↦ ?_
        by_cases hz : z ∈ E
        · rw [Set.indicator_of_mem hz]; exact hz
        · rw [Set.indicator_of_notMem hz]; exact sq_nonneg ‖z‖
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, h_int_eq] at hind_le
      linarith
    have hE_le : (stdGaussian (Vec d)).real E ≤ 1 / 3 := by
      calc (stdGaussian (Vec d)).real E ≤ (d : ℝ) / (3 * d) :=
            (le_div_iff₀' (by positivity)).mpr hmarkov
        _ = 1 / 3 := by field_simp [hd_pos.ne']
    exact (measureReal_mono hsub).trans hE_le

/-- **Intended-domain empirical-mean accuracy**: whenever $n \ge 1$, $\alpha > 0$, and
$\alpha^2 n \ge 3$, the empirical sample mean `gaussianEmpiricalMeanEstimator n d` satisfies
`gaussianAccuracy n d α ρ` for every dimension $d \in \mathbb{N}$ and every prior scale
$\rho \in \mathbb{R}$. -/
theorem gaussianAccuracy_empiricalMean {n : ℕ} (d : ℕ) {α : ℝ} (ρ : ℝ)
    (hn : 0 < n) (hα : 0 < α) (hαn : 3 ≤ α ^ 2 * n) :
    gaussianAccuracy n d α ρ (gaussianEmpiricalMeanEstimator n d) := by
  rw [gaussianAccuracy_def]
  let S : Set ((Vec d × (Fin n → Vec d)) × Vec d) := {p | ‖p.2 - p.1.1‖ ≤ α * √d}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_norm.measurable.comp (measurable_snd.sub measurable_fst.fst))
      measurable_const
  let μJ := gaussianJointMeasure n d ρ (gaussianEmpiricalMeanEstimator n d)
  classical
  have hf_int : Integrable (S.indicator (1 : ((Vec d × (Fin n → Vec d)) × Vec d) → ℝ)) μJ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have h_joint : μJ.real S =
      ∫ μ, (gaussianSampleKernel n d μ).real {x | ‖sampleMean x - μ‖ ≤ α * √d}
        ∂gaussianPriorMeasure d ρ := by
    rw [← integral_indicator_one hS_meas]
    have hiter := integral_markovJoint (gaussianPriorMeasure d ρ) (gaussianSampleKernel n d)
      (gaussianEmpiricalMeanEstimator n d)
      (by dsimp only [μJ] at hf_int; rwa [← gaussianJointMeasure_def])
    dsimp only [μJ]; rw [gaussianJointMeasure_def, hiter]
    refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_); dsimp only
    let Sμ : Set (Fin n → Vec d) := {x | ‖sampleMean x - μ‖ ≤ α * √d}
    have hSμ_meas : MeasurableSet Sμ :=
      measurableSet_le
        (continuous_norm.measurable.comp ((measurable_sampleMean n d).sub measurable_const))
        measurable_const
    rw [← integral_indicator_one hSμ_meas]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [gaussianEmpiricalMeanEstimator_apply, integral_dirac]
    by_cases hx : ‖sampleMean x - μ‖ ≤ α * √d
    · have hp : ((μ, x), sampleMean x) ∈ S := hx
      have hx' : x ∈ Sμ := hx
      simp [hp, hx']
    · have hp : ((μ, x), sampleMean x) ∉ S := hx
      have hx' : x ∉ Sμ := hx
      simp [hp, hx']
  rw [h_joint]
  have hg_int : Integrable
      (fun μ ↦ (gaussianSampleKernel n d μ).real {x | ‖sampleMean x - μ‖ ≤ α * √d})
      (gaussianPriorMeasure d ρ) := by
    have hmeas_g : Measurable
        (fun μ : Vec d ↦ (gaussianSampleKernel n d μ).real {x | ‖sampleMean x - μ‖ ≤ α * √d}) := by
      let T : Set (Vec d × (Fin n → Vec d)) := {q | ‖sampleMean q.2 - q.1‖ ≤ α * √d}
      have hT : MeasurableSet T :=
        measurableSet_le (continuous_norm.measurable.comp
          (((measurable_sampleMean n d).comp measurable_snd).sub measurable_fst)) measurable_const
      change Measurable fun μ : Vec d ↦ ((gaussianSampleKernel n d μ) (Prod.mk μ ⁻¹' T)).toReal
      exact (Kernel.measurable_kernel_prodMk_left hT).ennreal_toReal
    exact Integrable.of_bound hmeas_g.aestronglyMeasurable 1 (ae_of_all _ fun μ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  calc (2 / 3 : ℝ) = ∫ _, (2 / 3 : ℝ) ∂gaussianPriorMeasure d ρ := by simp
    _ ≤ ∫ μ, (gaussianSampleKernel n d μ).real {x | ‖sampleMean x - μ‖ ≤ α * √d}
          ∂gaussianPriorMeasure d ρ :=
      integral_mono (integrable_const _) hg_int (sampleKernel_empiricalMean_prob_ge hn hα hαn)

/-- **Joint intended-domain non-vacuity of the Gaussian membership and differential-privacy
theorems**: for every privacy parameter $\varepsilon^* > 0$ and target false-positive rate
$\beta \in (0, 1/2)$, there exist concrete parameters $n, d \ge 1$ and $\alpha, \rho > 0$ such
that `gaussianEmpiricalMeanEstimator n d` simultaneously satisfies `gaussianAccuracy` and all
hypotheses and conclusions of both `gaussian_membership_inference` (including nonemptiness of
`gaussianGoodSet n d α ρ`) and `gaussian_dp_lower_bound`. -/
theorem gaussian_theorems_nonvacuous (εStar : ℝ) (hε : 0 < εStar) {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < 1 / 2) :
    ∃ (cMem cDP : ℝ) (n d : ℕ) (α ρ : ℝ),
      0 < cMem ∧ 0 < cDP ∧ 0 < n ∧ 0 < d ∧ 0 < α ∧ 0 < ρ ∧
      gaussianAccuracy n d α ρ (gaussianEmpiricalMeanEstimator n d) ∧
      (∀ μ a : EuclideanSpace ℝ (Fin d),
        (multivariateGaussian μ 1).real
            {z | memberTest (gaussThreshold α d β) (score α μ a z) = 1} ≤ β) ∧
      cMem ≤ (gaussianJointMeasure n d ρ (gaussianEmpiricalMeanEstimator n d)).real
          (gaussianGoodSet n d α ρ) ∧
      (gaussianGoodSet n d α ρ).Nonempty ∧
      (∀ μ x a, ((μ, x), a) ∈ gaussianGoodSet n d α ρ →
        max (1 : ℝ) (min (cMem / α ^ 2) (n : ℝ)) ≤
          ((Finset.univ.filter fun i : Fin n ↦
            memberTest (gaussThreshold α d β) (score α μ a (x i)) = 1).card : ℝ)) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate
          (fun x ↦ gaussianEmpiricalMeanEstimator n d x) εStar (cDP / n) := by
  obtain ⟨cMem, CMem, hcMem, hCMem, hMem⟩ := gaussian_membership_inference
  obtain ⟨cDP, CDP, hcDP, hCDP, hDP⟩ := gaussian_dp_lower_bound εStar hε
  let n : ℕ := 3
  let α : ℝ := 1
  let Cmax : ℝ := max CMem CDP
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le hCMem (le_max_left _ _)
  let ρ : ℝ := Cmax
  let B : ℝ := max (Real.log (1 / β)) 1
  let d : ℕ := Nat.ceil (Cmax * ((n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 * B)) + 1
  have hn : 0 < n := by decide
  have hd : 0 < d := Nat.succ_pos _
  have hα : 0 < α := zero_lt_one
  have hAcc : gaussianAccuracy n d α ρ (gaussianEmpiricalMeanEstimator n d) :=
    gaussianAccuracy_empiricalMean d ρ hn hα (by norm_num [α, n])
  have hmax1 : max 1 α = 1 := by simp [α]
  have hρ_Mem : CMem * max 1 α ≤ ρ := by rw [hmax1, mul_one]; exact le_max_left _ _
  have hρ_DP : CDP * max 1 α ≤ ρ := by rw [hmax1, mul_one]; exact le_max_right _ _
  have hd_ge_ceil : Cmax * ((n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 * B) ≤ d :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hd_Mem : CMem * ((n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 * Real.log (1 / β)) ≤ d := by
    have hleB : (n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 * Real.log (1 / β) ≤
        (n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 * B :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hleB hCMem.le).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hd_ge_ceil)
  have hd_DP : CDP * ((n : ℝ) + α ^ 2 * (n : ℝ) ^ 2) ≤ d := by
    have hleB : (n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 * B := by
      nlinarith [le_max_right (Real.log (1 / β)) 1, mul_nonneg (sq_nonneg α) (sq_nonneg (n : ℝ))]
    exact (mul_le_mul_of_nonneg_left hleB hCDP.le).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hd_ge_ceil)
  obtain ⟨hFPR, hMemGood⟩ := hMem n d hn α ρ hα hρ_Mem β hβ0 hβ_lt hd_Mem
  obtain ⟨hProbG, hCardG⟩ := hMemGood (gaussianEmpiricalMeanEstimator n d) hAcc
  have hNotDP := hDP n d hn α ρ hα hρ_DP hd_DP (gaussianEmpiricalMeanEstimator n d) hAcc
  have hNonempty : (gaussianGoodSet n d α ρ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hProbG
    linarith
  exact ⟨cMem, cDP, n, d, α, ρ, hcMem, hcDP, hn, hd, hα, hCmax_pos, hAcc, hFPR, hProbG,
    hNonempty, hCardG, hNotDP⟩

end Papers.arxiv_2610_36458
