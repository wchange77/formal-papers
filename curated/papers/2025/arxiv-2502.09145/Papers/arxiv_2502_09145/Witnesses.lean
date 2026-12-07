module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Klooster, Bent Nielsen, "On
   (in)consistency of M-estimators under contamination", arXiv:2502.09145,
   https://arxiv.org/abs/2502.09145. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09145.Assumptions
public import Papers.arxiv_2502_09145.Boundedness
public import Papers.arxiv_2502_09145.NonRedescendingInconsistency
public import Papers.arxiv_2502_09145.RedescendingConsistency
public import Papers.arxiv_2502_09145.ScaleEstimators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Intended-Domain Non-Vacuity Witnesses for Contaminated M-Estimation

Concrete non-degenerate contaminated Gaussian sample models (`lam = 4 / 5`, `μ₀ = 2`, `σ₀ = 3`)
demonstrating that the hypothesis bundles of the main boundedness, inconsistency, and scale
overestimation theorems are jointly inhabited
(`arXiv:2502.09145`).

## Main declarations

- `Papers.arxiv_2502_09145.witnessZeta` and
  `Papers.arxiv_2502_09145.isContaminationIndexSeq_witnessZeta`: deterministic uncontaminated
  index sets `ζ n ⊆ Fin n` with asymptotic proportion `lam = 4 / 5 ∈ (3 / 4, 1)`.
- `Papers.arxiv_2502_09145.isAssumpNonConsistency_witness`: joint inhabitation of
  `IsAssumpNonConsistency` for `huberLoss 1`, `σ₀ = 3`, `lam = 4 / 5`, and right-shifted extreme
  outliers (`ξ = 3`).
- `Papers.arxiv_2502_09145.witness_mEstimator_bounded_nonRedesc`: joint inhabitation of
  `\label{theorem-bounded}`(i) on a non-trivial contaminated Gaussian sample.
- `Papers.arxiv_2502_09145.witness_nonRedescending_inconsistent`: joint inhabitation of
  `\label{theorem-non-consistency}` on a non-trivial contaminated Gaussian sample.
- `Papers.arxiv_2502_09145.witness_scaleEstimators_inconsistent`: joint inhabitation of
  `\label{prop-inconsistent-scale}`
  showing strict scale overestimation `3 < ς * 3` at `lam = 4 / 5`.

## Source correspondence

- Sanity and non-vacuity verification for Section 3 of
  `main.tex` (`arXiv:2502.09145`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Contamination index sequence with asymptotic proportion `4 / 5` -/

/-- Deterministic uncontaminated index set `{i : Fin n | 5 * i.val < 4 * n}` of asymptotic
proportion `4 / 5`. -/
def witnessZeta (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ 5 * i.val < 4 * n

/-- Exact cardinality `(4 * n + 4) / 5` of `witnessZeta n`. -/
theorem witnessZeta_card (n : ℕ) : (witnessZeta n).card = (4 * n + 4) / 5 := by
  let m : ℕ := (4 * n + 4) / 5
  have hfilt : witnessZeta n = Finset.univ.filter fun i : Fin n ↦ i.val < m := by
    ext i
    simp only [witnessZeta, Finset.mem_filter, Finset.mem_univ, true_and, m]
    omega
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = (Finset.range (min m n)).card :=
    Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (lt_min hi i.isLt))
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
      rw [Finset.mem_range, lt_min_iff] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  rw [hfilt, hbij, Finset.card_range]
  exact min_eq_left (by dsimp [m]; omega)

/-- `witnessZeta` satisfies `IsContaminationIndexSeq witnessZeta (4 / 5)`. -/
theorem isContaminationIndexSeq_witnessZeta : IsContaminationIndexSeq witnessZeta (4 / 5) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hupper : Tendsto (fun n : ℕ ↦ (4 / 5 : ℝ) + 4 / (5 * (n : ℝ))) atTop (𝓝 (4 / 5 : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (5 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa only [add_zero] using tendsto_const_nhds.add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (4 / 5 : ℝ)))
    hupper ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcard : 4 * n ≤ 5 * (witnessZeta n).card := by
      rw [witnessZeta_card]
      omega
    have hcardR : 4 * (n : ℝ) ≤ 5 * ((witnessZeta n).card : ℝ) := by exact_mod_cast hcard
    rw [le_div_iff₀ hn_pos]
    linarith
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcard : 5 * (witnessZeta n).card ≤ 4 * n + 4 := by
      rw [witnessZeta_card]
      omega
    have hcardR : 5 * ((witnessZeta n).card : ℝ) ≤ 4 * (n : ℝ) + 4 := by exact_mod_cast hcard
    rw [div_le_iff₀ hn_pos]
    have hrhs : ((4 / 5 : ℝ) + 4 / (5 * (n : ℝ))) * (n : ℝ) = (4 * (n : ℝ) + 4) / 5 := by
      field_simp [hn_pos.ne']
    linarith

/-! ### Contaminated Gaussian product measure and error processes -/

/-- Product standard Gaussian probability measure on `Fin n → ℝ`. -/
def witnessProb (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

/-- `witnessProb n` is a probability measure. -/
theorem isProbabilityMeasure_witnessProb (n : ℕ) : IsProbabilityMeasure (witnessProb n) := by
  dsimp only [witnessProb]
  infer_instance

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun ω ↦ (insert a t).sup' hs (fun i ↦ f i ω)) =
          fun ω ↦ f a ω ⊔ t.sup' ht (fun i ↦ f i ω) := by
        ext ω
        exact Finset.sup'_insert ht (f := fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Error process with standard normal good observations on `witnessZeta n` and right-shifted
extreme outliers `max_{i ∈ witnessZeta n} ω i + 3` outside `witnessZeta n`. -/
def witnessNonRedescErrors (n : ℕ) (ω : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ witnessZeta n then ω i
  else if h : (witnessZeta n).Nonempty then (witnessZeta n).sup' h (fun k ↦ ω k) + 3 else 3

/-- Measurability of `witnessNonRedescErrors n`. -/
theorem measurable_witnessNonRedescErrors (n : ℕ) : Measurable (witnessNonRedescErrors n) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp only [witnessNonRedescErrors]
  split_ifs with hi hne
  · exact measurable_pi_apply i
  · exact (measurable_finset_sup' (witnessZeta n) hne (fun k (ω : Fin n → ℝ) ↦ ω k)
      (fun k _ ↦ measurable_pi_apply k)).add_const 3
  · exact measurable_const

/-- Error process with standard normal good observations on `witnessZeta n` and extreme positive
outliers `max_{i ∈ witnessZeta n} |ω i| + 1` outside `witnessZeta n`. -/
def witnessScaleErrors (n : ℕ) (ω : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ witnessZeta n then ω i
  else if h : (witnessZeta n).Nonempty then (witnessZeta n).sup' h (fun k ↦ |ω k|) + 1 else 1

/-! ### Differentiability and symmetry of expected Huber loss under `N(0, 1)` -/

private lemma hasDerivAt_huberLoss_one (x : ℝ) :
    HasDerivAt (huberLoss 1) (max (-1) (min 1 x)) x := by
  have hjoin {a d : ℝ} (hL : HasDerivWithinAt (huberLoss 1) d (Set.Iic a) a)
      (hR : HasDerivWithinAt (huberLoss 1) d (Set.Ici a) a) :
      HasDerivAt (huberLoss 1) d a := by
    have hu := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  rcases lt_trichotomy x (-1) with hltL | heqL | hgtL
  · have hval : max (-1) (min 1 x) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [hval]
    refine ((hasDerivAt_id x).neg.sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hltL] with y hy
    have hy_gt : ¬ |y| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
    rw [huberLoss_apply, ite_eq_right hy_gt, abs_of_neg (by linarith)]
    simp only [Pi.neg_apply, id_eq]
    ring
  · subst heqL
    have hval : max (-1 : ℝ) (min 1 (-1)) = -1 := by norm_num
    rw [hval]
    refine hjoin ?_ ?_
    · refine ((hasDerivAt_id (-1 : ℝ)).neg.sub_const (1 / 2 : ℝ)).hasDerivWithinAt
        |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
        (by simp [huberLoss_apply]; norm_num)
      rcases eq_or_lt_of_le hy with rfl | hlt
      · simp [huberLoss_apply]; norm_num
      · have hy_gt : ¬ |y| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
        rw [huberLoss_apply, ite_eq_right hy_gt, abs_of_neg (by linarith)]
        simp only [Pi.neg_apply, id_eq]
        ring
    · refine (((hasDerivAt_pow 2 (-1 : ℝ)).div_const 2).congr_deriv (by norm_num)).hasDerivWithinAt
        |>.congr_of_eventuallyEq ?_ (by simp [huberLoss_apply])
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [eventually_lt_nhds (by norm_num : (-1 : ℝ) < 1)] with y hy hyge
      rw [huberLoss_apply, ite_eq_left (abs_le.mpr ⟨hyge, hy.le⟩)]
  · rcases lt_trichotomy x 1 with hltR | heqR | hgtR
    · have hval : max (-1) (min 1 x) = x := by
        rw [min_eq_right hltR.le, max_eq_right hgtL.le]
      rw [hval]
      refine (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [(eventually_gt_nhds hgtL).and (eventually_lt_nhds hltR)] with y hy
      rw [huberLoss_apply, ite_eq_left (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)]
    · subst heqR
      have hval : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
      rw [hval]
      refine hjoin ?_ ?_
      · refine (((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).congr_deriv (by norm_num)).hasDerivWithinAt
          |>.congr_of_eventuallyEq ?_ (by simp [huberLoss_apply])
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 1)] with y hy hyle
        rw [huberLoss_apply, ite_eq_left (abs_le.mpr ⟨hy.le, hyle⟩)]
      · refine ((hasDerivAt_id (1 : ℝ)).sub_const (1 / 2 : ℝ)).hasDerivWithinAt
          |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
          (by simp [huberLoss_apply]; norm_num)
        rcases eq_or_lt_of_le hy with rfl | hlt
        · simp [huberLoss_apply]; norm_num
        · have hy_gt : ¬ |y| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
          rw [huberLoss_apply, ite_eq_right hy_gt, abs_of_pos (by linarith)]
          simp only [id_eq]
          ring
    · have hval : max (-1) (min 1 x) = 1 := by
        rw [min_eq_left hgtR.le, max_eq_right (by linarith)]
      rw [hval]
      refine ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgtR] with y hy
      have hy_gt : ¬ |y| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      rw [huberLoss_apply, ite_eq_right hy_gt, abs_of_pos (by linarith)]
      simp only [id_eq]
      ring

private lemma hasDerivAt_expected_huberLoss_zero :
    HasDerivAt (fun μ : ℝ ↦ ∫ x, huberLoss 1 (x - μ) ∂gaussianReal 0 1) 0 0 := by
  let g : ℝ → ℝ := fun μ ↦ ∫ x, huberLoss 1 (x - μ) ∂gaussianReal 0 1
  let F' : ℝ → ℝ → ℝ := fun μ x ↦ -(max (-1) (min 1 (x - μ)))
  have hloss := isMEstimatorLoss_huberLoss zero_lt_one
  have hF_meas : ∀ᶠ μ in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ huberLoss 1 (x - μ)) (gaussianReal 0 1) :=
    Eventually.of_forall fun μ ↦
      (hloss.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ huberLoss 1 (x - 0)) (gaussianReal 0 1) := by
    have hbound : Integrable (fun x : ℝ ↦ (1 ^ 2 / 2) + 1 * |x|) (gaussianReal 0 1) :=
      (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul 1)
    refine hbound.mono'
      (hloss.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hloss.nonneg x)]
    exact hloss.le_rhoStar_add_mul_abs x
  have hF'_meas : AEStronglyMeasurable (F' 0) (gaussianReal 0 1) :=
    (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))).neg
      |>.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂gaussianReal 0 1, ∀ μ ∈ Metric.ball (0 : ℝ) 1, ‖F' μ x‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun x μ _ ↦ by
      dsimp only [F']
      rw [norm_neg, Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h_diff : ∀ᵐ x ∂gaussianReal 0 1, ∀ μ ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun m ↦ huberLoss 1 (x - m)) (F' μ x) μ :=
    ae_of_all _ fun x μ _ ↦ by
      have h1 := (hasDerivAt_huberLoss_one (x - μ)).comp μ ((hasDerivAt_id μ).const_sub x)
      simpa only [F', Function.comp_def, mul_neg, mul_one] using h1
  obtain ⟨_, hderiv_d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const (1 : ℝ)) h_diff
  have heven : ∀ μ : ℝ, g (-μ) = g μ := fun μ ↦ by
    have hneg_law : HasLaw (-id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
      simpa using gaussianReal_neg (HasLaw.id (μ := gaussianReal 0 1))
    dsimp only [g]
    have hcomp : ∫ x, huberLoss 1 (-x - (-μ)) ∂gaussianReal 0 1 =
        ∫ x, huberLoss 1 (x - (-μ)) ∂gaussianReal 0 1 := by
      have hmeas_g : AEStronglyMeasurable (fun x : ℝ ↦ huberLoss 1 (x - (-μ)))
          (gaussianReal 0 1) :=
        (hloss.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      simpa [Function.comp_def] using hneg_law.integral_comp hmeas_g
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have harg : -x - (-μ) = -(x - μ) := by ring
    rw [harg, hloss.even]
  have hderiv_neg : HasDerivAt g (-(∫ x, F' 0 x ∂gaussianReal 0 1)) 0 := by
    have h0 : HasDerivAt g (∫ x, F' 0 x ∂gaussianReal 0 1) (-0) := by
      simpa only [neg_zero] using hderiv_d
    have h1 := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hfun : (g ∘ Neg.neg) = g := funext heven
    rw [hfun] at h1
    simpa only [mul_neg, mul_one] using h1
  have hd_zero : ∫ x, F' 0 x ∂gaussianReal 0 1 = 0 := by
    have huniq := hderiv_d.unique hderiv_neg
    linarith
  rwa [hd_zero] at hderiv_d

private lemma integrable_huberLoss_sub_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ huberLoss 1 (x - c)) (gaussianReal 0 1) := by
  have hloss := isMEstimatorLoss_huberLoss zero_lt_one
  have hbound : Integrable (fun x : ℝ ↦ (1 ^ 2 / 2) + 1 * (|x| + |c|)) (gaussianReal 0 1) :=
    (integrable_const _).add (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).add
      (integrable_const _)).const_mul 1)
  refine hbound.mono'
    (hloss.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hloss.nonneg _)]
  have htri : |x - c| ≤ |x| + |c| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-c)
  linarith [hloss.le_rhoStar_add_mul_abs (x - c)]

private lemma abs_huberLoss_one_sub_le (a b : ℝ) :
    |huberLoss 1 a - huberLoss 1 b| ≤ |a - b| := by
  have h1 := (lipschitzWith_huberLoss zero_le_one).dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq] at h1
  exact h1.trans_eq (one_mul _)

private lemma abs_integral_huberLoss_sub_le (μ c : ℝ) :
    |∫ x, huberLoss 1 (x - μ) ∂gaussianReal 0 1 -
      ∫ x, huberLoss 1 (x - c) ∂gaussianReal 0 1| ≤ |μ - c| := by
  rw [← integral_sub (integrable_huberLoss_sub_gaussianReal μ)
    (integrable_huberLoss_sub_gaussianReal c)]
  refine (norm_integral_le_integral_norm fun x : ℝ ↦
      huberLoss 1 (x - μ) - huberLoss 1 (x - c)).trans ?_
  have hpt_le : ∀ x : ℝ, ‖huberLoss 1 (x - μ) - huberLoss 1 (x - c)‖ ≤ |μ - c| := fun x ↦ by
    rw [Real.norm_eq_abs]
    have h1 := abs_huberLoss_one_sub_le (x - μ) (x - c)
    have harg : (x - μ) - (x - c) = -(μ - c) := by ring
    rwa [harg, abs_neg] at h1
  have hint_sub : Integrable (fun x : ℝ ↦ huberLoss 1 (x - μ) - huberLoss 1 (x - c))
      (gaussianReal 0 1) :=
    (integrable_huberLoss_sub_gaussianReal μ).sub (integrable_huberLoss_sub_gaussianReal c)
  have h1 : ∫ x, ‖huberLoss 1 (x - μ) - huberLoss 1 (x - c)‖ ∂gaussianReal 0 1 ≤
      ∫ _ : ℝ, (|μ - c| : ℝ) ∂gaussianReal 0 1 :=
    integral_mono hint_sub.norm (integrable_const _) hpt_le
  simpa using h1

private def witnessAvgHuberLoss (n : ℕ) (ω : Fin n → ℝ) (μ : ℝ) : ℝ :=
  ((witnessZeta n).card : ℝ)⁻¹ * ∑ i ∈ witnessZeta n,
    huberLoss 1 (witnessNonRedescErrors n ω i - μ)

private def witnessExpHuberLoss (μ : ℝ) : ℝ :=
  ∫ x, huberLoss 1 (x - μ) ∂gaussianReal 0 1

private lemma hindep_witnessNonRedescErrors (n : ℕ) :
    iIndepFun (fun (i : witnessZeta n) ω ↦ witnessNonRedescErrors n ω i.1) (witnessProb n) := by
  have heq : (fun (i : witnessZeta n) (ω : Fin n → ℝ) ↦ witnessNonRedescErrors n ω i.1) =
      fun (i : witnessZeta n) (ω : Fin n → ℝ) ↦ ω i.1 := by
    ext i ω
    simp [witnessNonRedescErrors, i.2]
  rw [heq]
  exact (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1) (fun _ ↦ aemeasurable_id)).precomp
    Subtype.val_injective

private lemma hLaw_witnessNonRedescErrors (n : ℕ) (i : witnessZeta n) :
    HasLaw (fun ω ↦ witnessNonRedescErrors n ω i.1) (gaussianReal 0 1) (witnessProb n) := by
  have heq : (fun ω : Fin n → ℝ ↦ witnessNonRedescErrors n ω i.1) = fun ω ↦ ω i.1 := by
    ext ω
    simp [witnessNonRedescErrors, i.2]
  rw [heq]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i.1).hasLaw

private lemma witnessAvgHuberLoss_tendstoInProb (c : ℝ) :
    TendstoInProb witnessProb (fun n ω ↦ witnessAvgHuberLoss n ω c) (witnessExpHuberLoss c) := by
  have : ∀ n, IsProbabilityMeasure (witnessProb n) := isProbabilityMeasure_witnessProb
  have hloss := isMEstimatorLoss_huberLoss zero_lt_one
  let g : ℝ → ℝ := fun x ↦ huberLoss 1 (x - c)
  have hg_meas : Measurable g :=
    (hloss.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hg_memLp : MemLp g 2 (gaussianReal 0 1) := by
    have h1 : MemLp (fun _ : ℝ ↦ (1 ^ 2 / 2) + 1 * |c|) 2 (gaussianReal 0 1) := memLp_const _
    have h2 : MemLp (fun x : ℝ ↦ 1 * |x|) 2 (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm).const_mul 1
    refine (h1.add h2).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hloss.nonneg _), Pi.add_apply]
    have htri : |x - c| ≤ |x| + |c| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-c)
    linarith [hloss.le_rhoStar_add_mul_abs (x - c)]
  set μg : ℝ := ∫ x, g x ∂gaussianReal 0 1
  set v : ℝ := Var[g; gaussianReal 0 1]
  intro η hη
  have hbound : ∀ᶠ n in atTop,
      witnessProb n {ω | η ≤ |witnessAvgHuberLoss n ω c - witnessExpHuberLoss c|} ≤
        ENNReal.ofReal (v / (((witnessZeta n).card : ℝ) * η ^ 2)) := by
    filter_upwards [isContaminationIndexSeq_witnessZeta.eventually_nonempty] with n hne
    have hcard_pos : (0 : ℝ) < ((witnessZeta n).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    let X : witnessZeta n → (Fin n → ℝ) → ℝ := fun i ω ↦ g (witnessNonRedescErrors n ω i.1)
    have hX_memLp : ∀ i : witnessZeta n, MemLp (X i) 2 (witnessProb n) :=
      fun i ↦ (hLaw_witnessNonRedescErrors n i).memLp_comp hg_memLp
    have hX_int : ∀ i : witnessZeta n, Integrable (X i) (witnessProb n) :=
      fun i ↦ (hX_memLp i).integrable one_le_two
    have hX_mean : ∀ i : witnessZeta n, (witnessProb n)[X i] = μg := fun i ↦ by
      simpa only [X, Function.comp_def] using
        (hLaw_witnessNonRedescErrors n i).integral_comp hg_meas.aestronglyMeasurable
    have hX_var : ∀ i : witnessZeta n, Var[X i; witnessProb n] = v := fun i ↦ by
      have hmap := variance_map (μ := witnessProb n) (X := g)
        (Y := fun ω ↦ witnessNonRedescErrors n ω i.1)
        ((hLaw_witnessNonRedescErrors n i).map_eq.symm ▸ hg_meas.aemeasurable)
        (hLaw_witnessNonRedescErrors n i).aemeasurable
      rw [(hLaw_witnessNonRedescErrors n i).map_eq] at hmap
      exact hmap.symm
    have hX_indep : iIndepFun X (witnessProb n) :=
      (hindep_witnessNonRedescErrors n).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    let S : (Fin n → ℝ) → ℝ := fun ω ↦ ((witnessZeta n).card : ℝ)⁻¹ * ∑ i : witnessZeta n, X i ω
    have hS_eq : S = fun ω ↦ witnessAvgHuberLoss n ω c := by
      ext ω
      simp only [S, X, witnessAvgHuberLoss, g]
      congr 1
      exact Finset.sum_coe_sort (witnessZeta n)
        (fun i ↦ huberLoss 1 (witnessNonRedescErrors n ω i - c))
    have hsum_memLp : MemLp (fun ω ↦ ∑ i : witnessZeta n, X i ω) 2 (witnessProb n) :=
      memLp_finsetSum Finset.univ fun i _ ↦ hX_memLp i
    have hS_memLp : MemLp S 2 (witnessProb n) := hsum_memLp.const_mul ((witnessZeta n).card : ℝ)⁻¹
    have hS_mean : (witnessProb n)[S] = μg := by
      have hsum_int : (witnessProb n)[fun ω ↦ ∑ i : witnessZeta n, X i ω] =
          ∑ i : witnessZeta n, (witnessProb n)[X i] :=
        integral_finsetSum Finset.univ fun i _ ↦ hX_int i
      change ∫ ω, ((witnessZeta n).card : ℝ)⁻¹ * ∑ i : witnessZeta n, X i ω ∂(witnessProb n) = μg
      rw [integral_const_mul, hsum_int]
      simp only [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hcard_pos.ne' μg
    have hS_var : Var[S; witnessProb n] = v / ((witnessZeta n).card : ℝ) := by
      have hS_fun : S = fun ω ↦ ((witnessZeta n).card : ℝ)⁻¹ * (∑ i : witnessZeta n, X i) ω := by
        ext ω; simp [S]
      rw [hS_fun, variance_const_mul,
        IndepFun.variance_sum (fun i _ ↦ hX_memLp i)
          (fun i _ j _ hij ↦ hX_indep.indepFun hij)]
      simp only [hX_var, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    have hcheb := meas_ge_le_variance_div_sq hS_memLp hη
    have hμg_eq : μg = witnessExpHuberLoss c := rfl
    rw [hS_mean, hS_var, div_div, hS_eq, hμg_eq] at hcheb
    exact hcheb
  have hlim_real : Tendsto (fun n ↦ v / (((witnessZeta n).card : ℝ) * η ^ 2)) atTop (𝓝 0) := by
    have hdenom : Tendsto (fun n ↦ ((witnessZeta n).card : ℝ) * η ^ 2) atTop atTop :=
      isContaminationIndexSeq_witnessZeta.tendsto_card_real.atTop_mul_const (sq_pos_of_pos hη)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hdenom).const_mul v
  have hlim_enn : Tendsto (fun n ↦ ENNReal.ofReal (v / (((witnessZeta n).card : ℝ) * η ^ 2)))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ bot_le) hbound

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma huberLoss_expected_unif_ball {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ witnessProb n {ω | ∃ μ ∈ Metric.ball (0 : ℝ) 1,
      η ≤ |witnessAvgHuberLoss n ω μ - witnessExpHuberLoss μ|}) atTop (𝓝 0) := by
  let N : ℕ := Nat.ceil (4 / η) + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_gt : 4 / η < (N : ℝ) := by
    have h1 : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / η) : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 / η) < N)
    linarith
  let grid : Finset ℝ :=
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun k : ℤ ↦ (k : ℝ) / (N : ℝ))
  have hsub (n : ℕ) :
      {ω | ∃ μ ∈ Metric.ball (0 : ℝ) 1,
        η ≤ |witnessAvgHuberLoss n ω μ - witnessExpHuberLoss μ|} ⊆
      ⋃ c ∈ grid, {ω | η / 3 ≤ |witnessAvgHuberLoss n ω c - witnessExpHuberLoss c|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rcases hω with ⟨μ, hμ_ball, hμ_ge⟩
    have hμ_abs : |μ| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hμ_ball
    let k : ℤ := ⌊μ * (N : ℝ)⌋
    have hk_bounds : -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := by
      refine ⟨Int.le_floor.mpr ?_, ?_⟩
      · push_cast
        nlinarith [(abs_lt.mp hμ_abs).1]
      · have hlt : (k : ℝ) < (N : ℝ) + 1 := by
          have h1 : (k : ℝ) ≤ μ * (N : ℝ) := Int.floor_le _
          nlinarith [(abs_lt.mp hμ_abs).2]
        have hlt_int : k < (N : ℤ) + 1 := by exact_mod_cast hlt
        omega
    let c : ℝ := (k : ℝ) / (N : ℝ)
    have hc_grid : c ∈ grid :=
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hk_bounds, rfl⟩
    have hμc : |μ - c| < η / 4 := by
      have hfl1 : (k : ℝ) ≤ μ * (N : ℝ) := Int.floor_le _
      have hfl2 : μ * (N : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hrnd : |μ * (N : ℝ) - (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdiff_eq : μ - c = (μ * (N : ℝ) - (k : ℝ)) / (N : ℝ) := by
        dsimp only [c]
        field_simp [hN_pos.ne']
      have hdiff : |μ - c| = |μ * (N : ℝ) - (k : ℝ)| / (N : ℝ) := by
        rw [hdiff_eq, abs_div, abs_of_pos hN_pos]
      rw [hdiff]
      have h1 : |μ * (N : ℝ) - (k : ℝ)| / (N : ℝ) ≤ 1 / (N : ℝ) :=
        div_le_div_of_nonneg_right hrnd hN_pos.le
      have h2 : 1 / (N : ℝ) < η / 4 := by
        rw [div_lt_div_iff₀ hN_pos (by norm_num)]
        have hNη : 4 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN_gt
        linarith
      exact h1.trans_lt h2
    refine Set.mem_iUnion₂.mpr ⟨c, hc_grid, ?_⟩
    rw [Set.mem_ofPred_eq]
    have hint_diff : |witnessExpHuberLoss μ - witnessExpHuberLoss c| ≤ |μ - c| :=
      abs_integral_huberLoss_sub_le μ c
    by_cases hne_z : (witnessZeta n).Nonempty
    · have hh_pos : (0 : ℝ) < (witnessZeta n).card := Nat.cast_pos.mpr hne_z.card_pos
      have havg_diff : |witnessAvgHuberLoss n ω μ - witnessAvgHuberLoss n ω c| ≤ |μ - c| := by
        dsimp only [witnessAvgHuberLoss]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hh_pos.le)]
        have hsum : |∑ i ∈ witnessZeta n, (huberLoss 1 (witnessNonRedescErrors n ω i - μ) -
            huberLoss 1 (witnessNonRedescErrors n ω i - c))| ≤
            ((witnessZeta n).card : ℝ) * |μ - c| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ i ∈ witnessZeta n,
              |huberLoss 1 (witnessNonRedescErrors n ω i - μ) -
                huberLoss 1 (witnessNonRedescErrors n ω i - c)| ≤ |μ - c| := fun i _ ↦ by
            have h1 := abs_huberLoss_one_sub_le (witnessNonRedescErrors n ω i - μ)
              (witnessNonRedescErrors n ω i - c)
            have harg : (witnessNonRedescErrors n ω i - μ) -
                (witnessNonRedescErrors n ω i - c) = -(μ - c) := by ring
            rwa [harg, abs_neg] at h1
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hh_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hh_pos.ne' _)
      have htri1 : |witnessAvgHuberLoss n ω μ - witnessExpHuberLoss μ| ≤
          |witnessAvgHuberLoss n ω μ - witnessAvgHuberLoss n ω c| +
            |witnessAvgHuberLoss n ω c - witnessExpHuberLoss μ| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (witnessAvgHuberLoss n ω μ - witnessAvgHuberLoss n ω c)
            (witnessAvgHuberLoss n ω c - witnessExpHuberLoss μ)
      have htri2 : |witnessAvgHuberLoss n ω c - witnessExpHuberLoss μ| ≤
          |witnessAvgHuberLoss n ω c - witnessExpHuberLoss c| +
            |witnessExpHuberLoss μ - witnessExpHuberLoss c| := by
        rw [abs_sub_comm (witnessExpHuberLoss μ) (witnessExpHuberLoss c)]
        simpa only [sub_add_sub_cancel] using
          abs_add_le (witnessAvgHuberLoss n ω c - witnessExpHuberLoss c)
            (witnessExpHuberLoss c - witnessExpHuberLoss μ)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_z
      have hS0 (m : ℝ) : witnessAvgHuberLoss n ω m = 0 := by simp [witnessAvgHuberLoss, hne_z]
      rw [hS0 μ, zero_sub, abs_neg] at hμ_ge
      rw [hS0 c, zero_sub, abs_neg]
      have htri : |witnessExpHuberLoss μ| ≤
          |witnessExpHuberLoss c| + |witnessExpHuberLoss μ - witnessExpHuberLoss c| := by
        have h := abs_add_le (witnessExpHuberLoss c) (witnessExpHuberLoss μ - witnessExpHuberLoss c)
        rw [add_sub_cancel] at h
        exact h
      linarith
  have hsum_zero := tendsto_finset_sum_zero grid
    (fun c n ↦ witnessProb n {ω | η / 3 ≤ |witnessAvgHuberLoss n ω c - witnessExpHuberLoss c|})
    (fun c _ ↦ witnessAvgHuberLoss_tendstoInProb c (η / 3) (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ ↦ bot_le) fun n ↦ (measure_mono (hsub n)).trans (measure_biUnion_finset_le _ _)

/-! ### Joint inhabitation of main theorem hypothesis bundles -/

/-- Joint inhabitation of `IsAssumpNonConsistency` for `huberLoss 1`, `σ₀ = 3`, `lam = 4 / 5`,
and right-shifted extreme outliers `ξ = 3`. -/
theorem isAssumpNonConsistency_witness :
    IsAssumpNonConsistency witnessProb witnessNonRedescErrors (fun _ _ ↦ 3)
      witnessZeta (huberLoss 1) 3 := by
  rw [isAssumpNonConsistency_iff]
  refine ⟨fun _ _ ↦ rfl, hindep_witnessNonRedescErrors, hLaw_witnessNonRedescErrors,
    ⟨1, zero_lt_one, fun _ hη ↦ huberLoss_expected_unif_ball hη⟩,
    hasDerivAt_expected_huberLoss_zero, ⟨3, by norm_num, fun n ω hne j hj ↦ ?_⟩⟩
  simp only [witnessNonRedescErrors, hj, ↓reduceIte, hne, ↓reduceDIte]
  congr 1
  exact Finset.sup'_congr hne rfl fun i hi ↦ by simp [hi]

/-- Non-vacuity witness for `\label{theorem-bounded}`(i): on the contaminated Gaussian sample
`witnessNonRedescErrors` with `lam = 4 / 5`, `μ₀ = 2`, `σ₀ = 3`, and `huberLoss 1`, all
hypotheses of `mEstimator_bounded` hold jointly. -/
theorem witness_mEstimator_bounded_nonRedesc :
    (∀ δ > 0, ∃ B > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Fin n → ℝ),
      MeasurableSet S ∧ 1 - δ < (witnessProb n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss (huberLoss 1) (fun i ↦ 2 + 3 * witnessNonRedescErrors n ω i) 3)
          Set.univ μ → |μ| ≤ B) ∧
    (∃ μHat : (n : ℕ) → (Fin n → ℝ) → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω,
        IsMinOn (sampleLoss (huberLoss 1) (fun i ↦ 2 + 3 * witnessNonRedescErrors n ω i) 3)
          Set.univ (μHat n ω)) ∧
      BoundedInProb witnessProb μHat) := by
  have : ∀ n, IsProbabilityMeasure (witnessProb n) := isProbabilityMeasure_witnessProb
  exact mEstimator_bounded 2 (isMEstimatorLoss_huberLoss zero_lt_one) (by norm_num)
    isContaminationIndexSeq_witnessZeta measurable_witnessNonRedescErrors (fun _ ↦ measurable_const)
    (isAssumpNonConsistency_witness.toAssumpBoundedness
      (isMEstimatorLoss_huberLoss zero_lt_one) isContaminationIndexSeq_witnessZeta)
    (Or.inl ⟨zero_lt_one, by norm_num⟩)

/-- Non-vacuity witness for `\label{theorem-non-consistency}`: on the contaminated Gaussian sample
`witnessNonRedescErrors` with `lam = 4 / 5`, `μ₀ = 2`, `σ₀ = 3`, and `huberLoss 1`, all
hypotheses of `nonRedescending_mEstimator_inconsistent` hold jointly. -/
theorem witness_nonRedescending_inconsistent :
    ∃ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Fin n → ℝ),
      MeasurableSet S ∧ 1 - γ < (witnessProb n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss (huberLoss 1) (fun i ↦ 2 + 3 * witnessNonRedescErrors n ω i) 3)
          Set.univ μ → δ ≤ |μ - 2| := by
  have : ∀ n, IsProbabilityMeasure (witnessProb n) := isProbabilityMeasure_witnessProb
  exact nonRedescending_mEstimator_inconsistent 2 (isMEstimatorLoss_huberLoss zero_lt_one)
    zero_lt_one (by norm_num) isContaminationIndexSeq_witnessZeta (by norm_num)
    measurable_witnessNonRedescErrors (fun _ ↦ measurable_const)
    isAssumpNonConsistency_witness

/-- Non-vacuity witness for `\label{prop-inconsistent-scale}`: at `lam = 4 / 5`, `ϱ = 0`, `μ₀ =
2`, and `σ₀ = 3`, both
Gaussian-normalized IQR and MAD converge to strictly overestimated limits `3 < ς * 3`. -/
theorem witness_scaleEstimators_inconsistent :
    (TendstoInProb witnessProb
      (fun n ω ↦ sampleIQR normIQRConst (fun i ↦ 2 + 3 * witnessScaleErrors n ω i))
      (consistencyFactorIQR (cdf (gaussianReal 0 1)) (4 / 5) 0 * 3) ∧
      (3 : ℝ) < consistencyFactorIQR (cdf (gaussianReal 0 1)) (4 / 5) 0 * 3) ∧
    (TendstoInProb witnessProb
      (fun n ω ↦ sampleMAD normMADConst (fun i ↦ 2 + 3 * witnessScaleErrors n ω i))
      (consistencyFactorMAD (cdf (gaussianReal 0 1)) (4 / 5) 0 * 3) ∧
      (3 : ℝ) < consistencyFactorMAD (cdf (gaussianReal 0 1)) (4 / 5) 0 * 3) := by
  have : ∀ n, IsProbabilityMeasure (witnessProb n) := isProbabilityMeasure_witnessProb
  have hindep : ∀ n, iIndepFun (fun (i : witnessZeta n) ω ↦ witnessScaleErrors n ω i.1)
      (witnessProb n) := fun n ↦ by
    have heq : (fun (i : witnessZeta n) (ω : Fin n → ℝ) ↦ witnessScaleErrors n ω i.1) =
        fun (i : witnessZeta n) (ω : Fin n → ℝ) ↦ ω i.1 := by
      ext i ω
      simp [witnessScaleErrors, i.2]
    rw [heq]
    exact (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1) (fun _ ↦ aemeasurable_id)).precomp
      Subtype.val_injective
  have hLaw : ∀ n (i : witnessZeta n),
      HasLaw (fun ω ↦ witnessScaleErrors n ω i.1) (gaussianReal 0 1) (witnessProb n) :=
    fun n i ↦ by
      have heq : (fun ω : Fin n → ℝ ↦ witnessScaleErrors n ω i.1) = fun ω ↦ ω i.1 := by
        ext ω
        simp [witnessScaleErrors, i.2]
      rw [heq]
      exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i.1).hasLaw
  have hext : ∀ n ω, ∀ hne : (witnessZeta n).Nonempty, ∀ j ∉ witnessZeta n,
      (witnessZeta n).sup' hne (fun i ↦ |witnessScaleErrors n ω i|) <
        |witnessScaleErrors n ω j| := fun n ω hne j hj ↦ by
    have hsup : (witnessZeta n).sup' hne (fun i ↦ |witnessScaleErrors n ω i|) =
        (witnessZeta n).sup' hne (fun k ↦ |ω k|) :=
      Finset.sup'_congr hne rfl fun i hi ↦ by simp [witnessScaleErrors, hi]
    rw [hsup]
    simp only [witnessScaleErrors, hj, ↓reduceIte, hne, ↓reduceDIte]
    have hnn : 0 ≤ (witnessZeta n).sup' hne (fun k ↦ |ω k|) := by
      obtain ⟨i₀, hi₀⟩ := hne
      exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |ω k|) hi₀)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hleft : TendstoInProb witnessProb (fun (n : ℕ) ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ witnessZeta n,
        if witnessScaleErrors n ω j < 0 then (1 : ℝ) else 0) 0 := by
    have hzero : ∀ (n : ℕ) (ω : Fin n → ℝ), (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ witnessZeta n,
        (if witnessScaleErrors n ω j < 0 then (1 : ℝ) else 0) = 0 := fun n ω ↦ by
      have hsum : ∑ j ∈ Finset.univ \ witnessZeta n,
          (if witnessScaleErrors n ω j < 0 then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_not : j ∉ witnessZeta n := (Finset.mem_sdiff.mp hj).2
        simp only [witnessScaleErrors, hj_not, ↓reduceIte]
        split_ifs with hne hlt
        · have hnn : 0 ≤ (witnessZeta n).sup' hne (fun k ↦ |ω k|) := by
            obtain ⟨i₀, hi₀⟩ := hne
            exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |ω k|) hi₀)
          linarith
        · rfl
        · linarith
        · rfl
      rw [hsum, mul_zero]
    exact (tendstoInProb_const witnessProb 0).congr'
      (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ (hzero n ω).symm)
  exact ⟨sampleIQR_tendstoInProb_gaussianReal (by norm_num) isContaminationIndexSeq_witnessZeta
      (by norm_num) (by norm_num) hindep hLaw hext le_rfl (by norm_num) hleft,
    sampleMAD_tendstoInProb_gaussianReal (by norm_num) isContaminationIndexSeq_witnessZeta
      (by norm_num) hindep hLaw hext le_rfl (by norm_num) hleft⟩

end Papers.arxiv_2502_09145
