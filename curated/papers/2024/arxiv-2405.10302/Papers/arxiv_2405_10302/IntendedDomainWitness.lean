module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawei Ge, Debarghya Mukherjee, Jianqing
   Fan, "Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift",
   arXiv:2405.10302 (v1), https://arxiv.org/abs/2405.10302. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10302.DensityRatioWidth
public import Papers.arxiv_2405_10302.DensityRatioCoverage
public import Papers.arxiv_2405_10302.OptimalTransport

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous Intended-Domain Non-Vacuity Witnesses (`arXiv:2405.10302v1`)

Explicit, non-degenerate, continuous probability-measure models on $\mathbb{R} \times \mathbb{R}$
jointly inhabiting every custom predicate and verifying the hypotheses of all main theorems across
Sections 2 and 3 of Ge, Mukherjee, and Fan (`arXiv:2405.10302v1`), *Optimal Aggregation of
Prediction Intervals under Unsupervised Domain Shift*:

## Main declarations

- **Continuous conditional response law** (`Y^2 ~ Uniform[0, 1]`): `witnessCondMeasure`,
  `isProbabilityMeasure_witnessCondMeasure`, `witnessCondMeasure_mean_zero`,
  `witnessCondMeasure_sq_interval`, `witnessCondMeasure_ae_sq_lt_one`,
  `witnessCondMeasure_sq_eq_zero`.
- **Bounded density-ratio covariate shift** (`w₀(x) = 1/2 + x` on `[0, 1]`): `witnessX_S`,
  `witnessW0`, `witnessP_S`, `witnessP_T`, `witness_isCovariateShift`, `witnessClass`,
  `witness_isPopSqOracle`, `witness_thm_width_known_mean`, `witness_thm_PI_coverage`,
  `witness_lem_shrinkage_joint`, and `witness_lem_shrinkage_tendsto_one`.
- **Unbounded-density-ratio measure transport** (`T₀(x) = x + 1` mapping `[0, 1]` onto `[1, 2]`):
  `witnessT0`, `witnessOT_X_T`, `witnessOT_X_S`, `witnessOT_P_S`, `witnessOT_P_T`,
  `witnessOT_not_isCovariateShift`, `witness_isTransportShift`, `witness_hasCondSqLipschitzCDF`,
  `witnessOTCand`, `witnessOTClass`, `witnessOTClass_subset_modelAggClass`,
  `witness_modelAggClass_mem`, `witness_thm_width_OT`, `witness_lem_lambda_less_1_tail_bound`,
  and `witness_thm_OT_alpha_joint`.

## Source correspondence

Instantiates all assumptions, algorithms, and theorem hypotheses of `Density_ratio_3.tex:11-142`
and `OT_2.tex:11-125` (`arXiv:2405.10302v1`) on concrete continuous probability spaces.

See `README.md ## Formalization Notes` for formalization notes on the paper statements.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_10302

public section

/-! ### 0. Shared Parametric-Chain & Integral Helpers -/

section Helpers

private lemma measureReal_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (hst : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae hst)

private lemma integral_Icc_abs_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ y in Icc a b, |y| ∂volume = (b ^ 2 - a ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcongr : Set.EqOn (fun y : ℝ ↦ |y|) id (Set.uIcc a b) := fun y hy ↦ by
    rw [Set.uIcc_of_le hab] at hy
    exact abs_of_nonneg (ha.trans hy.1)
  rw [intervalIntegral.integral_congr hcongr]
  exact integral_id

private lemma integral_Icc_abs_of_nonpos {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    ∫ y in Icc a b, |y| ∂volume = (a ^ 2 - b ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcongr : Set.EqOn (fun y : ℝ ↦ |y|) (fun y : ℝ ↦ -y) (Set.uIcc a b) := fun y hy ↦ by
    rw [Set.uIcc_of_le hab] at hy
    exact abs_of_nonpos (hy.2.trans hb)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_id]
  ring

private lemma paperRademacher_le_abs {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {m : ℕ} {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ M) :
    paperRademacher m P ℱ ≤ absPopulationRademacherComplexity (Fin m) P ℱ := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [paperRademacher_def,
    populationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hbdd hlim,
    absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hbdd hlim,
    populationRademacherComplexity_def, absPopulationRademacherComplexity_def]
  refine integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf)) hM
      (fun f hf ↦ hbdd f (hsub hf)))
    (integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf)) hM
      (fun f hf ↦ hbdd f (hsub hf)))
    fun x ↦ ?_
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x,
    ← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
  exact empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    ⟨M, fun f hf i ↦ hbdd f hf (x i)⟩

private lemma paperRademacher_nonneg_of_bdd {α : Type*} [MeasurableSpace α] (P : Measure α)
    {m : ℕ} {ℱ : Set (α → ℝ)} {M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ M) :
    0 ≤ paperRademacher m P ℱ := by
  rw [paperRademacher_def, populationRademacherComplexity_def]
  exact integral_nonneg fun x ↦
    empiricalRademacherComplexity_nonneg ⟨M, fun f hf i ↦ hbdd f hf (x i)⟩

private lemma paramClass_hasCountablePointwiseDense (φ : ℝ → ℝ) :
    HasCountablePointwiseDense
      {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * φ x} := by
  let Φ : ℝ → ℝ → ℝ := fun c x ↦ 1 + c * φ x
  have himg : Φ '' Icc (0 : ℝ) 1 =
      {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * φ x} := by
    ext f; simp [Φ, eq_comm]
  rw [← himg]
  exact hasCountablePointwiseDense_image_of_continuous (Icc (0 : ℝ) 1) Φ fun x ↦
    continuous_const.add (continuous_id.mul continuous_const)

private lemma paramClass_mem_bounds {φ : ℝ → ℝ} {K : ℝ}
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ K) {f : ℝ → ℝ}
    (hf : f ∈ {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * φ x}) (x : ℝ) :
    1 ≤ f x ∧ f x ≤ 1 + K := by
  rcases hf with ⟨c, ⟨hc0, hc1⟩, rfl⟩
  have h1 : 0 ≤ c * φ x := mul_nonneg hc0 (hφ x).1
  have h2 : c * φ x ≤ K := by nlinarith [(hφ x).1, (hφ x).2]
  exact ⟨by linarith, by linarith⟩

private lemma paramClass_paperRademacher_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ K) :
    paperRademacher m P {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * φ x} ≤
      48 * (1 + K) / √(m : ℝ) := by
  let ℱ : Set (ℝ → ℝ) := {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * φ x}
  have hsep := paramClass_hasCountablePointwiseDense φ
  have hmeas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨c, _, rfl⟩
    exact (continuous_const.add (continuous_const.mul hφ_cont)).measurable
  have hIcc : ∀ f ∈ ℱ, ∀ x, f x ∈ Icc (0 : ℝ) (1 + K) := fun f hf x ↦
    ⟨by linarith [(paramClass_mem_bounds hφ hf x).1], (paramClass_mem_bounds hφ hf x).2⟩
  have hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ 1 + K := fun f hf x ↦
    abs_le.mpr ⟨by linarith [(hIcc f hf x).1], (hIcc f hf x).2⟩
  have hchain : ∀ f ∈ ℱ, ∀ g ∈ ℱ, (∀ x, f x ≤ g x) ∨ (∀ x, g x ≤ f x) := by
    rintro _ ⟨c₁, _, rfl⟩ _ ⟨c₂, _, rfl⟩
    rcases le_total c₁ c₂ with h12 | h21
    · exact Or.inl fun x ↦ by dsimp only; gcongr; exact (hφ x).1
    · exact Or.inr fun x ↦ by dsimp only; gcongr; exact (hφ x).1
  exact (paperRademacher_le_abs P hsep hmeas (by linarith) hbdd).trans
    (absPopulationRademacherComplexity_antitone_le P hm hsep hmeas (by linarith) hIcc hchain)

private lemma hingeLoss_mono {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b) :
    hingeLoss δ a ≤ hingeLoss δ b := by
  rw [hingeLoss_def, hingeLoss_def]
  exact max_le_max le_rfl (by gcongr)

private lemma exp_neg_three_lt_one_div_eight : Real.exp (-3) < 1 / 8 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num)
    have he3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hexp3

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log zero_lt_two h2

end Helpers

/-! ### 1. Symmetric Continuous Conditional Response Law (`Y^2 ~ Uniform[0, 1]`) -/

/-- Symmetric continuous conditional response law on `[-1, 1]` with Lebesgue density `y ↦ |y|`,
so that `Y^2 ~ Uniform[0, 1]` and `E[Y] = 0`. -/
def witnessCondMeasure : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun y ↦ ENNReal.ofReal |y|)

lemma witnessCondMeasure_def :
    witnessCondMeasure =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun y ↦ ENNReal.ofReal |y|) := by rfl

private lemma witnessCondMeasure_real_le_integral_abs {s : Set ℝ} (hs : MeasurableSet s)
    (hint : IntegrableOn (fun y : ℝ ↦ |y|) s volume) :
    witnessCondMeasure.real s ≤ ∫ y in s, |y| ∂volume := by
  rw [witnessCondMeasure_def, measureReal_def, withDensity_apply _ hs]
  have hle :
      ∫⁻ y in s, ENNReal.ofReal |y| ∂(volume.restrict (Icc (-1 : ℝ) 1)) ≤
        ∫⁻ y in s, ENNReal.ofReal |y| ∂volume :=
    lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self s) le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ abs_nonneg y)] at hle
  have hnonneg : 0 ≤ ∫ y in s, |y| ∂volume := setIntegral_nonneg hs fun y _ ↦ abs_nonneg y
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hnonneg)

/-- `witnessCondMeasure` is a probability measure. -/
theorem isProbabilityMeasure_witnessCondMeasure : IsProbabilityMeasure witnessCondMeasure := by
  refine ⟨?_⟩
  rw [witnessCondMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (fun y : ℝ ↦ |y|) (Icc (-1 : ℝ) 1) volume :=
    continuous_abs.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ abs_nonneg y)]
  have hval : ∫ y in Icc (-1 : ℝ) 1, |y| ∂volume = 1 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (-1 : ℝ)) (b := 0) (c := 1) (μ := volume)
      (continuous_abs.intervalIntegrable (-1) 0) (continuous_abs.intervalIntegrable 0 1)
    rw [← hsplit]
    have hL : ∫ y in (-1 : ℝ)..0, |y| = 1 / 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        ← integral_Icc_eq_integral_Ioc,
        integral_Icc_abs_of_nonpos (by norm_num) le_rfl]
      norm_num
    have hR : ∫ y in (0 : ℝ)..1, |y| = 1 / 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc,
        integral_Icc_abs_of_nonneg le_rfl (by norm_num)]
      norm_num
    linarith
  rw [hval, ENNReal.ofReal_one]

local instance instProbWitnessCondMeasure : IsProbabilityMeasure witnessCondMeasure :=
  isProbabilityMeasure_witnessCondMeasure

/-- Conditional mean symmetry: `∫ y, y ∂witnessCondMeasure = 0`. -/
theorem witnessCondMeasure_mean_zero : ∫ y, y ∂witnessCondMeasure = 0 := by
  rw [witnessCondMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal continuous_abs.aemeasurable
      (ae_of_all _ fun y ↦ abs_nonneg y)]
  simp_rw [smul_eq_mul]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun y : ℝ ↦ |y| * y) := continuous_abs.mul continuous_id
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (-1 : ℝ)) (b := 0) (c := 1) (μ := volume)
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)
  rw [← hsplit]
  have hL : ∫ y in (-1 : ℝ)..0, |y| * y = -(1 / 3 : ℝ) := by
    have hcongr : Set.EqOn (fun y : ℝ ↦ |y| * y) (fun y : ℝ ↦ -(y ^ 2)) (Set.uIcc (-1) 0) :=
      fun y hy ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
        dsimp only
        rw [abs_of_nonpos hy.2, neg_mul, ← sq]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_pow]
    norm_num
  have hR : ∫ y in (0 : ℝ)..1, |y| * y = 1 / 3 := by
    have hcongr : Set.EqOn (fun y : ℝ ↦ |y| * y) (fun y : ℝ ↦ y ^ 2) (Set.uIcc 0 1) :=
      fun y hy ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        dsimp only
        rw [abs_of_nonneg hy.1, ← sq]
    rw [intervalIntegral.integral_congr hcongr, integral_pow]
    norm_num
  linarith

/-- Almost surely under `witnessCondMeasure`, `y ^ 2 < 1`. -/
theorem witnessCondMeasure_ae_sq_lt_one : ∀ᵐ y ∂witnessCondMeasure, y ^ 2 < 1 := by
  rw [ae_iff]
  have hbase : (volume.restrict (Icc (-1 : ℝ) 1)) {y : ℝ | ¬ y ^ 2 < 1} = 0 := by
    have hm : MeasurableSet {y : ℝ | ¬ y ^ 2 < 1} :=
      (measurableSet_lt (measurable_id.pow_const 2) measurable_const).compl
    rw [Measure.restrict_apply hm]
    refine measure_mono_null (t := ({-1, 1} : Set ℝ)) (fun y ⟨h1, h2⟩ ↦ ?_)
      (((Set.finite_singleton (1 : ℝ)).insert (-1)).measure_zero volume)
    have hsq1 : y ^ 2 = 1 := le_antisymm
      (by nlinarith [h2.1, h2.2]) (not_lt.mp h1)
    rcases sq_eq_one_iff.mp hsq1 with rfl | rfl <;> simp
  rw [witnessCondMeasure_def]
  exact withDensity_absolutelyContinuous _ _ hbase

/-- Uniform Lipschitz CDF bound for `Y^2` under `witnessCondMeasure`:
`witnessCondMeasure.real {y | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤ b - a` for `0 ≤ a ≤ b`. -/
theorem witnessCondMeasure_sq_interval : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    witnessCondMeasure.real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤ b - a := by
  intro a b ha hab
  rcases le_or_gt 1 a with h1a | ha1
  · have hsub : {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ⊆ {y : ℝ | ¬ y ^ 2 < 1} := fun y hy ↦
      not_lt.mpr (h1a.trans hy.1)
    have hnull : witnessCondMeasure {y : ℝ | ¬ y ^ 2 < 1} = 0 :=
      ae_iff.mp witnessCondMeasure_ae_sq_lt_one
    have h0 : witnessCondMeasure.real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} = 0 := by
      rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
    linarith
  · let b' : ℝ := min 1 b
    have hb'_nn : 0 ≤ b' := le_min zero_le_one (ha.trans hab)
    have hab' : a ≤ b' := le_min ha1.le hab
    have hsq_ab' : √a ≤ √b' := Real.sqrt_le_sqrt hab'
    have hae_sub : {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤ᵐ[witnessCondMeasure]
        (Icc (-√b') (-√a) ∪ Icc (√a) (√b') : Set ℝ) := by
      filter_upwards [witnessCondMeasure_ae_sq_lt_one] with y hy1 ⟨hya, hyb⟩
      have hyb' : y ^ 2 ≤ b' := le_min hy1.le hyb.le
      have habs_lo : √a ≤ |y| := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hya
      have habs_hi : |y| ≤ √b' := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hyb'
      rcases le_total 0 y with hy0 | hy0
      · exact Or.inr ⟨habs_lo.trans_eq (abs_of_nonneg hy0),
          (abs_of_nonneg hy0).symm.trans_le habs_hi⟩
      · exact Or.inl ⟨by linarith [(abs_of_nonpos hy0).symm.trans_le habs_hi],
          by linarith [habs_lo.trans_eq (abs_of_nonpos hy0)]⟩
    have h1 : witnessCondMeasure.real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤
        witnessCondMeasure.real (Icc (-√b') (-√a)) +
          witnessCondMeasure.real (Icc (√a) (√b')) :=
      (measureReal_mono_ae hae_sub).trans (measureReal_union_le _ _)
    have hL : witnessCondMeasure.real (Icc (-√b') (-√a)) ≤ (b' - a) / 2 := by
      refine (witnessCondMeasure_real_le_integral_abs measurableSet_Icc
        continuous_abs.continuousOn.integrableOn_Icc).trans ?_
      rw [integral_Icc_abs_of_nonpos (by linarith) (by linarith [Real.sqrt_nonneg a])]
      rw [neg_sq, neg_sq, Real.sq_sqrt hb'_nn, Real.sq_sqrt ha]
    have hR : witnessCondMeasure.real (Icc (√a) (√b')) ≤ (b' - a) / 2 := by
      refine (witnessCondMeasure_real_le_integral_abs measurableSet_Icc
        continuous_abs.continuousOn.integrableOn_Icc).trans ?_
      rw [integral_Icc_abs_of_nonneg (Real.sqrt_nonneg a) hsq_ab']
      rw [Real.sq_sqrt hb'_nn, Real.sq_sqrt ha]
    have hmin_le : b' ≤ b := min_le_right 1 b
    linarith

/-- Atomlessness of `y ↦ y ^ 2` under `witnessCondMeasure`. -/
theorem witnessCondMeasure_sq_eq_zero :
    ∀ c : ℝ, 0 ≤ c → witnessCondMeasure.real {y : ℝ | y ^ 2 = c} = 0 := by
  intro c hc
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  have hsub : {y : ℝ | y ^ 2 = c} ⊆ {y : ℝ | c ≤ y ^ 2 ∧ y ^ 2 < c + ε} := fun y hy ↦ by
    simp only [mem_ofPred_eq] at hy ⊢
    exact ⟨hy.symm.le, by linarith⟩
  calc witnessCondMeasure.real {y : ℝ | y ^ 2 = c}
      ≤ witnessCondMeasure.real {y : ℝ | c ≤ y ^ 2 ∧ y ^ 2 < c + ε} := measureReal_mono hsub
    _ ≤ (c + ε) - c := witnessCondMeasure_sq_interval c (c + ε) hc (by linarith)
    _ = 0 + ε := by ring

/-! ### 2. Section 2 Continuous Bounded-Density-Ratio Covariate Shift Model -/

section Section2Model

/-- Source covariate distribution `Uniform[0, 1]`. -/
def witnessX_S : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

lemma witnessX_S_def : witnessX_S = volume.restrict (Icc (0 : ℝ) 1) := by rfl

/-- Non-constant covariate-shift density ratio `w₀(x) = 1/2 + x` on `[0, 1]` and `0` elsewhere. -/
def witnessW0 (x : ℝ) : ℝ := if x ∈ Icc (0 : ℝ) 1 then 1 / 2 + x else 0

lemma witnessW0_def (x : ℝ) : witnessW0 x = if x ∈ Icc (0 : ℝ) 1 then 1 / 2 + x else 0 := by rfl

/-- `witnessX_S` is a probability measure. -/
theorem isProbabilityMeasure_witnessX_S : IsProbabilityMeasure witnessX_S :=
  ⟨by rw [witnessX_S_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

local instance instProbWitnessX_S : IsProbabilityMeasure witnessX_S :=
  isProbabilityMeasure_witnessX_S

theorem measurable_witnessW0 : Measurable witnessW0 := by
  rw [show witnessW0 = fun x ↦ if x ∈ Icc (0 : ℝ) 1 then 1 / 2 + x else 0 from
    funext witnessW0_def]
  exact Measurable.ite measurableSet_Icc (measurable_const.add measurable_id) measurable_const

theorem witnessW0_nonneg (x : ℝ) : 0 ≤ witnessW0 x := by
  rw [witnessW0_def]; split_ifs with hx
  · linarith [hx.1]
  · exact le_rfl

theorem witnessW0_le (x : ℝ) : witnessW0 x ≤ 3 / 2 := by
  rw [witnessW0_def]; split_ifs with hx
  · linarith [hx.2]
  · norm_num

/-- `witnessW0` is genuinely non-constant on `[0, 1]`. -/
theorem witnessW0_nonconstant : witnessW0 0 ≠ witnessW0 1 := by
  rw [witnessW0_def, witnessW0_def]; norm_num

/-- Normalization: `∫ x, witnessW0 x ∂witnessX_S = 1`. -/
theorem integral_witnessW0_eq_one : ∫ x, witnessW0 x ∂witnessX_S = 1 := by
  rw [witnessX_S_def]
  have heq : ∫ x in Icc (0 : ℝ) 1, witnessW0 x ∂volume =
      ∫ x in Icc (0 : ℝ) 1, (1 / 2 + x) ∂volume := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    simp [witnessW0_def, hx]
  have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
    (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun x : ℝ ↦ x)
    intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
  rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hadd, intervalIntegral.integral_const, integral_id]
  norm_num

/-- Tilted target covariate measure `witnessX_S.withDensity (ENNReal.ofReal ∘ witnessW0)`. -/
def witnessX_T : Measure ℝ :=
  witnessX_S.withDensity (fun x ↦ ENNReal.ofReal (witnessW0 x))

lemma witnessX_T_def :
    witnessX_T = witnessX_S.withDensity (fun x ↦ ENNReal.ofReal (witnessW0 x)) := by rfl

theorem isProbabilityMeasure_witnessX_T : IsProbabilityMeasure witnessX_T := by
  refine ⟨?_⟩
  rw [witnessX_T_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable witnessW0 witnessX_S :=
    Integrable.of_bound measurable_witnessW0.aestronglyMeasurable (3 / 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (witnessW0_nonneg x)]; exact witnessW0_le x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ witnessW0_nonneg),
    integral_witnessW0_eq_one, ENNReal.ofReal_one]

local instance instProbWitnessX_T : IsProbabilityMeasure witnessX_T :=
  isProbabilityMeasure_witnessX_T

/-- Source joint law `witnessX_S ⊗ₘ Kernel.const ℝ witnessCondMeasure` on `ℝ × ℝ`. -/
def witnessP_S : Measure (ℝ × ℝ) :=
  witnessX_S ⊗ₘ Kernel.const ℝ witnessCondMeasure

lemma witnessP_S_def :
    witnessP_S = witnessX_S ⊗ₘ Kernel.const ℝ witnessCondMeasure := by rfl

/-- Target joint law `witnessX_T ⊗ₘ Kernel.const ℝ witnessCondMeasure` on `ℝ × ℝ`. -/
def witnessP_T : Measure (ℝ × ℝ) :=
  witnessX_T ⊗ₘ Kernel.const ℝ witnessCondMeasure

lemma witnessP_T_def :
    witnessP_T = witnessX_T ⊗ₘ Kernel.const ℝ witnessCondMeasure := by rfl

theorem isProbabilityMeasure_witnessP_S : IsProbabilityMeasure witnessP_S := by
  rw [witnessP_S_def]; infer_instance

theorem isProbabilityMeasure_witnessP_T : IsProbabilityMeasure witnessP_T := by
  rw [witnessP_T_def]; infer_instance

local instance instProbWitnessP_S : IsProbabilityMeasure witnessP_S :=
  isProbabilityMeasure_witnessP_S

local instance instProbWitnessP_T : IsProbabilityMeasure witnessP_T :=
  isProbabilityMeasure_witnessP_T

private lemma witnessP_S_map_fst : witnessP_S.map Prod.fst = witnessX_S := by
  rw [witnessP_S_def]; exact Measure.fst_compProd witnessX_S (Kernel.const ℝ witnessCondMeasure)

private lemma witnessP_T_map_fst : witnessP_T.map Prod.fst = witnessX_T := by
  rw [witnessP_T_def]; exact Measure.fst_compProd witnessX_T (Kernel.const ℝ witnessCondMeasure)

private lemma witnessP_S_map_snd : witnessP_S.map Prod.snd = witnessCondMeasure := by
  rw [witnessP_S_def, Measure.compProd_const, Measure.map_snd_prod, measure_univ, one_smul]

private lemma witnessP_T_map_snd : witnessP_T.map Prod.snd = witnessCondMeasure := by
  rw [witnessP_T_def, Measure.compProd_const, Measure.map_snd_prod, measure_univ, one_smul]

/-- Inhabits `IsCovariateShift` with continuous covariate marginals, continuous conditional response
law, and non-constant density ratio `witnessW0` bounded by `W = 3 / 2`. -/
theorem witness_isCovariateShift :
    IsCovariateShift witnessP_S witnessP_T witnessW0 (3 / 2) := by
  rw [isCovariateShift_def]
  refine ⟨inferInstance, inferInstance, measurable_witnessW0, ?_, ?_,
    fun x ↦ ⟨witnessW0_nonneg x, witnessW0_le x⟩⟩
  · rw [sharedCondLaw_def]
    refine ⟨Kernel.const ℝ witnessCondMeasure, inferInstance, ?_, ?_⟩
    · rw [show (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id from rfl, Measure.map_id, witnessP_S_map_fst,
        witnessP_S_def]
    · rw [show (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id from rfl, Measure.map_id, witnessP_T_map_fst,
        witnessP_T_def]
  · rw [witnessP_S_map_fst, witnessP_T_map_fst, witnessX_T_def]

/-- Non-singleton `1`-Lipschitz parametric width class `c ↦ 1 + c * max 0 (min 1 x)` (`c ∈ [0, 1]`)
containing both the constant oracle `fun _ ↦ 1` and strictly `x`-dependent interval widths. -/
def witnessClass : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * max 0 (min 1 x)}

lemma witnessClass_def :
    witnessClass = {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * max 0 (min 1 x)} := by
  rfl

private lemma witnessClass_phi_bounds (x : ℝ) : 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma witnessClass_phi_cont : Continuous (fun x : ℝ ↦ max 0 (min 1 x)) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem hasCountablePointwiseDense_witnessClass :
    HasCountablePointwiseDense witnessClass := by
  rw [witnessClass_def]; exact paramClass_hasCountablePointwiseDense _

theorem measurable_witnessClass : ∀ f ∈ witnessClass, Measurable f := by
  rintro f ⟨c, _, rfl⟩
  exact (continuous_const.add (continuous_const.mul witnessClass_phi_cont)).measurable

theorem witnessClass_bounds {f : ℝ → ℝ} (hf : f ∈ witnessClass) (x : ℝ) :
    1 ≤ f x ∧ f x ≤ 2 := by
  rw [witnessClass_def] at hf
  simpa only [show (1 + 1 : ℝ) = 2 by norm_num] using
    paramClass_mem_bounds witnessClass_phi_bounds hf x

/-- `witnessClass` is genuinely non-singleton and contains `x`-dependent functions. -/
theorem witnessClass_non_singleton :
    (fun _ : ℝ ↦ (1 : ℝ)) ∈ witnessClass ∧
      (fun x : ℝ ↦ 1 + max 0 (min 1 x)) ∈ witnessClass ∧
      (fun _ : ℝ ↦ (1 : ℝ)) ≠ (fun x : ℝ ↦ 1 + max 0 (min 1 x)) := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, funext fun x ↦ by ring⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, funext fun x ↦ by ring⟩, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  norm_num at h1

/-- Inhabits `IsPopSqOracle` on `(witnessP_T, fun _ ↦ 0, witnessClass)` with oracle `fun _ ↦ 1`. -/
theorem witness_isPopSqOracle :
    IsPopSqOracle witnessP_T (fun _ ↦ 0) witnessClass (fun _ ↦ 1) := by
  rw [isPopSqOracle_def]
  refine ⟨witnessClass_non_singleton.1, integrable_const 1, ?_, ?_⟩
  · have hae : ∀ᵐ z ∂witnessP_T, z.2 ^ 2 < 1 := by
      have hm : MeasurableSet {y : ℝ | ¬ y ^ 2 < 1} :=
        (measurableSet_lt (measurable_id.pow_const 2) measurable_const).compl
      rw [ae_iff, show {z : ℝ × ℝ | ¬ z.2 ^ 2 < 1} = Prod.snd ⁻¹' {y : ℝ | ¬ y ^ 2 < 1} from rfl,
        ← Measure.map_apply measurable_snd hm, witnessP_T_map_snd]
      exact ae_iff.mp witnessCondMeasure_ae_sq_lt_one
    filter_upwards [hae] with z hz
    simpa [resSq_zero] using hz
  · intro f hf hint2 _
    exact integral_mono (integrable_const 1) hint2 fun z ↦ (witnessClass_bounds hf z.1).1

private lemma witnessP_S_ae_sq_lt_one : ∀ᵐ z ∂witnessP_S, z.2 ^ 2 < 1 := by
  have hm : MeasurableSet {y : ℝ | ¬ y ^ 2 < 1} :=
    (measurableSet_lt (measurable_id.pow_const 2) measurable_const).compl
  rw [ae_iff, show {z : ℝ × ℝ | ¬ z.2 ^ 2 < 1} = Prod.snd ⁻¹' {y : ℝ | ¬ y ^ 2 < 1} from rfl,
    ← Measure.map_apply measurable_snd hm, witnessP_S_map_snd]
  exact ae_iff.mp witnessCondMeasure_ae_sq_lt_one

private lemma witnessP_T_band_le {δ : ℝ} (hδ : 0 < δ) :
    witnessP_T.real {z : ℝ × ℝ | 1 - δ ≤ resSq (fun _ ↦ 0) z ∧ resSq (fun _ ↦ 0) z ≤ 1} ≤
      (3 / 2) * δ := by
  have hae : ∀ᵐ z ∂witnessP_T, z.2 ^ 2 < 1 := by
    have hm : MeasurableSet {y : ℝ | ¬ y ^ 2 < 1} :=
      (measurableSet_lt (measurable_id.pow_const 2) measurable_const).compl
    rw [ae_iff, show {z : ℝ × ℝ | ¬ z.2 ^ 2 < 1} = Prod.snd ⁻¹' {y : ℝ | ¬ y ^ 2 < 1} from rfl,
      ← Measure.map_apply measurable_snd hm, witnessP_T_map_snd]
    exact ae_iff.mp witnessCondMeasure_ae_sq_lt_one
  let a : ℝ := max 0 (1 - δ)
  have ha_nn : 0 ≤ a := le_max_left 0 _
  have ha1 : a ≤ 1 := max_le zero_le_one (by linarith)
  have hae_sub :
      {z : ℝ × ℝ | 1 - δ ≤ resSq (fun _ ↦ 0) z ∧ resSq (fun _ ↦ 0) z ≤ 1} ≤ᵐ[witnessP_T]
        Prod.snd ⁻¹' {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < 1} := by
    filter_upwards [hae] with z hz ⟨h1, _⟩
    simp only [resSq_zero] at h1
    exact ⟨max_le (sq_nonneg _) h1, hz⟩
  have hm_band : MeasurableSet {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < 1} :=
    (measurableSet_le measurable_const (measurable_id.pow_const 2)).inter
      (measurableSet_lt (measurable_id.pow_const 2) measurable_const)
  have h1 :
      witnessP_T.real {z : ℝ × ℝ | 1 - δ ≤ resSq (fun _ ↦ 0) z ∧ resSq (fun _ ↦ 0) z ≤ 1} ≤
        witnessCondMeasure.real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < 1} := by
    refine (measureReal_mono_ae hae_sub).trans_eq ?_
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_snd hm_band,
      witnessP_T_map_snd]
  have h2 : witnessCondMeasure.real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < 1} ≤ 1 - a :=
    witnessCondMeasure_sq_interval a 1 ha_nn ha1
  have h3 : 1 - a ≤ δ := by linarith [le_max_right (0 : ℝ) (1 - δ)]
  linarith [h1, h2, h3]

/-- Joint intended-domain instantiation of `thm_width_known_mean_nonneg` on
`(witnessP_S, witnessP_T, witnessW0, witnessClass)` with `W = 3 / 2, B = 0, B_ℱ = 2, L = 3 / 2`,
together with explicit non-vacuity showing `fun _ ↦ 1` is an `IsAlg1Step1Minimizer` with
probability at least `1 - 2 exp(-t)`. -/
theorem witness_thm_width_known_mean {m n_T : ℕ} (hm : 0 < m) (hn_T : 0 < n_T)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    let eps := hingeToleranceLB (3 / 2) δ (3 / 2) (3 / 2) 0 t (2 * m) 0
    (1 - 2 * Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ witnessP_S).real
        {dS1 : Fin m → ℝ × ℝ | ∀ dT : Fin n_T → ℝ,
          IsAlg1Step1Minimizer (fun _ ↦ 0) witnessW0 δ eps witnessClass dS1 dT (fun _ ↦ 1)}) ∧
    (1 - 3 * Real.exp (-t) ≤
      ((Measure.pi fun _ : Fin m ↦ witnessP_S).prod
        (Measure.pi fun _ : Fin n_T ↦ witnessP_T.map Prod.fst)).real
        {p : (Fin m → ℝ × ℝ) × (Fin n_T → ℝ) |
          ∀ fHat : ℝ → ℝ,
            IsAlg1Step1Minimizer (fun _ ↦ 0) witnessW0 δ eps witnessClass p.1 p.2 fHat →
              ∫ z, fHat z.1 ∂witnessP_T ≤ 1 +
                2 * paperRademacher n_T (witnessP_T.map Prod.fst)
                  ((fun f x ↦ f x - 1) '' witnessClass) +
                4 * √(t / (2 * (n_T : ℝ)))}) := by
  intro eps
  have hcov_T : ∀ᵐ z ∂witnessP_T, resSq (fun _ ↦ 0) z ≤ (1 : ℝ) := by
    have hae := ((isPopSqOracle_def _ _ _ _).mp witness_isPopSqOracle).2.2.1
    filter_upwards [hae] with z hz
    exact hz.le
  have hB_S : ∀ᵐ z ∂witnessP_S, resSq (fun _ ↦ 0) z - (1 : ℝ) ≤ 0 := by
    filter_upwards [witnessP_S_ae_sq_lt_one] with z hz
    rw [resSq_zero]; linarith
  have hw_int : ∫ z, |witnessW0 z.1 - witnessW0 z.1| ∂witnessP_S = 0 := by simp
  have hfeas := alg1_oracle_feasible_prob witness_isCovariateShift measurable_const
    measurable_const hcov_T hB_S (by linarith) hδ (witnessP_T_band_le hδ)
    measurable_witnessW0 (fun x ↦ by
      rw [abs_of_nonneg (witnessW0_nonneg x)]; exact witnessW0_le x)
    hm ht (by rw [hw_int])
  have hwidth := thm_width_known_mean_nonneg (m := m) (n_T := n_T) witness_isCovariateShift
    measurable_const hasCountablePointwiseDense_witnessClass measurable_witnessClass
    (fun f hf x ↦ ⟨by linarith [(witnessClass_bounds hf x).1], (witnessClass_bounds hf x).2⟩)
    witnessClass_non_singleton.1 hcov_T hB_S (by linarith) hδ (witnessP_T_band_le hδ)
    measurable_witnessW0 (fun x ↦ by
      rw [abs_of_nonneg (witnessW0_nonneg x)]; exact witnessW0_le x)
    hm hn_T ht (by rw [hw_int])
  refine ⟨hfeas.trans (measureReal_mono fun dS1 hdS1 dT ↦ ?_), ?_⟩
  · rw [isAlg1Step1Minimizer_def]
    refine ⟨witnessClass_non_singleton.1, hdS1, fun g hg _ ↦ ?_⟩
    exact empiricalExpectation_mono fun i ↦ (witnessClass_bounds hg (dT i)).1
  · simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one,
      show (2 * (2 : ℝ) : ℝ) = 4 by norm_num] using hwidth

/-- Joint intended-domain instantiation of `thm_PI_coverage_cond` on
`(witnessP_S, witnessP_T, Kernel.const ℝ witnessCondMeasure, witnessW0)` with non-constant
`fInit x = 1 + max 0 (min 1 x)` and `α_cov = 1 / 10`. -/
theorem witness_thm_PI_coverage {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    let fInit : ℝ → ℝ := fun x ↦ 1 + max 0 (min 1 x)
    1 - 2 * Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ witnessP_S).real
        {dS2 : Fin m → ℝ × ℝ |
          |witnessP_T.real {z : ℝ × ℝ |
              alg1ShrinkageLevel (fun _ ↦ 0) witnessW0 (1 / 10) fInit dS2 * fInit z.1 <
                resSq (fun _ ↦ 0) z} - 1 / 10| ≤
            (9 / 2) * √(t / (2 * (m : ℝ))) + (3 / 2) / (m : ℝ) +
              √(2 * (96 * (3 / 2 : ℝ)) ^ 2 / (2 * (m : ℝ)))} := by
  intro fInit
  have hcomp : witnessP_S = (witnessP_S.map Prod.fst) ⊗ₘ Kernel.const ℝ witnessCondMeasure := by
    rw [witnessP_S_map_fst, witnessP_S_def]
  have hfInit_meas : Measurable fInit :=
    (continuous_const.add witnessClass_phi_cont).measurable
  have hfInit_pos : ∀ x, 0 < fInit x := fun x ↦ by
    dsimp only [fInit]; linarith [(witnessClass_phi_bounds x).1]
  have hatom : ∀ᵐ x ∂(witnessP_S.map Prod.fst), ∀ c : ℝ, 0 ≤ c →
      (Kernel.const ℝ witnessCondMeasure x).real {y : ℝ | (y - 0) ^ 2 = c} = 0 :=
    ae_of_all _ fun _ c hc ↦ by
      simpa only [Kernel.const_apply, sub_zero] using witnessCondMeasure_sq_eq_zero c hc
  have hcov := thm_PI_coverage_cond (α_cov := 1 / 10) (m := m) (t := t) witness_isCovariateShift
    hcomp measurable_const hfInit_meas hfInit_pos hatom measurable_witnessW0
    witnessW0_nonneg witnessW0_le (by norm_num) (by norm_num) hm ht
  simpa only [sub_self, abs_zero, integral_zero, zero_add,
    show (2 * (3 / 2 : ℝ) + 3 / 2 : ℝ) = 9 / 2 by norm_num] using hcov

/-- Finite-sample intended-domain instantiation of `lem_shrinkage_joint` on
`(witnessP_S, witnessP_T, witnessW0, witnessClass)` with `m = 2 ^ 29`, `t = 3`, `δ = 1 / 10`, and
`α_cov = 1 / 2`, yielding explicit probability strictly above `1 / 4`. -/
theorem witness_lem_shrinkage_joint :
    let m : ℕ := 2 ^ 29
    let fInit : (Fin m → ℝ × ℝ) → ℝ → ℝ := fun _ x ↦ 1 + max 0 (min 1 x)
    let P_split := (Measure.pi fun _ : Fin m ↦ witnessP_S).prod
      (Measure.pi fun _ : Fin m ↦ witnessP_S)
    1 / 4 <
      P_split.real {p : (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ) |
        empiricalExpectation p.2
          (fun z ↦ if fInit p.1 z.1 < resSq (fun _ ↦ 0) z then witnessW0 z.1 else 0) ≤ 1 / 2 ∧
          alg1ShrinkageLevel (fun _ ↦ 0) witnessW0 (1 / 2) (fInit p.1) p.2 ≤ 1} := by
  intro m fInit P_split
  let eps : ℝ := hingeToleranceLB (3 / 2) (1 / 10) (3 / 2) (3 / 2) 0 3 (2 * m) 0
  have hB_bound : ∀ᵐ z ∂witnessP_S, ∀ f ∈ witnessClass, resSq (fun _ ↦ 0) z - f z.1 ≤ 0 := by
    filter_upwards [witnessP_S_ae_sq_lt_one] with z hz f hf
    rw [resSq_zero]; linarith [(witnessClass_bounds hf z.1).1]
  have hfStar_cov : ∀ᵐ z ∂witnessP_T, resSq (fun _ ↦ 0) z ≤ (1 : ℝ) := by
    have hae := ((isPopSqOracle_def _ _ _ _).mp witness_isPopSqOracle).2.2.1
    filter_upwards [hae] with z hz
    exact hz.le
  have hfInit_meas : Measurable (Function.uncurry fInit) :=
    (continuous_const.add witnessClass_phi_cont).measurable.comp measurable_snd
  have hfInit_feas : ∀ dS1,
      (∃ g ∈ witnessClass, hingeEmpRisk (fun _ ↦ 0) witnessW0 (1 / 10) dS1 g ≤ eps) →
      hingeEmpRisk (fun _ ↦ 0) witnessW0 (1 / 10) dS1 (fInit dS1) ≤ eps := by
    rintro dS1 ⟨g, hg, hge⟩
    refine le_trans ?_ hge
    rw [hingeEmpRisk_def, hingeEmpRisk_def]
    refine empiricalExpectation_mono fun i ↦ mul_le_mul_of_nonneg_left ?_ (witnessW0_nonneg _)
    refine hingeLoss_mono (by norm_num) (sub_le_sub_left ?_ _)
    rcases hg with ⟨c, ⟨_, hc1⟩, rfl⟩
    dsimp only [fInit]
    nlinarith [(witnessClass_phi_bounds (dS1 i).1).1]
  have hm_pos : 0 < m := by positivity
  have hw_int : ∫ z, |witnessW0 z.1 - witnessW0 z.1| ∂witnessP_S = 0 := by simp
  have hsqrt_le : √(3 / (2 * (m : ℝ))) ≤ 1 / 16384 := by
    have h1 : 3 / (2 * (m : ℝ)) ≤ (1 / 16384 : ℝ) ^ 2 := by
      dsimp only [m]; norm_num
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by norm_num))
  have hsqrt_eps_le : √(3 / ((2 * m : ℕ) : ℝ)) ≤ 1 / 16384 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsqrt_le
  have hrad_le : paperRademacher m (witnessP_S.map Prod.fst) witnessClass ≤ 3 / 512 := by
    have hmap_prob : IsProbabilityMeasure (witnessP_S.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have h1 := paramClass_paperRademacher_le (P := witnessP_S.map Prod.fst) hm_pos
      witnessClass_phi_cont zero_le_one witnessClass_phi_bounds
    rw [← witnessClass_def] at h1
    have hsqrt_m : (16384 : ℝ) ≤ √(m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      dsimp only [m]; norm_num
    have h2 : 48 * (1 + 1 : ℝ) / √(m : ℝ) ≤ 48 * (1 + 1 : ℝ) / 16384 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_m
    linarith [h1, h2]
  have hα_ge :
      let τ : ℝ := eps + ((0 + (1 / 10 : ℝ)) / (1 / 10)) *
        ((∫ z, |witnessW0 z.1 - witnessW0 z.1| ∂witnessP_S) +
          (2 * (3 / 2) + 3 / 2) * √(3 / (2 * (m : ℝ)))) +
        2 * ((3 / 2 : ℝ) / (1 / 10)) *
          paperRademacher m (witnessP_S.map Prod.fst) witnessClass
      τ + (∫ z, |witnessW0 z.1 - witnessW0 z.1| ∂witnessP_S) +
        (2 * (3 / 2) + 3 / 2) * √(3 / (2 * (m : ℝ))) ≤ 1 / 2 := by
    dsimp only [eps]
    rw [hw_int, hingeToleranceLB_def]
    linarith [hsqrt_le, hsqrt_eps_le, hrad_le]
  have hjoint := lem_shrinkage_joint (m := m) (t := 3) (δ := 1 / 10) (α_cov := 1 / 2)
    (W := 3 / 2) (W' := 3 / 2) (B := 0) (B_ℱ := 2) (L := 3 / 2)
    witness_isCovariateShift measurable_const hasCountablePointwiseDense_witnessClass
    measurable_witnessClass
    (fun f hf x ↦ by
      have hb := witnessClass_bounds hf x
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    hB_bound (by norm_num) (by norm_num)
    witnessClass_non_singleton.1 hfStar_cov (witnessP_T_band_le (by norm_num))
    measurable_witnessW0
    (fun x ↦ by rw [abs_of_nonneg (witnessW0_nonneg x)]; exact witnessW0_le x)
    hfInit_meas (fun _ ↦ witnessClass_non_singleton.2.1) hfInit_feas hm_pos (by norm_num)
    (by rw [hw_int]) hα_ge
  have hprob_gt : (1 / 4 : ℝ) < 1 - 6 * Real.exp (-3) := by
    linarith [exp_neg_three_lt_one_div_eight]
  exact hprob_gt.trans_le hjoint

/-- Asymptotic intended-domain instantiation of `lem_shrinkage_tendsto_one` for any `α_cov > 0`,
with `m n = n + 2`, `δ n = (n + 2) ^ (-1 / 4)`, and `fInit n _ x = 1 + max 0 (min 1 x)`. -/
theorem witness_lem_shrinkage_tendsto_one {α_cov : ℝ} (hα : 0 < α_cov) :
    let m : ℕ → ℕ := fun n ↦ n + 2
    let fInit : ∀ n, (Fin (m n) → ℝ × ℝ) → ℝ → ℝ := fun _ _ x ↦ 1 + max 0 (min 1 x)
    Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin (m n) ↦ witnessP_S).prod
        (Measure.pi fun _ : Fin (m n) ↦ witnessP_S)).real
        {p : (Fin (m n) → ℝ × ℝ) × (Fin (m n) → ℝ × ℝ) |
          empiricalExpectation p.2
            (fun z ↦ if fInit n p.1 z.1 < resSq (fun _ ↦ 0) z then witnessW0 z.1 else 0) ≤
              α_cov ∧
            alg1ShrinkageLevel (fun _ ↦ 0) witnessW0 α_cov (fInit n p.1) p.2 ≤ 1})
      atTop (𝓝 1) := by
  intro m fInit
  let δ : ℕ → ℝ := fun n ↦ ((m n : ℝ) ^ (-1 / 4 : ℝ))
  let eps : ℕ → ℝ := fun n ↦
    hingeToleranceLB (3 / 2) (δ n) (3 / 2) (3 / 2) 0 (10 * Real.log (2 * (m n : ℝ))) (2 * m n) 0
  let u : ℕ → ℝ := fun n ↦ (m n : ℝ)
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by dsimp only [u, m]; positivity
  have hu_top : Tendsto u atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have h2u_top : Tendsto (fun n ↦ 2 * u n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two hu_top
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ Real.rpow_pos_of_pos (hu_pos n) _
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hu_top).congr fun n ↦ by
      rw [Function.comp_apply]; dsimp only [δ, u]; congr 1; norm_num
  have hlog_div_one : Tendsto (fun n ↦ Real.log (2 * u n) / (2 * u n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    exact h1.comp h2u_top
  have hsq_zero : Tendsto (fun n ↦ √(10 * Real.log (2 * u n) / (2 * u n))) atTop (𝓝 0) := by
    have hinner : Tendsto (fun n ↦ 10 * Real.log (2 * u n) / (2 * u n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hlog_div_one.const_mul 10).congr fun n ↦ by ring
    have hcomp : Tendsto (fun n ↦ √(10 * Real.log (2 * u n) / (2 * u n))) atTop (𝓝 (√0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hinner
    simpa only [Real.sqrt_zero] using hcomp
  have heps_zero : Tendsto eps atTop (𝓝 0) := by
    have heq : ∀ n, eps n = (3 / 2) * δ n + (9 / 2) * √(10 * Real.log (2 * u n) / (2 * u n)) :=
      fun n ↦ by
        dsimp only [eps, u]
        rw [hingeToleranceLB_def, show ((2 * m n : ℕ) : ℝ) = 2 * (m n : ℝ) by push_cast; rfl,
          zero_add, div_self (hδ_pos n).ne']
        ring
    refine Tendsto.congr (fun n ↦ (heq n).symm) ?_
    simpa only [mul_zero, add_zero] using
      (hδ_zero.const_mul (3 / 2)).add (hsq_zero.const_mul (9 / 2))
  have hbal_log :
      Tendsto (fun n ↦ √(10 * Real.log (2 * (m n : ℝ)) / (2 * (m n : ℝ))) / δ n) atTop (𝓝 0) := by
    have hlog_half :
        Tendsto (fun n ↦ Real.log (2 * u n) / (2 * u n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp h2u_top
    have hrhs_zero :
        Tendsto (fun n ↦ √((5 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
          (Real.log (2 * u n) / (2 * u n) ^ (1 / 2 : ℝ)))) atTop (𝓝 0) := by
      have hin := hlog_half.const_mul (5 * (2 : ℝ) ^ (1 / 2 : ℝ))
      rw [mul_zero] at hin
      have hcomp :
          Tendsto (fun n ↦ √((5 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
            (Real.log (2 * u n) / (2 * u n) ^ (1 / 2 : ℝ)))) atTop (𝓝 (√0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hin
      simpa only [Real.sqrt_zero] using hcomp
    refine hrhs_zero.congr fun n ↦ ?_
    have hun : 0 < u n := hu_pos n
    have hnn1 : 0 ≤ 10 * Real.log (2 * u n) / (2 * u n) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ u n := by dsimp only [u, m]; norm_cast; omega
        linarith))) (by positivity)
    have hinv : (δ n)⁻¹ = √((u n) ^ (1 / 2 : ℝ)) := by
      dsimp only [δ, u]
      rw [← Real.rpow_neg hun.le, show -(-1 / 4 : ℝ) = 1 / 4 by norm_num, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hun.le]
      norm_num
    change _ = √(10 * Real.log (2 * u n) / (2 * u n)) / δ n
    rw [div_eq_mul_inv _ (δ n), hinv, ← Real.sqrt_mul hnn1]
    congr 1
    have h2u_eq : (2 * u n) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (u n) ^ (1 / 2 : ℝ) :=
      Real.mul_rpow zero_le_two hun.le
    have hu_sq : (u n) ^ (1 / 2 : ℝ) * (u n) ^ (1 / 2 : ℝ) = u n := by
      rw [← Real.rpow_add hun]; norm_num
    have hne_u2 : (u n) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hun _).ne'
    have hne_2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    rw [h2u_eq]
    calc 5 * (2 : ℝ) ^ (1 / 2 : ℝ) *
          (Real.log (2 * u n) / ((2 : ℝ) ^ (1 / 2 : ℝ) * (u n) ^ (1 / 2 : ℝ)))
        = (10 * Real.log (2 * u n) / (2 * ((u n) ^ (1 / 2 : ℝ) * (u n) ^ (1 / 2 : ℝ)))) *
            (u n) ^ (1 / 2 : ℝ) := by field_simp [hne_u2, hne_2]; ring
      _ = 10 * Real.log (2 * u n) / (2 * u n) * (u n) ^ (1 / 2 : ℝ) := by rw [hu_sq]
  have hbal_rad :
      Tendsto (fun n ↦ paperRademacher (m n) (witnessP_S.map Prod.fst) witnessClass / δ n)
        atTop (𝓝 0) := by
    have hmap_prob : IsProbabilityMeasure (witnessP_S.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have hbdd_abs : ∀ f ∈ witnessClass, ∀ x, |f x| ≤ 2 := fun f hf x ↦ by
      have hb := witnessClass_bounds hf x
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2
    have hrad_hi : ∀ n,
        paperRademacher (m n) (witnessP_S.map Prod.fst) witnessClass / δ n ≤
          96 * (u n) ^ (-1 / 4 : ℝ) := fun n ↦ by
      have h1 := paramClass_paperRademacher_le (P := witnessP_S.map Prod.fst) (m := m n)
        (Nat.succ_pos _) witnessClass_phi_cont zero_le_one witnessClass_phi_bounds
      rw [← witnessClass_def] at h1
      have h2 := div_le_div_of_nonneg_right h1 (hδ_pos n).le
      refine h2.trans_eq ?_
      have hun : 0 < u n := hu_pos n
      change (48 * (1 + 1) / √(u n)) / (u n ^ (-1 / 4 : ℝ)) = _
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, div_eq_mul_inv,
        ← Real.rpow_neg hun.le, ← Real.rpow_neg hun.le, show -(-1 / 4 : ℝ) = 1 / 4 by norm_num,
        mul_assoc, ← Real.rpow_add hun]
      norm_num
    have htop_hi : Tendsto (fun n ↦ 96 * (u n) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ_zero.const_mul 96
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_hi
      (fun n ↦ div_nonneg (paperRademacher_nonneg_of_bdd _ hbdd_abs) (hδ_pos n).le) hrad_hi
  have hB_bound : ∀ᵐ z ∂witnessP_S, ∀ f ∈ witnessClass, resSq (fun _ ↦ 0) z - f z.1 ≤ 0 := by
    filter_upwards [witnessP_S_ae_sq_lt_one] with z hz f hf
    rw [resSq_zero]; linarith [(witnessClass_bounds hf z.1).1]
  have hfStar_cov : ∀ᵐ z ∂witnessP_T, resSq (fun _ ↦ 0) z ≤ (1 : ℝ) := by
    have hae := ((isPopSqOracle_def _ _ _ _).mp witness_isPopSqOracle).2.2.1
    filter_upwards [hae] with z hz
    exact hz.le
  refine lem_shrinkage_tendsto_one (W := 3 / 2) (W' := 3 / 2) (B := 0) (B_ℱ := 2) (L := 3 / 2)
    witness_isCovariateShift measurable_const hasCountablePointwiseDense_witnessClass
    measurable_witnessClass
    (fun f hf x ↦ by
      have hb := witnessClass_bounds hf x
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    hB_bound le_rfl witnessClass_non_singleton.1 hfStar_cov
    (fun n ↦ witnessP_T_band_le (hδ_pos n)) hα (fun n ↦ by dsimp only [m]; omega)
    (tendsto_add_atTop_nat 2) (fun _ ↦ measurable_witnessW0)
    (fun _ x ↦ by rw [abs_of_nonneg (witnessW0_nonneg x)]; exact witnessW0_le x)
    (by simp) hδ_pos
    (fun n ↦ by simp only [sub_self, abs_zero, integral_zero, eps, le_rfl])
    heps_zero (by simp) hbal_log hbal_rad
    (fun _ ↦ (continuous_const.add witnessClass_phi_cont).measurable.comp measurable_snd)
    (fun _ _ ↦ witnessClass_non_singleton.2.1)
    (fun n dS1 ⟨g, hg, hge⟩ ↦ by
      refine le_trans ?_ hge
      rw [hingeEmpRisk_def, hingeEmpRisk_def]
      refine empiricalExpectation_mono fun i ↦ mul_le_mul_of_nonneg_left ?_ (witnessW0_nonneg _)
      refine hingeLoss_mono (hδ_pos n) (sub_le_sub_left ?_ _)
      rcases hg with ⟨c, ⟨_, hc1⟩, rfl⟩
      dsimp only [fInit]
      nlinarith [(witnessClass_phi_bounds (dS1 i).1).1])

end Section2Model

/-! ### 3. Section 3 Continuous Unbounded-Density-Ratio Measure-Transport Model -/

section Section3Model

/-- Transport map `T₀(x) = x + 1` pushing `[0, 1]` onto `[1, 2]`. -/
def witnessT0 (x : ℝ) : ℝ := x + 1

lemma witnessT0_def (x : ℝ) : witnessT0 x = x + 1 := by rfl

theorem measurable_witnessT0 : Measurable witnessT0 := by
  rw [show witnessT0 = fun x ↦ x + 1 from funext witnessT0_def]
  exact measurable_id.add_const 1

/-- Target covariate distribution `Uniform[0, 1]` in the transport-shift model. -/
def witnessOT_X_T : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

lemma witnessOT_X_T_def : witnessOT_X_T = volume.restrict (Icc (0 : ℝ) 1) := by rfl

/-- Source covariate distribution `(witnessT0)_* Uniform[0, 1]` supported on `[1, 2]`. -/
def witnessOT_X_S : Measure ℝ := witnessOT_X_T.map witnessT0

lemma witnessOT_X_S_def : witnessOT_X_S = witnessOT_X_T.map witnessT0 := by rfl

theorem isProbabilityMeasure_witnessOT_X_T : IsProbabilityMeasure witnessOT_X_T :=
  ⟨by rw [witnessOT_X_T_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

local instance instProbWitnessOT_X_T : IsProbabilityMeasure witnessOT_X_T :=
  isProbabilityMeasure_witnessOT_X_T

theorem isProbabilityMeasure_witnessOT_X_S : IsProbabilityMeasure witnessOT_X_S := by
  rw [witnessOT_X_S_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_witnessT0.aemeasurable).mpr inferInstance

local instance instProbWitnessOT_X_S : IsProbabilityMeasure witnessOT_X_S :=
  isProbabilityMeasure_witnessOT_X_S

/-- Source joint law on `[1, 2] × [-1, 1]`. -/
def witnessOT_P_S : Measure (ℝ × ℝ) :=
  witnessOT_X_S ⊗ₘ Kernel.const ℝ witnessCondMeasure

lemma witnessOT_P_S_def :
    witnessOT_P_S = witnessOT_X_S ⊗ₘ Kernel.const ℝ witnessCondMeasure := by rfl

/-- Target joint law on `[0, 1] × [-1, 1]`. -/
def witnessOT_P_T : Measure (ℝ × ℝ) :=
  witnessOT_X_T ⊗ₘ Kernel.const ℝ witnessCondMeasure

lemma witnessOT_P_T_def :
    witnessOT_P_T = witnessOT_X_T ⊗ₘ Kernel.const ℝ witnessCondMeasure := by rfl

theorem isProbabilityMeasure_witnessOT_P_S : IsProbabilityMeasure witnessOT_P_S := by
  rw [witnessOT_P_S_def]; infer_instance

theorem isProbabilityMeasure_witnessOT_P_T : IsProbabilityMeasure witnessOT_P_T := by
  rw [witnessOT_P_T_def]; infer_instance

local instance instProbWitnessOT_P_S : IsProbabilityMeasure witnessOT_P_S :=
  isProbabilityMeasure_witnessOT_P_S

local instance instProbWitnessOT_P_T : IsProbabilityMeasure witnessOT_P_T :=
  isProbabilityMeasure_witnessOT_P_T

private lemma witnessOT_P_S_map_fst : witnessOT_P_S.map Prod.fst = witnessOT_X_S := by
  rw [witnessOT_P_S_def]
  exact Measure.fst_compProd witnessOT_X_S (Kernel.const ℝ witnessCondMeasure)

private lemma witnessOT_P_T_map_fst : witnessOT_P_T.map Prod.fst = witnessOT_X_T := by
  rw [witnessOT_P_T_def]
  exact Measure.fst_compProd witnessOT_X_T (Kernel.const ℝ witnessCondMeasure)

private lemma witnessOT_P_S_map_snd : witnessOT_P_S.map Prod.snd = witnessCondMeasure := by
  rw [witnessOT_P_S_def, Measure.compProd_const, Measure.map_snd_prod, measure_univ, one_smul]

private lemma witnessOT_P_T_map_snd : witnessOT_P_T.map Prod.snd = witnessCondMeasure := by
  rw [witnessOT_P_T_def, Measure.compProd_const, Measure.map_snd_prod, measure_univ, one_smul]

/-- Genuine separation from bounded covariate shift: `witnessOT_P_T` is not dominated by
`witnessOT_P_S`, so no bounded density ratio `w₀` satisfies `IsCovariateShift`. -/
theorem witnessOT_not_isCovariateShift :
    ¬ ∃ w₀ W, IsCovariateShift witnessOT_P_S witnessOT_P_T w₀ W := by
  rintro ⟨w₀, W, hcov⟩
  rw [isCovariateShift_def] at hcov
  have hmap := hcov.2.2.2.2.1
  rw [witnessOT_P_T_map_fst, witnessOT_P_S_map_fst] at hmap
  have hS0 : witnessOT_X_S (Ico (0 : ℝ) 1) = 0 := by
    rw [witnessOT_X_S_def, Measure.map_apply measurable_witnessT0 measurableSet_Ico,
      witnessOT_X_T_def, Measure.restrict_apply (measurableSet_Ico.preimage measurable_witnessT0)]
    have hemp : witnessT0 ⁻¹' Ico (0 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Icc, mem_empty_iff_false,
        iff_false, not_and, witnessT0_def]
      intro _ hx1 _; linarith
    rw [hemp, measure_empty]
  have hwd0 :
      (witnessOT_X_S.withDensity (fun x ↦ ENNReal.ofReal (w₀ x))) (Ico (0 : ℝ) 1) = 0 :=
    withDensity_absolutelyContinuous _ _ hS0
  have hT1 : witnessOT_X_T (Ico (0 : ℝ) 1) = 1 := by
    rw [witnessOT_X_T_def, Measure.restrict_apply measurableSet_Ico,
      show Ico (0 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) 1 by
        ext x; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, h.2.le⟩⟩,
      Real.volume_Ico]
    norm_num
  rw [← hmap, hT1] at hwd0
  exact one_ne_zero hwd0

/-- Inhabits `IsTransportShift` on disjoint-interior continuous supports `[1, 2]` and `[0, 1]`. -/
theorem witness_isTransportShift :
    IsTransportShift witnessOT_P_S witnessOT_P_T witnessT0 := by
  rw [isTransportShift_def]
  refine ⟨inferInstance, inferInstance, measurable_witnessT0, Kernel.const ℝ witnessCondMeasure,
    inferInstance, ?_, ?_, ?_⟩
  · rw [witnessOT_P_T_map_fst, witnessOT_P_S_map_fst, witnessOT_X_S_def]
  · rw [witnessOT_P_S_map_fst, witnessOT_P_S_def]
  · have hcomap :
        (Kernel.const ℝ witnessCondMeasure).comap witnessT0 measurable_witnessT0 =
          Kernel.const ℝ witnessCondMeasure :=
      Kernel.ext fun x ↦ by rw [Kernel.comap_apply]; rfl
    rw [witnessOT_P_T_map_fst, hcomap, witnessOT_P_T_def]

/-- Inhabits `HasCondSqLipschitzCDF` with `G = 1` for the continuous kernel
`Kernel.const ℝ witnessCondMeasure`. -/
theorem witness_hasCondSqLipschitzCDF :
    HasCondSqLipschitzCDF witnessOT_P_S (Kernel.const ℝ witnessCondMeasure) 1 := by
  rw [hasCondSqLipschitzCDF_def]
  refine ⟨inferInstance, ?_, ae_of_all _ fun _ a b ha hab ↦ ?_⟩
  · rw [witnessOT_P_S_map_fst, witnessOT_P_S_def]
  · simpa only [Kernel.const_apply, one_mul] using witnessCondMeasure_sq_interval a b ha hab

/-- Two-element candidate basis for `modelAggClass` generating `witnessOTClass`. -/
def witnessOTCand : Fin 2 → ℝ → ℝ :=
  fun j x ↦ if j = 0 then 1 else max 0 (min 2 x)

lemma witnessOTCand_def (j : Fin 2) (x : ℝ) :
    witnessOTCand j x = if j = 0 then 1 else max 0 (min 2 x) := by rfl

/-- `1`-Lipschitz parametric class `c ↦ 1 + c * max 0 (min 2 x)` (`c ∈ [0, 1]`, `B_ℱ = 3`). -/
def witnessOTClass : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * max 0 (min 2 x)}

lemma witnessOTClass_def :
    witnessOTClass = {f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun x ↦ 1 + c * max 0 (min 2 x)} := by
  rfl

private lemma witnessOTClass_phi_bounds (x : ℝ) : 0 ≤ max 0 (min 2 x) ∧ max 0 (min 2 x) ≤ 2 :=
  ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 2 x)⟩

private lemma witnessOTClass_phi_cont : Continuous (fun x : ℝ ↦ max 0 (min 2 x)) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Connects `witnessOTClass` directly to `modelAggClass witnessOTCand`. -/
theorem witnessOTClass_subset_modelAggClass :
    witnessOTClass ⊆ modelAggClass witnessOTCand := by
  rintro _ ⟨c, ⟨hc0, _⟩, rfl⟩
  rw [modelAggClass_def]
  refine ⟨fun j ↦ if j = 0 then 1 else c, fun j ↦ by fin_cases j <;> simp [hc0],
    funext fun x ↦ ?_⟩
  rw [Fin.sum_univ_two, witnessOTCand_def, witnessOTCand_def]
  simp

/-- Inhabits `modelAggClass` with non-constant combinations and verifies the LP reformulation. -/
theorem witness_modelAggClass_mem :
    (fun x : ℝ ↦ 2 + 3 * max 0 (min 2 x)) ∈ modelAggClass witnessOTCand ∧
      ∀ {κ : Type*} [Fintype κ] (dS1 : κ → ℝ × ℝ),
        IsAlg2Step1Minimizer (fun _ ↦ 0) (modelAggClass witnessOTCand) dS1
          (fun x ↦ 2 + 3 * max 0 (min 2 x)) ↔
        (∀ i, (dS1 i).2 ^ 2 ≤ 2 + 3 * max 0 (min 2 (dS1 i).1)) ∧
          ∀ c' : Fin 2 → ℝ, (∀ j, 0 ≤ c' j) →
            (∀ i, (dS1 i).2 ^ 2 ≤ c' 0 + c' 1 * max 0 (min 2 (dS1 i).1)) →
            empiricalExpectation dS1 (fun z ↦ 2 + 3 * max 0 (min 2 z.1)) ≤
              empiricalExpectation dS1 (fun z ↦ c' 0 + c' 1 * max 0 (min 2 z.1)) := by
  refine ⟨?_, fun dS1 ↦ ?_⟩
  · rw [modelAggClass_def]
    refine ⟨fun j ↦ if j = 0 then 2 else 3, fun j ↦ by fin_cases j <;> norm_num,
      funext fun x ↦ ?_⟩
    rw [Fin.sum_univ_two, witnessOTCand_def, witnessOTCand_def]; simp
  · rw [isAlg2Step1Minimizer_modelAggClass_iff]
    have hsum : ∀ (c' : Fin 2 → ℝ) (x : ℝ),
        ∑ j : Fin 2, c' j * witnessOTCand j x = c' 0 + c' 1 * max 0 (min 2 x) := fun c' x ↦ by
      rw [Fin.sum_univ_two, witnessOTCand_def, witnessOTCand_def]; simp
    constructor
    · rintro ⟨c, _, heq, hfeas, hmin⟩
      have heq' : (fun z : ℝ × ℝ ↦ ∑ j : Fin 2, c j * witnessOTCand j z.1) =
          fun z ↦ 2 + 3 * max 0 (min 2 z.1) := funext fun z ↦ (congrFun heq z.1).symm
      refine ⟨fun i ↦ ?_, fun c' hc' hfeas' ↦ ?_⟩
      · have h1 := hfeas i
        rw [resSq_zero, ← congrFun heq (dS1 i).1] at h1
        exact h1
      · have h2 := hmin c' hc' fun i ↦ by rw [resSq_zero, hsum]; exact hfeas' i
        rw [heq'] at h2
        simpa only [hsum] using h2
    · rintro ⟨hfeas, hmin⟩
      have hsum23 : ∀ x,
          ∑ j : Fin 2, (if j = 0 then (2 : ℝ) else 3) * witnessOTCand j x =
            2 + 3 * max 0 (min 2 x) := fun x ↦ by
        rw [hsum]; simp
      refine ⟨fun j ↦ if j = 0 then 2 else 3, fun j ↦ by fin_cases j <;> norm_num,
        funext fun x ↦ (hsum23 x).symm, fun i ↦ ?_, fun c' hc' hfeas' ↦ ?_⟩
      · rw [resSq_zero, hsum23]; exact hfeas i
      · have h2 := hmin c' hc' fun i ↦ by
          rw [← hsum c', ← resSq_zero (dS1 i)]; exact hfeas' i
        simpa only [hsum23, hsum] using h2

theorem hasCountablePointwiseDense_witnessOTClass :
    HasCountablePointwiseDense witnessOTClass := by
  rw [witnessOTClass_def]; exact paramClass_hasCountablePointwiseDense _

theorem measurable_witnessOTClass : ∀ f ∈ witnessOTClass, Measurable f := by
  rintro f ⟨c, _, rfl⟩
  exact (continuous_const.add (continuous_const.mul witnessOTClass_phi_cont)).measurable

theorem witnessOTClass_bounds {f : ℝ → ℝ} (hf : f ∈ witnessOTClass) (x : ℝ) :
    1 ≤ f x ∧ f x ≤ 3 := by
  rw [witnessOTClass_def] at hf
  simpa only [show (1 + 2 : ℝ) = 3 by norm_num] using
    paramClass_mem_bounds witnessOTClass_phi_bounds hf x

theorem witnessOTClass_lipschitz :
    ∀ f ∈ witnessOTClass, ∀ x y : ℝ, |f x - f y| ≤ 1 * dist x y := by
  rintro _ ⟨c, ⟨hc0, hc1⟩, rfl⟩ x y
  rw [one_mul, Real.dist_eq, show (1 + c * max 0 (min 2 x)) - (1 + c * max 0 (min 2 y)) =
      c * (max 0 (min 2 x) - max 0 (min 2 y)) by ring, abs_mul, abs_of_nonneg hc0]
  have hphi : |max (0 : ℝ) (min 2 x) - max 0 (min 2 y)| ≤ |x - y| := by
    have h1 : |max (0 : ℝ) (min 2 x) - max 0 (min 2 y)| ≤ |min (2 : ℝ) x - min 2 y| :=
      (abs_max_sub_max_le_max 0 (min 2 x) 0 (min 2 y)).trans_eq (by simp)
    have h2 : |min (2 : ℝ) x - min 2 y| ≤ |x - y| :=
      (abs_min_sub_min_le_max 2 x 2 y).trans_eq (by simp)
    exact h1.trans h2
  calc c * |max 0 (min 2 x) - max 0 (min 2 y)|
      ≤ 1 * |max 0 (min 2 x) - max 0 (min 2 y)| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
    _ ≤ |x - y| := by simpa only [one_mul] using hphi

private lemma witnessOT_P_S_ae_sq_lt_one : ∀ᵐ z ∂witnessOT_P_S, z.2 ^ 2 < 1 := by
  have hm : MeasurableSet {y : ℝ | ¬ y ^ 2 < 1} :=
    (measurableSet_lt (measurable_id.pow_const 2) measurable_const).compl
  rw [ae_iff, show {z : ℝ × ℝ | ¬ z.2 ^ 2 < 1} = Prod.snd ⁻¹' {y : ℝ | ¬ y ^ 2 < 1} from rfl,
    ← Measure.map_apply measurable_snd hm, witnessOT_P_S_map_snd]
  exact ae_iff.mp witnessCondMeasure_ae_sq_lt_one

private lemma witnessOT_P_T_ae_sq_lt_one : ∀ᵐ z ∂witnessOT_P_T, z.2 ^ 2 < 1 := by
  have hm : MeasurableSet {y : ℝ | ¬ y ^ 2 < 1} :=
    (measurableSet_lt (measurable_id.pow_const 2) measurable_const).compl
  rw [ae_iff, show {z : ℝ × ℝ | ¬ z.2 ^ 2 < 1} = Prod.snd ⁻¹' {y : ℝ | ¬ y ^ 2 < 1} from rfl,
    ← Measure.map_apply measurable_snd hm, witnessOT_P_T_map_snd]
  exact ae_iff.mp witnessCondMeasure_ae_sq_lt_one

private lemma witnessOT_f_one_mem : (fun _ : ℝ ↦ (1 : ℝ)) ∈ witnessOTClass :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, funext fun x ↦ by ring⟩

private lemma witnessOT_transportMinWidth_eq_one :
    transportMinWidth witnessOT_P_T witnessT0 witnessOTClass = 1 := by
  rw [transportMinWidth_def]
  have h1_mem : (fun _ : ℝ ↦ (1 : ℝ)) ∈
      {f ∈ witnessOTClass | Integrable (fun z ↦ f (witnessT0 z.1)) witnessOT_P_T ∧
        ∀ᵐ z ∂witnessOT_P_T, z.2 ^ 2 ≤ f (witnessT0 z.1)} :=
    ⟨witnessOT_f_one_mem, integrable_const 1, witnessOT_P_T_ae_sq_lt_one.mono fun _ hz ↦ hz.le⟩
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow ((fun f : ℝ → ℝ ↦ ∫ z, f (witnessT0 z.1) ∂witnessOT_P_T) ''
        {f ∈ witnessOTClass | Integrable (fun z ↦ f (witnessT0 z.1)) witnessOT_P_T ∧
          ∀ᵐ z ∂witnessOT_P_T, z.2 ^ 2 ≤ f (witnessT0 z.1)}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨f, ⟨hf, hint, _⟩, rfl⟩
      calc (1 : ℝ) = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂witnessOT_P_T := by simp
        _ ≤ ∫ z, f (witnessT0 z.1) ∂witnessOT_P_T :=
          integral_mono (integrable_const 1) hint fun z ↦ (witnessOTClass_bounds hf _).1
    have hcs := csInf_le hbdd (mem_image_of_mem _ h1_mem)
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using hcs
  · refine le_csInf (Set.Nonempty.image _ ⟨_, h1_mem⟩) ?_
    rintro _ ⟨f, ⟨hf, hint, _⟩, rfl⟩
    calc (1 : ℝ) = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂witnessOT_P_T := by simp
      _ ≤ ∫ z, f (witnessT0 z.1) ∂witnessOT_P_T :=
        integral_mono (integrable_const 1) hint fun z ↦ (witnessOTClass_bounds hf _).1

private lemma witnessOT_isAlg2Step1Minimizer_one_ae {m : ℕ} :
    ∀ᵐ dS1 ∂(Measure.pi fun _ : Fin m ↦ witnessOT_P_S),
      IsAlg2Step1Minimizer (fun _ ↦ 0) witnessOTClass dS1 (fun _ ↦ 1) := by
  have hae : ∀ᵐ dS1 ∂(Measure.pi fun _ : Fin m ↦ witnessOT_P_S),
      ∀ i : Fin m, (dS1 i).2 ^ 2 < 1 :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin m ↦ witnessOT_P_S) i).map_eq.symm ▸
        witnessOT_P_S_ae_sq_lt_one)
  filter_upwards [hae] with dS1 hdS1
  rw [isAlg2Step1Minimizer_def]
  refine ⟨witnessOT_f_one_mem, fun i ↦ by rw [resSq_zero]; exact (hdS1 i).le,
    fun g hg _ ↦ empiricalExpectation_mono fun i ↦ (witnessOTClass_bounds hg (dS1 i).1).1⟩

/-- Joint intended-domain instantiation of `thm_width_OT` on
`(witnessOT_P_S, witnessOT_P_T, witnessT0, THat, witnessOTClass)` with perturbed estimated
transport map `THat x = x + 1 + 1 / 100`, including `IsAlg2Step1Minimizer` non-vacuity. -/
theorem witness_thm_width_OT {n_S : ℕ} (hn : 0 < n_S) {t : ℝ} (ht : 0 ≤ t) :
    let THat : ℝ → ℝ := fun x ↦ x + 1 + 1 / 100
    (∀ᵐ dS1 ∂(Measure.pi fun _ : Fin n_S ↦ witnessOT_P_S),
      IsAlg2Step1Minimizer (fun _ ↦ 0) witnessOTClass dS1 (fun _ ↦ 1)) ∧
    (1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin n_S ↦ witnessOT_P_S).real
        {dS1 : Fin n_S → ℝ × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) witnessOTClass dS1 fHat →
          ∫ z, fHat (THat z.1) ∂witnessOT_P_T ≤
            1 + 4 * paperRademacher n_S (witnessOT_P_S.map Prod.fst) witnessOTClass +
              1 / 100 + 12 * √(t / (2 * (n_S : ℝ)))}) := by
  intro THat
  have hTHat_meas : Measurable THat :=
    (measurable_id.add_const 1).add_const (1 / 100)
  have hdist_eq : ∀ x, dist (THat x) (witnessT0 x) = 1 / 100 := fun x ↦ by
    dsimp only [THat]; rw [witnessT0_def, Real.dist_eq]
    norm_num [show x + 1 + 1 / 100 - (x + 1) = 1 / 100 by ring]
  have hdist_int : Integrable (fun z : ℝ × ℝ ↦ dist (THat z.1) (witnessT0 z.1)) witnessOT_P_T := by
    simp_rw [hdist_eq]; exact integrable_const _
  have hne : {f ∈ witnessOTClass | ∀ᵐ z ∂witnessOT_P_T, z.2 ^ 2 ≤ f (witnessT0 z.1)}.Nonempty :=
    ⟨fun _ ↦ 1, witnessOT_f_one_mem, witnessOT_P_T_ae_sq_lt_one.mono fun _ hz ↦ hz.le⟩
  have hthm := thm_width_OT (B_ℱ := 3) (L_ℱ := 1) witness_isTransportShift hTHat_meas hdist_int hn
    hasCountablePointwiseDense_witnessOTClass measurable_witnessOTClass (by norm_num)
    (fun f hf x ↦ by
      have hb := witnessOTClass_bounds hf x
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    witnessOTClass_lipschitz hne ht
  refine ⟨witnessOT_isAlg2Step1Minimizer_one_ae, ?_⟩
  simpa only [hdist_eq, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul,
    witnessOT_transportMinWidth_eq_one, show (4 * (3 : ℝ) : ℝ) = 12 by norm_num] using hthm

/-- Joint intended-domain instantiation of `lem_lambda_less_1_tail_bound` on
`(witnessOT_P_S, witnessOTClass)`. -/
theorem witness_lem_lambda_less_1_tail_bound {m : ℕ} (hm : 0 < m)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ witnessOT_P_S).real
        {dS1 : Fin m → ℝ × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) witnessOTClass dS1 fHat →
          witnessOT_P_S.real {z : ℝ × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤
            (4 / δ) * paperRademacher (2 * m) (witnessOT_P_S.map Prod.fst) witnessOTClass +
              √(t / (2 * (m : ℝ)))} :=
  lem_lambda_less_1_tail_bound (P_S := witnessOT_P_S) hm
    hasCountablePointwiseDense_witnessOTClass measurable_witnessOTClass
    (fun f hf x ↦ by
      have hb := witnessOTClass_bounds hf x
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    hδ ht

/-- Full joint intended-domain instantiation of `thm_OT_alpha_joint` on
`(witnessOT_P_S, witnessOT_P_T, witnessT0, THat, witnessOTClass)` with `α_cov = 1 / 2`, `δ = 1`,
and `G = 1`, proving existence of a sample size `m ≥ 2` (`m = 2 ^ 25`) meeting both `hrad_small`
and `hsize` with coverage concentration strictly exceeding `1 / 2`. -/
theorem witness_thm_OT_alpha_joint :
    let THat : ℝ → ℝ := fun x ↦ x + 1 + 1 / 100
    ∃ m : ℕ, 2 ≤ m ∧
      let n_S : ℕ := 2 * m
      let Pm := Measure.pi fun _ : Fin m ↦ witnessOT_P_S
      let fInit : (Fin m → ℝ × ℝ) → ℝ → ℝ := fun _ _ ↦ 1
      1 / 2 ≤ 1 - 3 * (n_S : ℝ) ^ (-10 : ℝ) ∧
        1 - 3 * (n_S : ℝ) ^ (-10 : ℝ) ≤
          (Pm.prod Pm).real
            {p : (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ) |
              |witnessOT_P_T.real {z : ℝ × ℝ |
                  alg2ShrinkageLevel (fun _ ↦ 0) 1 (1 / 2) (fInit p.1) p.2 *
                    (fInit p.1 (THat z.1) + 1) ≤ z.2 ^ 2} - 1 / 2| ≤
                150 * √(Real.log (n_S : ℝ) / (n_S : ℝ)) + 1 / 100} := by
  intro THat
  let m : ℕ := 2 ^ 25
  refine ⟨m, by dsimp only [m]; norm_num, ?_⟩
  intro n_S Pm fInit
  have hTHat_meas : Measurable THat :=
    (measurable_id.add_const 1).add_const (1 / 100)
  have hdist_eq : ∀ x, dist (THat x) (witnessT0 x) = 1 / 100 := fun x ↦ by
    dsimp only [THat]; rw [witnessT0_def, Real.dist_eq]
    norm_num [show x + 1 + 1 / 100 - (x + 1) = 1 / 100 by ring]
  have hdist_int : Integrable (fun z : ℝ × ℝ ↦ dist (THat z.1) (witnessT0 z.1)) witnessOT_P_T := by
    simp_rw [hdist_eq]; exact integrable_const _
  have hmap_prob : IsProbabilityMeasure (witnessOT_P_S.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hrad_le : paperRademacher (2 * m) (witnessOT_P_S.map Prod.fst) witnessOTClass ≤ 9 / 512 := by
    have h1 := paramClass_paperRademacher_le (P := witnessOT_P_S.map Prod.fst)
      (m := 2 * m) (by dsimp only [m]; positivity) witnessOTClass_phi_cont (by norm_num)
      witnessOTClass_phi_bounds
    rw [← witnessOTClass_def] at h1
    have hsqrt_eq : √((2 * m : ℕ) : ℝ) = 8192 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8192)]
      congr 1; dsimp only [m]; norm_num
    rw [hsqrt_eq] at h1
    linarith [h1]
  have hlog_ub : Real.log ((2 * m : ℕ) : ℝ) ≤ 26 := by
    have hpow_eq : ((2 * m : ℕ) : ℝ) = (2 : ℝ) ^ (26 : ℕ) := by dsimp only [m]; norm_num
    rw [hpow_eq, Real.log_pow, Nat.cast_ofNat]
    linarith [log_two_lt_one]
  have hsqrt_log_le :
      √(10 * Real.log ((2 * m : ℕ) : ℝ) / (2 * (m : ℝ))) ≤ 1 / 8 := by
    have hnum : 10 * Real.log ((2 * m : ℕ) : ℝ) ≤ 260 := by linarith
    have hdiv : 10 * Real.log ((2 * m : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ (1 / 8 : ℝ) ^ 2 := by
      calc 10 * Real.log ((2 * m : ℕ) : ℝ) / (2 * (m : ℝ))
          ≤ 260 / (2 * (m : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (1 / 8 : ℝ) ^ 2 := by dsimp only [m]; norm_num
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))
  have hrad_small :
      (4 / (1 : ℝ)) * paperRademacher (2 * m) (witnessOT_P_S.map Prod.fst) witnessOTClass +
        √(10 * Real.log ((2 * m : ℕ) : ℝ) / (2 * (m : ℝ))) ≤ (1 / 2 : ℝ) / 2 := by
    linarith [hrad_le, hsqrt_log_le]
  have hsize : 60 * Real.log ((2 * m : ℕ) : ℝ) ≤ (m : ℝ) * (1 / 2) := by
    have h1 : 60 * Real.log ((2 * m : ℕ) : ℝ) ≤ 1560 := by linarith
    have h2 : (1560 : ℝ) ≤ (m : ℝ) * (1 / 2) := by dsimp only [m]; norm_num
    exact h1.trans h2
  have hprob_ge : (1 / 2 : ℝ) ≤ 1 - 3 * (n_S : ℝ) ^ (-10 : ℝ) := by
    have hge2 : (2 : ℝ) ≤ (n_S : ℝ) := by dsimp only [n_S, m]; norm_num
    have hrpow : (n_S : ℝ) ^ (-10 : ℝ) ≤ (2 : ℝ) ^ (-10 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg zero_le_two]
      exact inv_anti₀ (by positivity) (by gcongr)
    have h2n10 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by norm_num
    linarith [hrpow, h2n10]
  have hjoint := thm_OT_alpha_joint (m := m) (B_ℱ := 3) (L_ℱ := 1) (δ := 1) (α_cov := 1 / 2)
    witness_isTransportShift witness_hasCondSqLipschitzCDF zero_le_one hTHat_meas hdist_int
    (by dsimp only [m]; norm_num) hasCountablePointwiseDense_witnessOTClass
    measurable_witnessOTClass
    (fun f hf x ↦ by
      have hb := witnessOTClass_bounds hf x
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    witnessOTClass_lipschitz zero_le_one zero_lt_one (by norm_num) (by norm_num)
    (fInit := fInit) measurable_const (fun _ _ ↦ zero_le_one) witnessOT_isAlg2Step1Minimizer_one_ae
    hrad_small hsize
  refine ⟨hprob_ge, ?_⟩
  simpa only [hdist_eq, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] using hjoint

end Section3Model

end

end Papers.arxiv_2405_10302
