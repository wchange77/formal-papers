module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Meng He, Chuan Huang, Hengtao He,
   Shenghui Song, Jun Zhang, Khaled B. Letaief, "Model-Driven Deep Learning for Distributed
   Detection with Binary Quantization", arXiv:2404.00309 (v1), https://arxiv.org/abs/2404.00309v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_00309.SystemModel

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Chernoff Moments, Average Chernoff Information, and Minimum Attainment

This module formalizes Chernoff moments, product factorizations across independent sensor
channels, the $K$-sensor average extended-nonnegative Chernoff information `avgChernoffInf` and
real-valued Chernoff informations (building on `InformationTheory.hellingerIntegral` and
`InformationTheory.renyiDiv`), the Rényi divergence bridge `avgChernoffInf_eq_iSup_renyiDiv`, and
minimum attainment on $[0, 1]$ for Guo et al. (`arXiv:2404.00309v1`, Section III and Appendix A).

## Main declarations

* `Papers.arxiv_2404_00309.chernoffMoment`: real-valued Chernoff moment
  $M_\alpha(\mu_0, \mu_1) = \sum_{u \in U} \mu_0(\{u\})^\alpha \mu_1(\{u\})^{1-\alpha}$, with
  nonnegativity, boundary evaluations at $\alpha \in \{0, 1\}$, AM–GM upper bound `≤ 1` on
  $[0, 1]$, Hellinger integral equivalence `chernoffMoment_eq_hellingerIntegral` on $(0, 1)$, and
  product factorization `chernoffMoment_pi` across independent sensor channels.
* `Papers.arxiv_2404_00309.avgChernoffInf`, `Papers.arxiv_2404_00309.chernoffInfReal`,
  `Papers.arxiv_2404_00309.avgChernoffInfReal`: $K$-sensor average extended-nonnegative Chernoff
  information (defined directly from `InformationTheory.hellingerIntegral`) and real-valued
  Chernoff informations, together with the Rényi divergence bridge
  `avgChernoffInf_eq_iSup_renyiDiv`, `avgChernoffInf_one_def`, `avgChernoffInf_self`, and
  attainment / coincidence results `exists_isMinOn_chernoffMoment` and
  `ofReal_avgChernoffInfReal_eq_avgChernoffInf`.

## Source correspondence

* `\label{lem:glob_opt_identical_quantizer}`,
  `\label{eq:Chernoff_info_def}`: `chernoffMoment`, `chernoffMoment_pi`,
  `chernoffMoment_jointQuantizedLaw`, `avgChernoffInf`, `chernoffInfReal`, `avgChernoffInfReal`,
  `exists_isMinOn_chernoffMoment`, `ofReal_avgChernoffInfReal_eq_avgChernoffInf`.

## Formalization notes

* Builds directly on `PaperLib.InformationTheory.Renyi.Divergence`
  (`InformationTheory.hellingerIntegral` and `InformationTheory.renyiDiv`) to define the
  $K$-sensor average Chernoff information `avgChernoffInf` and its real-valued wrapper
  `avgChernoffInfReal`.
* Under the convention $0^0 = 1$, $M_\alpha(\mu_0, \mu_1)$ has upward endpoint jumps at
  $\alpha \in \{0, 1\}$ when $\mu_0$ and $\mu_1$ have different supports, so the infimum in
  `chernoffInfReal` is always attained by the overlap-restricted moment `chernoffOverlapMoment`
  (`exists_isMinOn_chernoffOverlapMoment`) and by `chernoffMoment` itself whenever $\mu_0$ and
  $\mu_1$ share the same null sets (`exists_isMinOn_chernoffMoment`). See
  `Papers/arxiv_2404_00309/README.md` for details.
-/

@[expose] public section

namespace Papers.arxiv_2404_00309

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ### Chernoff moments and product factorization -/

section ChernoffMoments

/-- Real-valued Chernoff moment of order $\alpha \in \mathbb{R}$ between finite-alphabet measures
$\mu_0$ and $\mu_1$:
$$M_\alpha(\mu_0, \mu_1) = \sum_{u \in U} \mu_0(\{u\})^\alpha \mu_1(\{u\})^{1-\alpha}.$$ -/
noncomputable def chernoffMoment {U : Type*} [Fintype U] [MeasurableSpace U]
    (α : ℝ) (μ₀ μ₁ : Measure U) : ℝ :=
  ∑ u : U, (μ₀.real {u}) ^ α * (μ₁.real {u}) ^ (1 - α)

theorem chernoffMoment_def {U : Type*} [Fintype U] [MeasurableSpace U]
    (α : ℝ) (μ₀ μ₁ : Measure U) :
    chernoffMoment α μ₀ μ₁ = ∑ u : U, (μ₀.real {u}) ^ α * (μ₁.real {u}) ^ (1 - α) := rfl

@[simp]
theorem chernoffMoment_nonneg {U : Type*} [Fintype U] [MeasurableSpace U]
    (α : ℝ) (μ₀ μ₁ : Measure U) :
    0 ≤ chernoffMoment α μ₀ μ₁ := by
  rw [chernoffMoment_def]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)

@[simp]
theorem chernoffMoment_zero {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (μ₀ μ₁ : Measure U) [IsProbabilityMeasure μ₁] :
    chernoffMoment 0 μ₀ μ₁ = 1 := by
  rw [chernoffMoment_def]
  simp [sum_measureReal_singleton]

@[simp]
theorem chernoffMoment_one {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (μ₀ μ₁ : Measure U) [IsProbabilityMeasure μ₀] :
    chernoffMoment 1 μ₀ μ₁ = 1 := by
  rw [chernoffMoment_def]
  simp [sum_measureReal_singleton]

/-- Weighted AM–GM upper bound on the Chernoff moment for probability measures:
$M_\alpha(\mu_0, \mu_1) \le 1$ for all $\alpha \in [0, 1]$. -/
theorem chernoffMoment_le_one {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (μ₀ μ₁ : Measure U)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    chernoffMoment α μ₀ μ₁ ≤ 1 := by
  rw [chernoffMoment_def]
  calc
    ∑ u : U, (μ₀.real {u}) ^ α * (μ₁.real {u}) ^ (1 - α)
      ≤ ∑ u : U, (α * μ₀.real {u} + (1 - α) * μ₁.real {u}) :=
        Finset.sum_le_sum fun u _ ↦ Real.geom_mean_le_arith_mean2_weighted
          hα.1 (sub_nonneg.2 hα.2) measureReal_nonneg measureReal_nonneg (add_sub_cancel α 1)
    _ = α * (∑ u : U, μ₀.real {u}) + (1 - α) * (∑ u : U, μ₁.real {u}) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by
        rw [sum_measureReal_singleton, sum_measureReal_singleton]
        simp

/-- Bridge between `chernoffMoment` and `InformationTheory.hellingerIntegral` for finite measures
on a finite measurable space with measurable singletons and $0 < \alpha < 1$. -/
theorem chernoffMoment_eq_hellingerIntegral {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (μ₀ μ₁ : Measure U)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal (chernoffMoment α μ₀ μ₁) =
      InformationTheory.hellingerIntegral α μ₀ μ₁ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα₁.le
  rw [chernoffMoment_def, InformationTheory.hellingerIntegral_fintype μ₀ hα₀ hα₁,
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦
      mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hα₀.le,
    ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg h1α,
    measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ₀ {u}),
    ENNReal.ofReal_toReal (measure_ne_top μ₁ {u})]

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Multiplicative factorization of Chernoff moments across product measures on
$\mathrm{Fin}\ K \to \mathrm{Fin}\ L$. -/
theorem chernoffMoment_pi {K L : ℕ} (μ₀ μ₁ : Fin K → Measure (Fin L))
    [∀ k, IsFiniteMeasure (μ₀ k)] [∀ k, IsFiniteMeasure (μ₁ k)] (α : ℝ) :
    chernoffMoment α (Measure.pi μ₀) (Measure.pi μ₁) =
      ∏ k : Fin K, chernoffMoment α (μ₀ k) (μ₁ k) := by
  rw [chernoffMoment_def]
  simp only [chernoffMoment_def]
  have hterm : ∀ u : Fin K → Fin L,
      ((Measure.pi μ₀).real {u}) ^ α * ((Measure.pi μ₁).real {u}) ^ (1 - α) =
        ∏ k : Fin K, ((μ₀ k).real {u k}) ^ α * ((μ₁ k).real {u k}) ^ (1 - α) := by
    intro u
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
      measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
      real_prod_rpow _ _ (fun _ _ ↦ ENNReal.toReal_nonneg),
      real_prod_rpow _ _ (fun _ _ ↦ ENNReal.toReal_nonneg),
      ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hterm]
  exact (Fintype.prod_sum fun (k : Fin K) (u : Fin L) ↦
    ((μ₀ k).real {u}) ^ α * ((μ₁ k).real {u}) ^ (1 - α)).symm

/-- Product factorization of the joint Chernoff moment across $K$ distributed sensors:
$M_\alpha(p(\cdot \mid H_0), p(\cdot \mid H_1)) =
  \prod_{k=1}^K M_\alpha(p_k(\cdot \mid H_0), p_k(\cdot \mid H_1))$. -/
theorem chernoffMoment_jointQuantizedLaw {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Fin K → Kernel Ω (Fin L))
    [∀ k, IsMarkovKernel (κ k)] (α : ℝ) :
    chernoffMoment α (jointQuantizedLaw obsLaw κ 0) (jointQuantizedLaw obsLaw κ 1) =
      ∏ k : Fin K, chernoffMoment α
        (sensorQuantizedLaw obsLaw (κ k) 0) (sensorQuantizedLaw obsLaw (κ k) 1) := by
  rw [jointQuantizedLaw_def, jointQuantizedLaw_def]
  exact chernoffMoment_pi _ _ α

end ChernoffMoments

/-! ### Chernoff information, Rényi divergence bridge, and minimum attainment -/

section ChernoffInformation

/-- Average per-sensor extended-nonnegative Chernoff information across $K$ sensors:
$$\bar{C}_K(P) =
  \frac{1}{K} \sup_{\alpha \in (0, 1)} \left(-\log H_\alpha(P_0 \Vert P_1)\right)^+.$$ -/
noncomputable def avgChernoffInf (K : ℕ) {L : ℕ}
    (P : Fin 2 → Measure (Fin K → Fin L)) : ℝ≥0∞ :=
  (⨆ α : Set.Ioo (0 : ℝ) 1,
    (-ENNReal.log (InformationTheory.hellingerIntegral (α : ℝ) (P 0) (P 1))).toENNReal) /
      (K : ℝ≥0∞)

theorem avgChernoffInf_def (K : ℕ) {L : ℕ} (P : Fin 2 → Measure (Fin K → Fin L)) :
    avgChernoffInf K P =
      (⨆ α : Set.Ioo (0 : ℝ) 1,
        (-ENNReal.log (InformationTheory.hellingerIntegral (α : ℝ) (P 0) (P 1))).toENNReal) /
          (K : ℝ≥0∞) := rfl

theorem avgChernoffInf_one_def {L : ℕ} (P : Fin 2 → Measure (Fin 1 → Fin L)) :
    avgChernoffInf 1 P =
      ⨆ α : Set.Ioo (0 : ℝ) 1,
        (-ENNReal.log (InformationTheory.hellingerIntegral (α : ℝ) (P 0) (P 1))).toENNReal := by
  rw [avgChernoffInf_def, Nat.cast_one, div_one]

@[simp]
theorem avgChernoffInf_self (K : ℕ) {L : ℕ} (μ : Measure (Fin K → Fin L))
    [IsProbabilityMeasure μ] :
    avgChernoffInf K (fun _ ↦ μ) = 0 := by
  rw [avgChernoffInf_def]
  have hsup :
      (⨆ α : Set.Ioo (0 : ℝ) 1,
        (-ENNReal.log (InformationTheory.hellingerIntegral (α : ℝ) μ μ)).toENNReal) = 0 := by
    refine le_antisymm (iSup_le fun α ↦ ?_) bot_le
    rw [InformationTheory.hellingerIntegral_self μ α.2.1.le, measure_univ, ENNReal.log_one,
      neg_zero, EReal.toENNReal_zero]
  rw [hsup, ENNReal.zero_div]

/-- Bridge between `avgChernoffInf` and Rényi divergence:
$\bar{C}_K(P) = \frac{1}{K} \sup_{\alpha \in (0, 1)} (1 - \alpha) D_\alpha(P_0 \Vert P_1)$. -/
theorem avgChernoffInf_eq_iSup_renyiDiv (K : ℕ) {L : ℕ}
    (P : Fin 2 → Measure (Fin K → Fin L)) :
    avgChernoffInf K P =
      (⨆ α : Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - (α : ℝ)) *
          InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ)) (P 0) (P 1)) /
            (K : ℝ≥0∞) := by
  rw [avgChernoffInf_def]
  congr 1
  refine iSup_congr fun α ↦ ?_
  have hα₀ : (0 : ℝ) < α := α.2.1
  have hα₁ : (α : ℝ) < 1 := α.2.2
  have h1α : (0 : ℝ) < 1 - α := sub_pos.2 hα₁
  have hinv : (((α : ℝ) - 1)⁻¹ : ℝ) = -((1 - (α : ℝ))⁻¹ : ℝ) := by rw [← inv_neg, neg_sub]
  rw [InformationTheory.renyiDiv_ofReal hα₀ hα₁.ne, hinv, EReal.coe_neg, neg_mul, ← mul_neg,
    EReal.toENNReal_mul (EReal.coe_nonneg.2 (inv_nonneg.2 h1α.le)), EReal.real_coe_toENNReal,
    ← mul_assoc, ← ENNReal.ofReal_mul h1α.le, mul_inv_cancel₀ h1α.ne', ENNReal.ofReal_one,
    one_mul]

/-- Real-valued Chernoff information between finite-alphabet measures $\mu_0$ and $\mu_1$:
$$C_{\mathbb{R}}(\mu_0, \mu_1) = -\inf_{\alpha \in [0, 1]} \log M_\alpha(\mu_0, \mu_1).$$ -/
noncomputable def chernoffInfReal {U : Type*} [Fintype U] [MeasurableSpace U]
    (μ₀ μ₁ : Measure U) : ℝ :=
  - sInf ((fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) '' Set.Icc (0 : ℝ) 1)

theorem chernoffInfReal_def {U : Type*} [Fintype U] [MeasurableSpace U]
    (μ₀ μ₁ : Measure U) :
    chernoffInfReal μ₀ μ₁ =
      - sInf ((fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) '' Set.Icc (0 : ℝ) 1) := rfl

/-- Real-valued average per-sensor Chernoff information across $K$ sensors:
$\bar{C}_{K,\mathbb{R}}(P) = \frac{1}{K} C_{\mathbb{R}}(P_0, P_1)$. -/
noncomputable def avgChernoffInfReal (K : ℕ) {L : ℕ}
    (P : Fin 2 → Measure (Fin K → Fin L)) : ℝ :=
  chernoffInfReal (P 0) (P 1) / (K : ℝ)

theorem avgChernoffInfReal_def (K : ℕ) {L : ℕ} (P : Fin 2 → Measure (Fin K → Fin L)) :
    avgChernoffInfReal K P = chernoffInfReal (P 0) (P 1) / (K : ℝ) := rfl

/-- Overlap-restricted Chernoff moment summed over outcomes $u$ where both $\mu_0(\{u\}) > 0$
and $\mu_1(\{u\}) > 0$. -/
noncomputable def chernoffOverlapMoment {U : Type*} [Fintype U] [MeasurableSpace U]
    (α : ℝ) (μ₀ μ₁ : Measure U) : ℝ :=
  ∑ u : U, @ite ℝ (0 < μ₀.real {u} ∧ 0 < μ₁.real {u}) (Classical.propDecidable _)
    ((μ₀.real {u}) ^ α * (μ₁.real {u}) ^ (1 - α)) 0

theorem chernoffOverlapMoment_def {U : Type*} [Fintype U] [MeasurableSpace U]
    (α : ℝ) (μ₀ μ₁ : Measure U) :
    chernoffOverlapMoment α μ₀ μ₁ =
      ∑ u : U, @ite ℝ (0 < μ₀.real {u} ∧ 0 < μ₁.real {u}) (Classical.propDecidable _)
        ((μ₀.real {u}) ^ α * (μ₁.real {u}) ^ (1 - α)) 0 := rfl

@[simp]
theorem chernoffOverlapMoment_nonneg {U : Type*} [Fintype U] [MeasurableSpace U]
    (α : ℝ) (μ₀ μ₁ : Measure U) :
    0 ≤ chernoffOverlapMoment α μ₀ μ₁ := by
  rw [chernoffOverlapMoment_def]
  refine Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg measureReal_nonneg _)
  · exact le_rfl

theorem chernoffOverlapMoment_pos {U : Type*} [Fintype U] [MeasurableSpace U]
    {μ₀ μ₁ : Measure U} (hov : ∃ u : U, 0 < μ₀.real {u} ∧ 0 < μ₁.real {u}) (α : ℝ) :
    0 < chernoffOverlapMoment α μ₀ μ₁ := by
  rw [chernoffOverlapMoment_def]
  obtain ⟨u₀, hu₀⟩ := hov
  refine Finset.sum_pos' (fun _ _ ↦ by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg measureReal_nonneg _)
    · exact le_rfl) ⟨u₀, Finset.mem_univ u₀, ?_⟩
  rw [ite_eq_left hu₀]
  exact mul_pos (Real.rpow_pos_of_pos hu₀.1 _) (Real.rpow_pos_of_pos hu₀.2 _)

theorem chernoffOverlapMoment_le_chernoffMoment {U : Type*} [Fintype U] [MeasurableSpace U]
    (α : ℝ) (μ₀ μ₁ : Measure U) :
    chernoffOverlapMoment α μ₀ μ₁ ≤ chernoffMoment α μ₀ μ₁ := by
  rw [chernoffOverlapMoment_def, chernoffMoment_def]
  refine Finset.sum_le_sum fun _ _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg measureReal_nonneg _)

theorem chernoffOverlapMoment_eq_of_mem_Ioo {U : Type*} [Fintype U] [MeasurableSpace U]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (μ₀ μ₁ : Measure U) :
    chernoffOverlapMoment α μ₀ μ₁ = chernoffMoment α μ₀ μ₁ := by
  rw [chernoffOverlapMoment_def, chernoffMoment_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · rfl
  · rw [not_and_or] at hu
    rcases hu with h0 | h1
    · have hμ0 : μ₀.real {u} = 0 := le_antisymm (not_lt.1 h0) measureReal_nonneg
      simp [hμ0, Real.zero_rpow hα.1.ne']
    · have hμ1 : μ₁.real {u} = 0 := le_antisymm (not_lt.1 h1) measureReal_nonneg
      simp [hμ1, Real.zero_rpow (sub_pos.2 hα.2).ne']

theorem chernoffOverlapMoment_eq_of_same_support {U : Type*} [Fintype U] [MeasurableSpace U]
    {μ₀ μ₁ : Measure U} (hsupp : ∀ u : U, μ₀.real {u} = 0 ↔ μ₁.real {u} = 0) (α : ℝ) :
    chernoffOverlapMoment α μ₀ μ₁ = chernoffMoment α μ₀ μ₁ := by
  rw [chernoffOverlapMoment_def, chernoffMoment_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · rfl
  · rw [not_and_or] at hu
    have hzero : μ₀.real {u} = 0 ∧ μ₁.real {u} = 0 := by
      rcases hu with h0 | h1
      · have hμ0 : μ₀.real {u} = 0 := le_antisymm (not_lt.1 h0) measureReal_nonneg
        exact ⟨hμ0, (hsupp u).1 hμ0⟩
      · have hμ1 : μ₁.real {u} = 0 := le_antisymm (not_lt.1 h1) measureReal_nonneg
        exact ⟨(hsupp u).2 hμ1, hμ1⟩
    rw [hzero.1, hzero.2]
    by_cases hα : α = 0
    · subst hα; simp
    · simp [Real.zero_rpow hα]

theorem chernoffMoment_pos {U : Type*} [Fintype U] [MeasurableSpace U]
    {μ₀ μ₁ : Measure U} (hov : ∃ u : U, 0 < μ₀.real {u} ∧ 0 < μ₁.real {u}) (α : ℝ) :
    0 < chernoffMoment α μ₀ μ₁ :=
  lt_of_lt_of_le (chernoffOverlapMoment_pos hov α) (chernoffOverlapMoment_le_chernoffMoment α μ₀ μ₁)

private lemma continuous_sum_univ {U : Type*} [Fintype U] (f : U → ℝ → ℝ)
    (hf : ∀ u : U, Continuous (f u)) :
    Continuous (fun x : ℝ ↦ ∑ u : U, f u x) := by
  classical
  have h : ∀ s : Finset U, Continuous (fun x : ℝ ↦ ∑ u ∈ s, f u x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuous_chernoffOverlapMoment {U : Type*} [Fintype U] [MeasurableSpace U]
    (μ₀ μ₁ : Measure U) :
    Continuous (fun α : ℝ ↦ chernoffOverlapMoment α μ₀ μ₁) := by
  rw [funext fun α ↦ chernoffOverlapMoment_def α μ₀ μ₁]
  refine continuous_sum_univ _ fun u ↦ ?_
  by_cases hu : 0 < μ₀.real {u} ∧ 0 < μ₁.real {u}
  · simp only [ite_eq_left hu]
    exact Continuous.mul
      (Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hu.1.ne')
      (Continuous.rpow continuous_const (continuous_const.sub continuous_id)
        fun _ ↦ Or.inl hu.2.ne')
  · simp only [ite_eq_right hu]
    exact continuous_const

/-- Minimum attainment for the overlap-restricted Chernoff moment on $[0, 1]$ whenever
$\mu_0$ and $\mu_1$ have overlapping support, together with the exact formula for
`chernoffInfReal μ₀ μ₁`. -/
theorem exists_isMinOn_chernoffOverlapMoment {U : Type*} [Fintype U] [MeasurableSpace U]
    {μ₀ μ₁ : Measure U} (hov : ∃ u : U, 0 < μ₀.real {u} ∧ 0 < μ₁.real {u}) :
    ∃ α_opt ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun α : ℝ ↦ Real.log (chernoffOverlapMoment α μ₀ μ₁))
        (Set.Icc (0 : ℝ) 1) α_opt ∧
      chernoffInfReal μ₀ μ₁ = - Real.log (chernoffOverlapMoment α_opt μ₀ μ₁) := by
  have hcont : Continuous (fun α : ℝ ↦ Real.log (chernoffOverlapMoment α μ₀ μ₁)) :=
    (continuous_chernoffOverlapMoment μ₀ μ₁).log fun α ↦ (chernoffOverlapMoment_pos hov α).ne'
  obtain ⟨α_opt, hα_mem, hα_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hcont.continuousOn
  refine ⟨α_opt, hα_mem, hα_min, ?_⟩
  rw [chernoffInfReal_def]
  congr 1
  have hne : ((fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hle_inf : Real.log (chernoffOverlapMoment α_opt μ₀ μ₁) ≤
      sInf ((fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) '' Set.Icc (0 : ℝ) 1) := by
    refine le_csInf hne ?_
    rintro _ ⟨α, hα, rfl⟩
    exact (hα_min hα).trans (Real.log_le_log (chernoffOverlapMoment_pos hov α)
      (chernoffOverlapMoment_le_chernoffMoment α μ₀ μ₁))
  refine le_antisymm ?_ hle_inf
  have hbdd : BddBelow ((fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) '' Set.Icc (0 : ℝ) 1) :=
    ⟨Real.log (chernoffOverlapMoment α_opt μ₀ μ₁), fun _ hx ↦ by
      rcases hx with ⟨α, hα, rfl⟩
      exact (hα_min hα).trans (Real.log_le_log (chernoffOverlapMoment_pos hov α)
        (chernoffOverlapMoment_le_chernoffMoment α μ₀ μ₁))⟩
  have hclosure : α_opt ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo zero_ne_one]
  refine (isClosed_Ici.preimage hcont).closure_subset (closure_mono (fun α hα ↦ ?_) hclosure)
  simp only [Set.mem_preimage, Set.mem_Ici]
  rw [chernoffOverlapMoment_eq_of_mem_Ioo hα μ₀ μ₁]
  exact csInf_le hbdd ⟨α, Set.Ioo_subset_Icc_self hα, rfl⟩

/-- Minimum attainment for `chernoffMoment` on $[0, 1]$ when $\mu_0$ and $\mu_1$ have
overlapping support and matching null sets. -/
theorem exists_isMinOn_chernoffMoment {U : Type*} [Fintype U] [MeasurableSpace U]
    {μ₀ μ₁ : Measure U} (hov : ∃ u : U, 0 < μ₀.real {u} ∧ 0 < μ₁.real {u})
    (hsupp : ∀ u : U, μ₀.real {u} = 0 ↔ μ₁.real {u} = 0) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < chernoffMoment α μ₀ μ₁) ∧
      ∃ α_opt ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) (Set.Icc (0 : ℝ) 1) α_opt ∧
        chernoffInfReal μ₀ μ₁ = - Real.log (chernoffMoment α_opt μ₀ μ₁) := by
  refine ⟨fun α _ ↦ chernoffMoment_pos hov α, ?_⟩
  obtain ⟨α_opt, hα_mem, hα_min, heq⟩ := exists_isMinOn_chernoffOverlapMoment hov
  refine ⟨α_opt, hα_mem, ?_, ?_⟩
  · simpa [chernoffOverlapMoment_eq_of_same_support hsupp] using hα_min
  · simpa [chernoffOverlapMoment_eq_of_same_support hsupp] using heq

/-- Minimum attainment for `chernoffMoment` on $[0, 1]$ when $\mu_0$ and $\mu_1$ have full
positive support on a nonempty finite alphabet $U$. -/
theorem exists_isMinOn_chernoffMoment_of_pos {U : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace U] {μ₀ μ₁ : Measure U}
    (hμ₀ : ∀ u : U, 0 < μ₀.real {u}) (hμ₁ : ∀ u : U, 0 < μ₁.real {u}) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < chernoffMoment α μ₀ μ₁) ∧
      ∃ α_opt ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) (Set.Icc (0 : ℝ) 1) α_opt ∧
        chernoffInfReal μ₀ μ₁ = - Real.log (chernoffMoment α_opt μ₀ μ₁) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact exists_isMinOn_chernoffMoment ⟨u₀, hμ₀ u₀, hμ₁ u₀⟩
    fun u ↦ ⟨fun h ↦ absurd h (hμ₀ u).ne', fun h ↦ absurd h (hμ₁ u).ne'⟩

/-- Conversion between `(-ENNReal.log (ENNReal.ofReal x)).toENNReal` and
`ENNReal.ofReal (-Real.log x)` for positive real $x > 0$. -/
theorem neg_log_ofReal_toENNReal {x : ℝ} (hx : 0 < x) :
    (-ENNReal.log (ENNReal.ofReal x)).toENNReal = ENNReal.ofReal (-Real.log x) := by
  have h : ENNReal.ofReal x = EReal.exp ((Real.log x : ℝ) : EReal) := by
    rw [EReal.exp_coe, Real.exp_log hx]
  rw [h]
  simp [(Real.exp_pos _).not_ge]

/-- Coincidence of the `ENNReal` lift of `avgChernoffInfReal` with `avgChernoffInf` for
$K \ge 1$ sensors whenever $P_0$ and $P_1$ have overlapping support. -/
theorem ofReal_avgChernoffInfReal_eq_avgChernoffInf {K L : ℕ} [NeZero K]
    (P : Fin 2 → Measure (Fin K → Fin L)) [∀ n, IsFiniteMeasure (P n)]
    (hov : ∃ u : Fin K → Fin L, 0 < (P 0).real {u} ∧ 0 < (P 1).real {u}) :
    ENNReal.ofReal (avgChernoffInfReal K P) = avgChernoffInf K P := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  rw [avgChernoffInfReal_def, avgChernoffInf_def, ENNReal.ofReal_div_of_pos hK]
  simp only [ENNReal.ofReal_natCast]
  congr 1
  obtain ⟨α_opt, _, hα_min, heq⟩ := exists_isMinOn_chernoffOverlapMoment hov
  have hle :
      (⨆ α : Set.Ioo (0 : ℝ) 1,
        (-ENNReal.log (InformationTheory.hellingerIntegral (α : ℝ) (P 0) (P 1))).toENNReal) ≤
          ENNReal.ofReal (chernoffInfReal (P 0) (P 1)) := by
    refine iSup_le fun α ↦ ?_
    rw [← chernoffMoment_eq_hellingerIntegral (P 0) (P 1) α.2.1 α.2.2,
      neg_log_ofReal_toENNReal (chernoffMoment_pos hov (α : ℝ))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [chernoffInfReal_def, neg_le_neg_iff]
    have hbdd :
        BddBelow
          ((fun β : ℝ ↦ Real.log (chernoffMoment β (P 0) (P 1))) '' Set.Icc (0 : ℝ) 1) :=
      ⟨Real.log (chernoffOverlapMoment α_opt (P 0) (P 1)), fun _ hx ↦ by
        rcases hx with ⟨β, hβ, rfl⟩
        exact (hα_min hβ).trans (Real.log_le_log (chernoffOverlapMoment_pos hov β)
          (chernoffOverlapMoment_le_chernoffMoment β (P 0) (P 1)))⟩
    exact csInf_le hbdd ⟨(α : ℝ), Set.Ioo_subset_Icc_self α.2, rfl⟩
  refine le_antisymm ?_ hle
  rw [heq]
  have hcont : Continuous
      (fun α : ℝ ↦ ENNReal.ofReal (-Real.log (chernoffOverlapMoment α (P 0) (P 1)))) :=
    ENNReal.continuous_ofReal.comp
      ((continuous_chernoffOverlapMoment (P 0) (P 1)).log fun α ↦
        (chernoffOverlapMoment_pos hov α).ne').neg
  have hclosure : α_opt ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo zero_ne_one]
  refine (isClosed_Iic.preimage hcont).closure_subset (closure_mono (fun α hα ↦ ?_) hclosure)
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [chernoffOverlapMoment_eq_of_mem_Ioo hα (P 0) (P 1),
    ← neg_log_ofReal_toENNReal (chernoffMoment_pos hov α),
    chernoffMoment_eq_hellingerIntegral (P 0) (P 1) hα.1 hα.2]
  exact le_iSup (fun β : Set.Ioo (0 : ℝ) 1 ↦
    (-ENNReal.log (InformationTheory.hellingerIntegral (β : ℝ) (P 0) (P 1))).toENNReal) ⟨α, hα⟩

/-- Nonnegativity of `chernoffInfReal` for probability measures with overlapping support. -/
theorem chernoffInfReal_nonneg {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {μ₀ μ₁ : Measure U}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hov : ∃ u : U, 0 < μ₀.real {u} ∧ 0 < μ₁.real {u}) :
    0 ≤ chernoffInfReal μ₀ μ₁ := by
  obtain ⟨α_opt, hα_mem, _, heq⟩ := exists_isMinOn_chernoffOverlapMoment hov
  rw [heq, neg_nonneg]
  exact Real.log_nonpos (chernoffOverlapMoment_nonneg α_opt μ₀ μ₁)
    ((chernoffOverlapMoment_le_chernoffMoment α_opt μ₀ μ₁).trans
      (chernoffMoment_le_one μ₀ μ₁ hα_mem))

end ChernoffInformation

end Papers.arxiv_2404_00309
