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

public import Papers.arxiv_2404_00309.ChernoffOptimality
public import Papers.arxiv_2404_00309.MeanFusion
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Counterexamples and Repaired Statements

This module provides compiling Lean 4 counterexamples on genuine distributed-detection carriers
satisfying all standing assumptions of Guo et al. (`arXiv:2404.00309v1`), paired with sharp
repaired theorems, for three mathematical discrepancies in `Detection_Conf_Extended.tex`:

1. **Reversed Chernoff bound direction and dropped prior factor**:
   In Appendix A (`\label{append:proof_identical_quantizer}`,
   `\label{eq:Chernoff_Bound}`–`\label{eq:Chernoff_info_def}`), the source equates
   $C(H, \mathbf{u}) = -\frac{1}{K} \log P_E(H, \mathbf{u})$ with
   $-\frac{1}{K} \min_{0 \le \alpha \le 1} \log M_\alpha$ and writes the Chernoff bound
   inequalities with $\le$ instead of $\ge$.
   * `Papers.arxiv_2404_00309.erratum1_chernoff_bound_counterexample`: $K = 1, L = 2$ system
     with uniform priors, Lebesgue-density observations on $(0, 1)$, and a threshold binary
     quantizer where $P_E = 1 / 4$ and $\bar{C}_1 = -\log(\sqrt{3} / 2) < -\log(1 / 4)$.
   * `Papers.arxiv_2404_00309.repaired_chernoff_bound_witness`: sharp repaired inequality
     $\bar{C}_1(P) \le -\log P_E(H, \mathbf{u})$.
   * `Papers.arxiv_2404_00309.erratum1_finite_mapdep_heterogeneous_counterexample`: $K = 2, L = 2$
     real-observation model with priors $(1/20, 19/20)$ where a heterogeneous binary quantizer
     pair achieves finite-$K$ MAPDEP $93 / 2000$, strictly below both identical pairs
     ($47 / 1000$ and $19 / 400$).
2. **Equal Chernoff exponents do not imply conditionally i.i.d. quantized outputs**:
   In Appendix A, the source asserts that equality
   $\alpha_1^* = \cdots = \alpha_K^*$ in `\eqref{eq:Chernoff_Bound_New1}` implies that the
   quantized sensor reports are conditionally i.i.d. given $H$.
   * `Papers.arxiv_2404_00309.erratum2_equal_chernoff_exponents_not_iid`: $K = 2, L = 2$
     real-observation model on $(0, 1)$ with two distinct binary quantizers whose single-sensor
     Chernoff exponents are both uniquely minimized on $[0, 1]$ at $\alpha^* = 1 / 2$ and achieve
     equality in the mean decomposition, yet produce distinct conditional distributions and
     strictly smaller average Chernoff information than repeating the first quantizer.
   * `Papers.arxiv_2404_00309.repaired_chernoff_max_step`: repaired average-vs-supremum bound
     $(\sum_{k=1}^K f_k) / K \le \sup_k f_k$ on $\mathbb{R}_{\ge 0}^\infty$ justifying identical
     quantizer optimality without requiring equal minimizers to yield identical laws.
3. **Unnormalized empirical batch average for $\gamma_{\Phi, n}$**:
   In Section IV (`\label{sec:DL_Opt}`, `\label{eq:approximate_gamma_phi}` and the detector batch
   update), the empirical batch estimate $\gamma_{\Phi, n}$ is written as the unnormalized sum
   $\sum_{t=1}^B G_\Phi(x_{t, n})$ without dividing by $B$.
   * `Papers.arxiv_2404_00309.erratum3_unnormalized_batch_gamma_counterexample`: logistic
     controller $G(x) = (1 + e^{-x})^{-1} \in [0, 1]$ with $B = 2$ and $x_t = 1$, where the
     unnormalized sum exceeds $1$ ($1 - \gamma_{\Phi, n} < 0$), while the $1/B$-normalized
     average lies in $[0, 1]$.
   * `Papers.arxiv_2404_00309.repaired_normalized_batch_gamma_mem_Icc`: general $[0, 1]$
     invariance of the $1/B$-normalized empirical batch average for any $B \ge 1$.

## Source correspondence

* `\label{append:proof_identical_quantizer}`,
  `\label{eq:Chernoff_Bound}`–`\label{eq:Chernoff_info_def}`:
  `erratum1_chernoff_bound_counterexample`, `repaired_chernoff_bound_witness`,
  `erratum1_finite_mapdep_heterogeneous_counterexample`.
* `\label{append:proof_identical_quantizer}`, `\label{eq:Chernoff_Bound_New1}`:
  `erratum2_equal_chernoff_exponents_not_iid`, `repaired_chernoff_max_step`.
* `\label{sec:DL_Opt}`, `\label{eq:approximate_gamma_phi}`:
  `erratum3_unnormalized_batch_gamma_counterexample`, `repaired_normalized_batch_gamma_mem_Icc`.

## Formalization notes

All three items above are formalized with explicit counterexamples and sharp repairs in this
module; see `Papers/arxiv_2404_00309/README.md` under `## Formalization Notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_00309

/-! ### Piecewise-constant Lebesgue density and binary quantizer helpers -/

section PiecewiseDensityHelpers

private noncomputable def stepDensity {m : ℕ} (a b w : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin m, Set.indicator (Set.Ioo (a i) (b i)) (fun _ ↦ w i / (b i - a i)) x

private lemma measurable_stepDensity {m : ℕ} (a b w : Fin m → ℝ) :
    Measurable (stepDensity a b w) := by
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact measurable_const.indicator measurableSet_Ioo

private lemma stepDensity_nonneg {m : ℕ} (a b w : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    0 ≤ stepDensity a b w x := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact Set.indicator_nonneg (fun _ _ ↦ div_nonneg (hw i) (sub_pos.2 (hab i)).le) x

private lemma stepDensity_eq_zero_of_notMem {m : ℕ} (a b w : Fin m → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb1 : ∀ i, b i ≤ 1)
    {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    stepDensity a b w x = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  refine Set.indicator_of_notMem (fun hxi ↦ hx ?_) _
  exact ⟨(ha0 i).trans_lt hxi.1, hxi.2.trans_le (hb1 i)⟩

private noncomputable def stepMeasure {m : ℕ} (a b w : Fin m → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (stepDensity a b w x))

private lemma stepMeasure_apply {m : ℕ} (a b w : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i)
    {S : Set ℝ} (hS : MeasurableSet S) :
    stepMeasure a b w S =
      ∑ i : Fin m, ENNReal.ofReal (w i / (b i - a i)) * volume (S ∩ Set.Ioo (a i) (b i)) := by
  rw [stepMeasure, withDensity_apply _ hS]
  have hterm : ∀ i : Fin m,
      Measurable (fun x : ℝ ↦
        Set.indicator (Set.Ioo (a i) (b i))
          (fun _ ↦ ENNReal.ofReal (w i / (b i - a i))) x) :=
    fun i ↦ measurable_const.indicator measurableSet_Ioo
  have hfun : (fun x : ℝ ↦ ENNReal.ofReal (stepDensity a b w x)) =
      fun x : ℝ ↦ ∑ i : Fin m,
        Set.indicator (Set.Ioo (a i) (b i))
          (fun _ ↦ ENNReal.ofReal (w i / (b i - a i))) x := by
    ext x
    rw [stepDensity, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ div_nonneg (hw i) (sub_pos.2 (hab i)).le) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ Set.Ioo (a i) (b i) <;> simp [hx]
  simp_rw [hfun]
  have hsum_lintegral : ∀ s : Finset (Fin m),
      (∫⁻ x in S, ∑ i ∈ s,
        Set.indicator (Set.Ioo (a i) (b i))
          (fun _ ↦ ENNReal.ofReal (w i / (b i - a i))) x ∂volume) =
        ∑ i ∈ s, ∫⁻ x in S,
          Set.indicator (Set.Ioo (a i) (b i))
            (fun _ ↦ ENNReal.ofReal (w i / (b i - a i))) x ∂volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        have hadd :
            (fun x : ℝ ↦ ∑ j ∈ insert i s,
              Set.indicator (Set.Ioo (a j) (b j))
                (fun _ ↦ ENNReal.ofReal (w j / (b j - a j))) x) =
              fun x : ℝ ↦
                Set.indicator (Set.Ioo (a i) (b i))
                  (fun _ ↦ ENNReal.ofReal (w i / (b i - a i))) x +
                ∑ j ∈ s,
                  Set.indicator (Set.Ioo (a j) (b j))
                    (fun _ ↦ ENNReal.ofReal (w j / (b j - a j))) x := by
          ext x
          exact Finset.sum_insert hi
        rw [hadd, lintegral_add_left (hterm i), Finset.sum_insert hi, ih]
  rw [hsum_lintegral Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← lintegral_indicator hS, Set.indicator_indicator,
    lintegral_indicator (hS.inter measurableSet_Ioo), lintegral_const,
    Measure.restrict_apply_univ]

private lemma isProbabilityMeasure_stepMeasure {m : ℕ} (a b w : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1) :
    IsProbabilityMeasure (stepMeasure a b w) := by
  refine ⟨?_⟩
  rw [stepMeasure_apply a b w hab hw MeasurableSet.univ]
  have hterm : ∀ i : Fin m,
      ENNReal.ofReal (w i / (b i - a i)) * volume (Set.univ ∩ Set.Ioo (a i) (b i)) =
        ENNReal.ofReal (w i) := by
    intro i
    have hpos : 0 < b i - a i := sub_pos.2 (hab i)
    rw [Set.univ_inter, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (div_nonneg (hw i) hpos.le),
      div_mul_cancel₀ _ hpos.ne']
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hw_sum, ENNReal.ofReal_one]

private lemma stepMeasure_compl_Ioo_zero_one {m : ℕ} (a b w : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i)
    (ha0 : ∀ i, 0 ≤ a i) (hb1 : ∀ i, b i ≤ 1) :
    stepMeasure a b w (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [stepMeasure_apply a b w hab hw measurableSet_Ioo.compl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hinter : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Ioo (a i) (b i) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hx hxi1 hxi2
    exact hx ((ha0 i).trans_lt hxi1) (hxi2.trans_le (hb1 i))
  rw [hinter, measure_empty, mul_zero]

private lemma stepMeasure_real_apply {m : ℕ} (a b w : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (stepMeasure a b w).real S =
      ∑ i : Fin m, (ENNReal.ofReal (w i / (b i - a i)) *
        volume (S ∩ Set.Ioo (a i) (b i))).toReal := by
  rw [measureReal_def, stepMeasure_apply a b w hab hw hS]
  refine ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  exact (measure_mono Set.inter_subset_right).trans_lt (Real.volume_Ioo ▸ ENNReal.ofReal_lt_top)
    |>.ne

private lemma stepMeasure_term_of_subset (S : Set ℝ) (a b w : ℝ) (hab : a < b) (hw : 0 ≤ w)
    (hsub : Set.Ioo a b ⊆ S) :
    (ENNReal.ofReal (w / (b - a)) * volume (S ∩ Set.Ioo a b)).toReal = w := by
  have hpos : 0 < b - a := sub_pos.2 hab
  rw [Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (div_nonneg hw hpos.le), div_mul_cancel₀ _ hpos.ne',
    ENNReal.toReal_ofReal hw]

private lemma stepMeasure_term_of_disjoint (S : Set ℝ) (a b w : ℝ)
    (hdisj : Disjoint S (Set.Ioo a b)) :
    (ENNReal.ofReal (w / (b - a)) * volume (S ∩ Set.Ioo a b)).toReal = 0 := by
  rw [Set.disjoint_iff_inter_eq_empty.1 hdisj, measure_empty, mul_zero, ENNReal.toReal_zero]

private lemma Ioo_subset_Iic {a b τ : ℝ} (h : b ≤ τ) : Set.Ioo a b ⊆ Set.Iic τ :=
  fun _ hx ↦ hx.2.le.trans h

private lemma disjoint_Iic_Ioo {a b τ : ℝ} (h : τ ≤ a) : Disjoint (Set.Iic τ) (Set.Ioo a b) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_le_of_gt (h.trans_lt hx2.1) hx1

private lemma Ioo_subset_Ioi {a b τ : ℝ} (h : τ ≤ a) : Set.Ioo a b ⊆ Set.Ioi τ :=
  fun _ hx ↦ h.trans_lt hx.1

private lemma disjoint_Ioi_Ioo {a b τ : ℝ} (h : b ≤ τ) : Disjoint (Set.Ioi τ) (Set.Ioo a b) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_lt_of_ge (hx2.2.le.trans h) hx1

private lemma Ioo_subset_Ioc {a b τ₁ τ₂ : ℝ} (h₁ : τ₁ ≤ a) (h₂ : b ≤ τ₂) :
    Set.Ioo a b ⊆ Set.Ioc τ₁ τ₂ :=
  fun _ hx ↦ ⟨h₁.trans_lt hx.1, hx.2.le.trans h₂⟩

private lemma disjoint_Ioc_Ioo_left {a b τ₁ τ₂ : ℝ} (h : b ≤ τ₁) :
    Disjoint (Set.Ioc τ₁ τ₂) (Set.Ioo a b) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_lt_of_ge (hx2.2.le.trans h) hx1.1

private lemma disjoint_Ioc_Ioo_right {a b τ₁ τ₂ : ℝ} (h : τ₂ ≤ a) :
    Disjoint (Set.Ioc τ₁ τ₂) (Set.Ioo a b) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_le_of_gt (h.trans_lt hx2.1) hx1.2

private lemma sensorQuantizedLaw_deterministic_real {Ω : Type*} [MeasurableSpace Ω]
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (d : Ω → Fin 2) (hd : Measurable d)
    (n : Fin 2) (u : Fin 2) :
    (sensorQuantizedLaw obsLaw (Kernel.deterministic d hd) n).real {u} =
      (obsLaw n : Measure Ω).real (d ⁻¹' {u}) := by
  rw [sensorQuantizedLaw_def, measureReal_def, measureReal_def,
    Measure.bind_apply (MeasurableSet.singleton u) (Kernel.deterministic d hd).aemeasurable]
  have hfun : (fun x : Ω ↦ Kernel.deterministic d hd x {u}) =
      Set.indicator (d ⁻¹' {u}) (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (MeasurableSet.singleton u)]
    by_cases hx : d x = u <;> simp [hx]
  rw [hfun, lintegral_indicator (hd (MeasurableSet.singleton u)), lintegral_const,
    Measure.restrict_apply_univ, one_mul]

private noncomputable def stepObsLaw {m : ℕ} (a b w₀ w₁ : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw₀ : ∀ i, 0 ≤ w₀ i) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hw₀_sum : ∑ i : Fin m, w₀ i = 1) (hw₁_sum : ∑ i : Fin m, w₁ i = 1) :
    Fin 2 → ProbabilityMeasure ℝ :=
  fun n ↦ if n = 0
    then ⟨stepMeasure a b w₀, isProbabilityMeasure_stepMeasure a b w₀ hab hw₀ hw₀_sum⟩
    else ⟨stepMeasure a b w₁, isProbabilityMeasure_stepMeasure a b w₁ hab hw₁ hw₁_sum⟩

private lemma stepObsLaw_zero {m : ℕ} (a b w₀ w₁ : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw₀ : ∀ i, 0 ≤ w₀ i) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hw₀_sum : ∑ i : Fin m, w₀ i = 1) (hw₁_sum : ∑ i : Fin m, w₁ i = 1) :
    (stepObsLaw a b w₀ w₁ hab hw₀ hw₁ hw₀_sum hw₁_sum 0 : Measure ℝ) = stepMeasure a b w₀ :=
  rfl

private lemma stepObsLaw_one {m : ℕ} (a b w₀ w₁ : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hw₀ : ∀ i, 0 ≤ w₀ i) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hw₀_sum : ∑ i : Fin m, w₀ i = 1) (hw₁_sum : ∑ i : Fin m, w₁ i = 1) :
    (stepObsLaw a b w₀ w₁ hab hw₀ hw₁ hw₀_sum hw₁_sum 1 : Measure ℝ) = stepMeasure a b w₁ :=
  rfl

private lemma stepObsLaw_props {m : ℕ} (a b w₀ w₁ : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (ha0 : ∀ i, 0 ≤ a i) (hb1 : ∀ i, b i ≤ 1)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hw₀_sum : ∑ i : Fin m, w₀ i = 1) (hw₁_sum : ∑ i : Fin m, w₁ i = 1) :
    let obsLaw := stepObsLaw a b w₀ w₁ hab hw₀ hw₁ hw₀_sum hw₁_sum
    (obsLaw 0 : Measure ℝ) ≪ volume ∧
    (obsLaw 1 : Measure ℝ) ≪ volume ∧
    (obsLaw 0 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
    (obsLaw 1 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 :=
  ⟨withDensity_absolutelyContinuous volume _, withDensity_absolutelyContinuous volume _,
    stepMeasure_compl_Ioo_zero_one a b w₀ hab hw₀ ha0 hb1,
    stepMeasure_compl_Ioo_zero_one a b w₁ hab hw₁ ha0 hb1⟩

private noncomputable def twoPointProbMeasure (p₀ p₁ : ℝ≥0)
    (hsum : (p₀ : ℝ≥0∞) + (p₁ : ℝ≥0∞) = 1) : ProbabilityMeasure (Fin 2) :=
  let f : Fin 2 → ℝ≥0 := fun n ↦ if n = 0 then p₀ else p₁
  have hf : ∑ n : Fin 2, (f n : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two]
    simpa [f] using hsum
  ⟨(PMF.ofFintype (fun n ↦ (f n : ℝ≥0∞)) hf).toMeasure, inferInstance⟩

private lemma priorProb_twoPointProbMeasure (p₀ p₁ : ℝ≥0)
    (hsum : (p₀ : ℝ≥0∞) + (p₁ : ℝ≥0∞) = 1) :
    priorProb (twoPointProbMeasure p₀ p₁ hsum) 0 = p₀ ∧
      priorProb (twoPointProbMeasure p₀ p₁ hsum) 1 = p₁ := by
  constructor <;>
  · rw [priorProb_def, measureReal_def]
    simp [twoPointProbMeasure]

end PiecewiseDensityHelpers

/-! ### Erratum 1: Chernoff bound direction and finite-K MAPDEP counterexamples -/

section Erratum1

private lemma binary_symmetric_chernoffMoment_min {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_ne : p ≠ 1 / 2) {μ₀ μ₁ : Measure (Fin 2)}
    (h00 : μ₀.real {0} = 1 - p) (h01 : μ₀.real {1} = p)
    (h10 : μ₁.real {0} = p) (h11 : μ₁.real {1} = 1 - p) :
    IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) (Set.Icc (0 : ℝ) 1) (1 / 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun β : ℝ ↦ Real.log (chernoffMoment β μ₀ μ₁))
          (Set.Icc (0 : ℝ) 1) α → α = 1 / 2) ∧
      chernoffInfReal μ₀ μ₁ = - Real.log (2 * Real.sqrt (p * (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have heval : ∀ α : ℝ, chernoffMoment α μ₀ μ₁ =
      (1 - p) ^ α * p ^ (1 - α) + p ^ α * (1 - p) ^ (1 - α) := by
    intro α
    rw [chernoffMoment_def, Fin.sum_univ_two, h00, h01, h10, h11]
  have hhalf : chernoffMoment (1 / 2) μ₀ μ₁ = 2 * Real.sqrt (p * (1 - p)) := by
    rw [heval]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul h1p.le p, ← Real.sqrt_mul hp0.le (1 - p), mul_comm (1 - p) p]
    ring
  have hpos_m : ∀ α : ℝ, 0 < chernoffMoment α μ₀ μ₁ := by
    intro α
    rw [heval]
    exact add_pos (mul_pos (Real.rpow_pos_of_pos h1p _) (Real.rpow_pos_of_pos hp0 _))
      (mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos h1p _))
  have hge : ∀ α : ℝ, 2 * Real.sqrt (p * (1 - p)) ≤ chernoffMoment α μ₀ μ₁ := by
    intro α
    rw [heval]
    set u : ℝ := (1 - p) ^ α * p ^ (1 - α)
    set v : ℝ := p ^ α * (1 - p) ^ (1 - α)
    have hu : 0 ≤ u := mul_nonneg (Real.rpow_nonneg h1p.le _) (Real.rpow_nonneg hp0.le _)
    have hv : 0 ≤ v := mul_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg h1p.le _)
    have huv : u * v = p * (1 - p) := by
      calc
        u * v = (p ^ (1 - α) * p ^ α) * ((1 - p) ^ α * (1 - p) ^ (1 - α)) := by ring
        _ = p ^ ((1 - α) + α) * (1 - p) ^ (α + (1 - α)) := by
            rw [← Real.rpow_add hp0, ← Real.rpow_add h1p]
        _ = p * (1 - p) := by norm_num
    have hsq : (2 * Real.sqrt (p * (1 - p))) ^ 2 ≤ (u + v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hp0 h1p).le]
      nlinarith [sq_nonneg (u - v)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hu hv) hsq
  have hsqrt_pos : 0 < 2 * Real.sqrt (p * (1 - p)) := by positivity
  have hmin : IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁))
      (Set.Icc (0 : ℝ) 1) (1 / 2) := by
    intro α _
    dsimp only
    rw [hhalf]
    exact Real.log_le_log hsqrt_pos (hge α)
  refine ⟨hmin, ?_, ?_⟩
  · intro α hα hmin_α
    have hle1 : Real.log (chernoffMoment α μ₀ μ₁) ≤ Real.log (chernoffMoment (1 / 2) μ₀ μ₁) :=
      hmin_α ⟨by norm_num, by norm_num⟩
    have hm_le : chernoffMoment α μ₀ μ₁ ≤ 2 * Real.sqrt (p * (1 - p)) := by
      rw [← hhalf]
      exact (Real.log_le_log_iff (hpos_m α) (hpos_m (1 / 2))).1 hle1
    have hm_eq : chernoffMoment α μ₀ μ₁ = 2 * Real.sqrt (p * (1 - p)) :=
      le_antisymm hm_le (hge α)
    rw [heval] at hm_eq
    set u : ℝ := (1 - p) ^ α * p ^ (1 - α)
    set v : ℝ := p ^ α * (1 - p) ^ (1 - α)
    have huv : u * v = p * (1 - p) := by
      calc
        u * v = (p ^ (1 - α) * p ^ α) * ((1 - p) ^ α * (1 - p) ^ (1 - α)) := by ring
        _ = p ^ ((1 - α) + α) * (1 - p) ^ (α + (1 - α)) := by
            rw [← Real.rpow_add hp0, ← Real.rpow_add h1p]
        _ = p * (1 - p) := by norm_num
    have hsq_eq : (u - v) ^ 2 = 0 := by
      have h1 : (u + v) ^ 2 = 4 * (p * (1 - p)) := by
        rw [hm_eq, mul_pow, Real.sq_sqrt (mul_pos hp0 h1p).le]
        ring
      nlinarith
    have huv_eq : u = v := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq_eq)
    have hv_pos : 0 < v :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos h1p _)
    have hratio : ((1 - p) / p) ^ (2 * α - 1) = 1 := by
      have hu_eq : u = (1 - p) ^ α * p ^ (1 - α) := rfl
      have hv_eq : v = p ^ α * (1 - p) ^ (1 - α) := rfl
      have hdiv : u / v = 1 := div_eq_one_iff_eq hv_pos.ne' |>.2 huv_eq
      have hpow : ((1 - p) / p) ^ (2 * α - 1) = u / v := by
        rw [hu_eq, hv_eq, Real.div_rpow h1p.le hp0.le]
        have h21 : (2 * α - 1 : ℝ) = α - (1 - α) := by ring
        rw [h21, Real.rpow_sub h1p, Real.rpow_sub hp0]
        field_simp
      exact hpow.trans hdiv
    have hr_pos : 0 < (1 - p) / p := div_pos h1p hp0
    have hr_ne : (1 - p) / p ≠ 1 := by
      intro h
      have : 1 - p = p := (div_eq_one_iff_eq hp0.ne').1 h
      exact hp_ne (by linarith)
    have hexp_zero : 2 * α - 1 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
      · rcases lt_or_gt_of_ne hne with ht_neg | ht_pos
        · have : 1 < ((1 - p) / p) ^ (2 * α - 1) :=
            Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr_pos hr_lt ht_neg
          linarith
        · have : ((1 - p) / p) ^ (2 * α - 1) < 1 :=
            Real.rpow_lt_one hr_pos.le hr_lt ht_pos
          linarith
      · rcases lt_or_gt_of_ne hne with ht_neg | ht_pos
        · have : ((1 - p) / p) ^ (2 * α - 1) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg hr_gt ht_neg
          linarith
        · have : 1 < ((1 - p) / p) ^ (2 * α - 1) :=
            Real.one_lt_rpow hr_gt ht_pos
          linarith
    linarith
  · rw [chernoffInfReal_def]
    congr 1
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow ((fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) ''
          Set.Icc (0 : ℝ) 1) :=
        ⟨Real.log (2 * Real.sqrt (p * (1 - p))), fun _ ⟨α, _, hα⟩ ↦
          hα ▸ Real.log_le_log hsqrt_pos (hge α)⟩
      refine csInf_le hbdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only
      rw [hhalf]
    · refine le_csInf ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨α, _, rfl⟩
      exact Real.log_le_log hsqrt_pos (hge α)

/-- **Chernoff Bound Direction and Dropped Prior Factor Counterexample**:
On a genuine $K = 1, L = 2$ distributed detection system with uniform priors $\pi_0 = \pi_1 = 1/2$,
Lebesgue-density observations on $(0, 1)$, and a threshold binary quantizer $\kappa$ inducing
$p(0 \mid H_0) = p(1 \mid H_1) = 3/4$ and $p(1 \mid H_0) = p(0 \mid H_1) = 1/4$, the MAP
detection error probability is $P_E = 1/4$, while the average Chernoff information is
$\bar{C}_1 = -\log(\sqrt{3}/2) < -\log(1/4) = -\frac{1}{K}\log P_E$. -/
theorem erratum1_chernoff_bound_counterexample :
    ∃ (π : ProbabilityMeasure (Fin 2)) (obsLaw : Fin 2 → ProbabilityMeasure ℝ)
      (κ : Kernel ℝ (Fin 2)),
      IsMarkovKernel κ ∧
      priorProb π 0 = 1 / 2 ∧
      priorProb π 1 = 1 / 2 ∧
      (obsLaw 0 : Measure ℝ) ≪ volume ∧
      (obsLaw 1 : Measure ℝ) ≪ volume ∧
      (obsLaw 0 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (obsLaw 1 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (sensorQuantizedLaw obsLaw κ 0).real {0} = 3 / 4 ∧
      (sensorQuantizedLaw obsLaw κ 0).real {1} = 1 / 4 ∧
      (sensorQuantizedLaw obsLaw κ 1).real {0} = 1 / 4 ∧
      (sensorQuantizedLaw obsLaw κ 1).real {1} = 3 / 4 ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ)) = 1 / 4 ∧
      avgChernoffInfReal 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ)) =
        - Real.log (Real.sqrt 3 / 2) ∧
      avgChernoffInfReal 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ)) <
        -(1 / (1 : ℝ)) *
          Real.log (mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ))) := by
  have hpi_sum : ((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]
    norm_num
  let π : ProbabilityMeasure (Fin 2) := twoPointProbMeasure (1 / 2) (1 / 2) hpi_sum
  have hπ0 : priorProb π 0 = 1 / 2 := by
    simpa [π] using (priorProb_twoPointProbMeasure (1 / 2) (1 / 2) hpi_sum).1
  have hπ1 : priorProb π 1 = 1 / 2 := by
    simpa [π] using (priorProb_twoPointProbMeasure (1 / 2) (1 / 2) hpi_sum).2
  let a : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1 / 2
  let b : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 / 2 | 1 => 1
  let w₀ : Fin 2 → ℝ := fun i ↦ match i with | 0 => 3 / 4 | 1 => 1 / 4
  let w₁ : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 / 4 | 1 => 3 / 4
  have hab : ∀ i, a i < b i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hw₀ : ∀ i, 0 ≤ w₀ i := fun i ↦ by fin_cases i <;> norm_num [w₀]
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i ↦ by fin_cases i <;> norm_num [w₁]
  have hw₀_sum : ∑ i : Fin 2, w₀ i = 1 := by rw [Fin.sum_univ_two]; norm_num [w₀]
  have hw₁_sum : ∑ i : Fin 2, w₁ i = 1 := by rw [Fin.sum_univ_two]; norm_num [w₁]
  let obsLaw := stepObsLaw a b w₀ w₁ hab hw₀ hw₁ hw₀_sum hw₁_sum
  obtain ⟨hac0, hac1, hsupp0, hsupp1⟩ := stepObsLaw_props a b w₀ w₁ hab
    (fun i ↦ by fin_cases i <;> norm_num [a])
    (fun i ↦ by fin_cases i <;> norm_num [b]) hw₀ hw₁ hw₀_sum hw₁_sum
  let d : ℝ → Fin 2 := fun x ↦ if x ≤ 1 / 2 then 0 else 1
  have hd : Measurable d := Measurable.ite measurableSet_Iic measurable_const measurable_const
  let κ : Kernel ℝ (Fin 2) := Kernel.deterministic d hd
  have hpre0 : d ⁻¹' {(0 : Fin 2)} = Set.Iic (1 / 2 : ℝ) := by
    ext x
    simp [d]
  have hpre1 : d ⁻¹' {(1 : Fin 2)} = Set.Ioi (1 / 2 : ℝ) := by
    ext x
    simp [d]
  have hs00 : (sensorQuantizedLaw obsLaw κ 0).real {0} = 3 / 4 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_zero, hpre0,
      stepMeasure_real_apply a b w₀ hab hw₀ measurableSet_Iic, Fin.sum_univ_two]
    dsimp only [a, b, w₀]
    rw [stepMeasure_term_of_subset _ 0 (1 / 2) (3 / 4) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 2) 1 (1 / 4) (disjoint_Iic_Ioo (by norm_num))]
    norm_num
  have hs01 : (sensorQuantizedLaw obsLaw κ 0).real {1} = 1 / 4 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_zero, hpre1,
      stepMeasure_real_apply a b w₀ hab hw₀ measurableSet_Ioi, Fin.sum_univ_two]
    dsimp only [a, b, w₀]
    rw [stepMeasure_term_of_disjoint _ 0 (1 / 2) (3 / 4) (disjoint_Ioi_Ioo (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 2) 1 (1 / 4) (by norm_num) (by norm_num)
        (Ioo_subset_Ioi (by norm_num))]
    norm_num
  have hs10 : (sensorQuantizedLaw obsLaw κ 1).real {0} = 1 / 4 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_one, hpre0,
      stepMeasure_real_apply a b w₁ hab hw₁ measurableSet_Iic, Fin.sum_univ_two]
    dsimp only [a, b, w₁]
    rw [stepMeasure_term_of_subset _ 0 (1 / 2) (1 / 4) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 2) 1 (3 / 4) (disjoint_Iic_Ioo (by norm_num))]
    norm_num
  have hs11 : (sensorQuantizedLaw obsLaw κ 1).real {1} = 3 / 4 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_one, hpre1,
      stepMeasure_real_apply a b w₁ hab hw₁ measurableSet_Ioi, Fin.sum_univ_two]
    dsimp only [a, b, w₁]
    rw [stepMeasure_term_of_disjoint _ 0 (1 / 2) (1 / 4) (disjoint_Ioi_Ioo (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 2) 1 (3 / 4) (by norm_num) (by norm_num)
        (Ioo_subset_Ioi (by norm_num))]
    norm_num
  have hmap : mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ)) = 1 / 4 := by
    rw [mapDetectionErrorProb_identical_binary_eq π 1 obsLaw κ, binaryMAPDEP_def,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [binaryQuantizedOneProb_def, hs01, hs11]
    rw [hπ0, hπ1]
    norm_num [Nat.choose]
  have hci : avgChernoffInfReal 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ)) =
      - Real.log (Real.sqrt 3 / 2) := by
    rw [avgChernoffInfReal_jointQuantizedLaw_const]
    have hmin := (binary_symmetric_chernoffMoment_min (p := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hs00]; norm_num) hs01 hs10 (by rw [hs11]; norm_num)).2.2
    rw [hmin]
    have hsqrt : 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) = Real.sqrt 3 / 2 := by
      have h1 : (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 := by norm_num
      rw [h1, Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    rw [hsqrt]
  have hlt : avgChernoffInfReal 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ)) <
      -(1 / (1 : ℝ)) *
        Real.log (mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ))) := by
    rw [hci, hmap]
    have h14_pos : (0 : ℝ) < 1 / 4 := by norm_num
    have hcmp : (1 / 4 : ℝ) < Real.sqrt 3 / 2 := by
      have hsq : (1 / 4 : ℝ) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
        rw [div_pow (Real.sqrt 3) 2, Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hlog : Real.log (1 / 4) < Real.log (Real.sqrt 3 / 2) := Real.log_lt_log h14_pos hcmp
    linarith
  exact ⟨π, obsLaw, κ, inferInstance, hπ0, hπ1, hac0, hac1, hsupp0, hsupp1,
    hs00, hs01, hs10, hs11, hmap, hci, hlt⟩

/-- **Repaired Chernoff Exponential Error Bound**: when $P_E(H, \mathbf{u}) > 0$, the average
Chernoff information lower-bounds $-\frac{1}{K} \log P_E(H, \mathbf{u})$ (here specialized to
$K = 1$). -/
theorem repaired_chernoff_bound_witness {L : ℕ}
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure (Fin 1 → Fin L))
    (hpos : 0 < mapDetectionErrorProb π P) :
    avgChernoffInfReal 1 P ≤ -(1 / (1 : ℝ)) * Real.log (mapDetectionErrorProb π P) := by
  simpa using neg_div_log_mapDetectionErrorProb_ge_avgChernoffInfReal π P hpos

/-- **Heterogeneous Quantizers Beat Identical Quantizers on Finite-K MAPDEP**:
On a genuine $K = 2, L = 2$ real-observation model with priors $(1/20, 19/20)$ and
piecewise-constant Lebesgue densities on $(0, 1)$, two threshold binary quantizers $\kappa_A,
\kappa_B$ inducing $(1/10, 8/10)$ and $(5/10, 1/10)$ for $p(1 \mid H_0), p(1 \mid H_1)$ satisfy
$P_E(\kappa_A, \kappa_B) = 93/2000 < 47/1000 = P_E(\kappa_B, \kappa_B)$ and
$93/2000 < 19/400 = P_E(\kappa_A, \kappa_A)$. -/
theorem erratum1_finite_mapdep_heterogeneous_counterexample :
    ∃ (π : ProbabilityMeasure (Fin 2)) (obsLaw : Fin 2 → ProbabilityMeasure ℝ)
      (κ_A κ_B : Kernel ℝ (Fin 2)),
      IsMarkovKernel κ_A ∧
      IsMarkovKernel κ_B ∧
      priorProb π 0 = 1 / 20 ∧
      priorProb π 1 = 19 / 20 ∧
      (obsLaw 0 : Measure ℝ) ≪ volume ∧
      (obsLaw 1 : Measure ℝ) ≪ volume ∧
      (obsLaw 0 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (obsLaw 1 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (sensorQuantizedLaw obsLaw κ_A 0).real {1} = 1 / 10 ∧
      (sensorQuantizedLaw obsLaw κ_A 1).real {1} = 8 / 10 ∧
      (sensorQuantizedLaw obsLaw κ_B 0).real {1} = 5 / 10 ∧
      (sensorQuantizedLaw obsLaw κ_B 1).real {1} = 1 / 10 ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_A)) = 19 / 400 ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_B)) = 47 / 1000 ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw ![κ_A, κ_B]) = 93 / 2000 ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw ![κ_A, κ_B]) <
        mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_B)) ∧
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw ![κ_A, κ_B]) <
        mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_A)) := by
  have hpi_sum : ((1 / 20 : ℝ≥0) : ℝ≥0∞) + ((19 / 20 : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]
    norm_num
  let π : ProbabilityMeasure (Fin 2) := twoPointProbMeasure (1 / 20) (19 / 20) hpi_sum
  have hπ0 : priorProb π 0 = 1 / 20 := by
    simpa [π] using (priorProb_twoPointProbMeasure (1 / 20) (19 / 20) hpi_sum).1
  have hπ1 : priorProb π 1 = 19 / 20 := by
    simpa [π] using (priorProb_twoPointProbMeasure (1 / 20) (19 / 20) hpi_sum).2
  let a : Fin 3 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3
  let b : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 / 3 | 1 => 2 / 3 | 2 => 1
  let w₀ : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 / 10 | 1 => 4 / 10 | 2 => 5 / 10
  let w₁ : Fin 3 → ℝ := fun i ↦ match i with | 0 => 8 / 10 | 1 => 1 / 10 | 2 => 1 / 10
  have hab : ∀ i, a i < b i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hw₀ : ∀ i, 0 ≤ w₀ i := fun i ↦ by fin_cases i <;> norm_num [w₀]
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i ↦ by fin_cases i <;> norm_num [w₁]
  have hw₀_sum : ∑ i : Fin 3, w₀ i = 1 := by rw [Fin.sum_univ_three]; norm_num [w₀]
  have hw₁_sum : ∑ i : Fin 3, w₁ i = 1 := by rw [Fin.sum_univ_three]; norm_num [w₁]
  let obsLaw := stepObsLaw a b w₀ w₁ hab hw₀ hw₁ hw₀_sum hw₁_sum
  obtain ⟨hac0, hac1, hsupp0, hsupp1⟩ := stepObsLaw_props a b w₀ w₁ hab
    (fun i ↦ by fin_cases i <;> norm_num [a])
    (fun i ↦ by fin_cases i <;> norm_num [b]) hw₀ hw₁ hw₀_sum hw₁_sum
  let dA : ℝ → Fin 2 := fun x ↦ if x ≤ 1 / 3 then 1 else 0
  let dB : ℝ → Fin 2 := fun x ↦ if x ≤ 2 / 3 then 0 else 1
  have hdA : Measurable dA := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hdB : Measurable dB := Measurable.ite measurableSet_Iic measurable_const measurable_const
  let κ_A : Kernel ℝ (Fin 2) := Kernel.deterministic dA hdA
  let κ_B : Kernel ℝ (Fin 2) := Kernel.deterministic dB hdB
  have hpreA : dA ⁻¹' {(1 : Fin 2)} = Set.Iic (1 / 3 : ℝ) := by ext x; simp [dA]
  have hpreB : dB ⁻¹' {(1 : Fin 2)} = Set.Ioi (2 / 3 : ℝ) := by ext x; simp [dB]
  have hA0_1 : (sensorQuantizedLaw obsLaw κ_A 0).real {1} = 1 / 10 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_zero, hpreA,
      stepMeasure_real_apply a b w₀ hab hw₀ measurableSet_Iic, Fin.sum_univ_three]
    dsimp only [a, b, w₀]
    rw [stepMeasure_term_of_subset _ 0 (1 / 3) (1 / 10) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 3) (2 / 3) (4 / 10) (disjoint_Iic_Ioo (by norm_num)),
      stepMeasure_term_of_disjoint _ (2 / 3) 1 (5 / 10) (disjoint_Iic_Ioo (by norm_num))]
    norm_num
  have hA1_1 : (sensorQuantizedLaw obsLaw κ_A 1).real {1} = 8 / 10 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_one, hpreA,
      stepMeasure_real_apply a b w₁ hab hw₁ measurableSet_Iic, Fin.sum_univ_three]
    dsimp only [a, b, w₁]
    rw [stepMeasure_term_of_subset _ 0 (1 / 3) (8 / 10) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 3) (2 / 3) (1 / 10) (disjoint_Iic_Ioo (by norm_num)),
      stepMeasure_term_of_disjoint _ (2 / 3) 1 (1 / 10) (disjoint_Iic_Ioo (by norm_num))]
    norm_num
  have hB0_1 : (sensorQuantizedLaw obsLaw κ_B 0).real {1} = 5 / 10 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_zero, hpreB,
      stepMeasure_real_apply a b w₀ hab hw₀ measurableSet_Ioi, Fin.sum_univ_three]
    dsimp only [a, b, w₀]
    rw [stepMeasure_term_of_disjoint _ 0 (1 / 3) (1 / 10) (disjoint_Ioi_Ioo (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 3) (2 / 3) (4 / 10) (disjoint_Ioi_Ioo (by norm_num)),
      stepMeasure_term_of_subset _ (2 / 3) 1 (5 / 10) (by norm_num) (by norm_num)
        (Ioo_subset_Ioi (by norm_num))]
    norm_num
  have hB1_1 : (sensorQuantizedLaw obsLaw κ_B 1).real {1} = 1 / 10 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_one, hpreB,
      stepMeasure_real_apply a b w₁ hab hw₁ measurableSet_Ioi, Fin.sum_univ_three]
    dsimp only [a, b, w₁]
    rw [stepMeasure_term_of_disjoint _ 0 (1 / 3) (8 / 10) (disjoint_Ioi_Ioo (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 3) (2 / 3) (1 / 10) (disjoint_Ioi_Ioo (by norm_num)),
      stepMeasure_term_of_subset _ (2 / 3) 1 (1 / 10) (by norm_num) (by norm_num)
        (Ioo_subset_Ioi (by norm_num))]
    norm_num
  have hA0_0 : (sensorQuantizedLaw obsLaw κ_A 0).real {0} = 9 / 10 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, hA0_1]
    norm_num
  have hA1_0 : (sensorQuantizedLaw obsLaw κ_A 1).real {0} = 2 / 10 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, hA1_1]
    norm_num
  have hB0_0 : (sensorQuantizedLaw obsLaw κ_B 0).real {0} = 5 / 10 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, hB0_1]
    norm_num
  have hB1_0 : (sensorQuantizedLaw obsLaw κ_B 1).real {0} = 9 / 10 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, hB1_1]
    norm_num
  have hmap_A :
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_A)) = 19 / 400 := by
    rw [mapDetectionErrorProb_identical_binary_eq π 2 obsLaw κ_A, binaryMAPDEP_def,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [binaryQuantizedOneProb_def, hA0_1, hA1_1]
    rw [hπ0, hπ1]
    norm_num [Nat.choose]
  have hmap_B :
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_B)) = 47 / 1000 := by
    rw [mapDetectionErrorProb_identical_binary_eq π 2 obsLaw κ_B, binaryMAPDEP_def,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [binaryQuantizedOneProb_def, hB0_1, hB1_1]
    rw [hπ0, hπ1]
    norm_num [Nat.choose]
  have hκ_AB : ∀ k : Fin 2, IsMarkovKernel (![κ_A, κ_B] k) := by
    intro k
    fin_cases k
    · dsimp; infer_instance
    · dsimp; infer_instance
  have hmap_AB :
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw ![κ_A, κ_B]) = 93 / 2000 := by
    rw [mapDetectionErrorProb_def]
    refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
      (fun u : Fin 2 → Fin 2 ↦
        min (priorProb π 0 * (jointQuantizedLaw obsLaw ![κ_A, κ_B] 0).real {u})
          (priorProb π 1 * (jointQuantizedLaw obsLaw ![κ_A, κ_B] 1).real {u}))
      (fun x : Fin 2 × Fin 2 ↦
        min (1 / 20 * ((sensorQuantizedLaw obsLaw κ_A 0).real {x.1} *
            (sensorQuantizedLaw obsLaw κ_B 0).real {x.2}))
          (19 / 20 * ((sensorQuantizedLaw obsLaw κ_A 1).real {x.1} *
            (sensorQuantizedLaw obsLaw κ_B 1).real {x.2})))
      (fun u ↦ ?_)).trans ?_
    · rw [@jointQuantizedProb_eq_prod _ _ 2 2 obsLaw ![κ_A, κ_B] hκ_AB 0 u,
        @jointQuantizedProb_eq_prod _ _ 2 2 obsLaw ![κ_A, κ_B] hκ_AB 1 u,
        Fin.prod_univ_two, Fin.prod_univ_two, hπ0, hπ1]
      rfl
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hA0_0, hA0_1, hA1_0, hA1_1,
        hB0_0, hB0_1, hB1_0, hB1_1]
      norm_num
  refine ⟨π, obsLaw, κ_A, κ_B, inferInstance, inferInstance, hπ0, hπ1, hac0, hac1, hsupp0, hsupp1,
    hA0_1, hA1_1, hB0_1, hB1_1, hmap_A, hmap_B, hmap_AB, ?_, ?_⟩
  · rw [hmap_AB, hmap_B]; norm_num
  · rw [hmap_AB, hmap_A]; norm_num

end Erratum1

/-! ### Erratum 2: Equal Chernoff exponents without identical quantized laws -/

section Erratum2

private lemma chernoffMoment_product_eq_half {p₁ p₂ : ℝ} (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) {μ₀ μ₁ : Measure (Fin 2 → Fin 2)}
    (hprod : ∀ α : ℝ, chernoffMoment α μ₀ μ₁ =
      ((1 - p₁) ^ α * p₁ ^ (1 - α) + p₁ ^ α * (1 - p₁) ^ (1 - α)) *
      ((1 - p₂) ^ α * p₂ ^ (1 - α) + p₂ ^ α * (1 - p₂) ^ (1 - α))) :
    chernoffInfReal μ₀ μ₁ =
      - Real.log (2 * Real.sqrt (p₁ * (1 - p₁))) + - Real.log (2 * Real.sqrt (p₂ * (1 - p₂))) := by
  have h1p₁ : 0 < 1 - p₁ := sub_pos.2 hp₁1
  have h1p₂ : 0 < 1 - p₂ := sub_pos.2 hp₂1
  set c₁ : ℝ := 2 * Real.sqrt (p₁ * (1 - p₁))
  set c₂ : ℝ := 2 * Real.sqrt (p₂ * (1 - p₂))
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hge₁ : ∀ α : ℝ, c₁ ≤ (1 - p₁) ^ α * p₁ ^ (1 - α) + p₁ ^ α * (1 - p₁) ^ (1 - α) := by
    intro α
    set u : ℝ := (1 - p₁) ^ α * p₁ ^ (1 - α)
    set v : ℝ := p₁ ^ α * (1 - p₁) ^ (1 - α)
    have hu : 0 ≤ u := mul_nonneg (Real.rpow_nonneg h1p₁.le _) (Real.rpow_nonneg hp₁0.le _)
    have hv : 0 ≤ v := mul_nonneg (Real.rpow_nonneg hp₁0.le _) (Real.rpow_nonneg h1p₁.le _)
    have huv : u * v = p₁ * (1 - p₁) := by
      calc
        u * v = (p₁ ^ (1 - α) * p₁ ^ α) * ((1 - p₁) ^ α * (1 - p₁) ^ (1 - α)) := by ring
        _ = p₁ ^ ((1 - α) + α) * (1 - p₁) ^ (α + (1 - α)) := by
            rw [← Real.rpow_add hp₁0, ← Real.rpow_add h1p₁]
        _ = p₁ * (1 - p₁) := by norm_num
    have hsq : c₁ ^ 2 ≤ (u + v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hp₁0 h1p₁).le]
      nlinarith [sq_nonneg (u - v)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hu hv) hsq
  have hge₂ : ∀ α : ℝ, c₂ ≤ (1 - p₂) ^ α * p₂ ^ (1 - α) + p₂ ^ α * (1 - p₂) ^ (1 - α) := by
    intro α
    set u : ℝ := (1 - p₂) ^ α * p₂ ^ (1 - α)
    set v : ℝ := p₂ ^ α * (1 - p₂) ^ (1 - α)
    have hu : 0 ≤ u := mul_nonneg (Real.rpow_nonneg h1p₂.le _) (Real.rpow_nonneg hp₂0.le _)
    have hv : 0 ≤ v := mul_nonneg (Real.rpow_nonneg hp₂0.le _) (Real.rpow_nonneg h1p₂.le _)
    have huv : u * v = p₂ * (1 - p₂) := by
      calc
        u * v = (p₂ ^ (1 - α) * p₂ ^ α) * ((1 - p₂) ^ α * (1 - p₂) ^ (1 - α)) := by ring
        _ = p₂ ^ ((1 - α) + α) * (1 - p₂) ^ (α + (1 - α)) := by
            rw [← Real.rpow_add hp₂0, ← Real.rpow_add h1p₂]
        _ = p₂ * (1 - p₂) := by norm_num
    have hsq : c₂ ^ 2 ≤ (u + v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hp₂0 h1p₂).le]
      nlinarith [sq_nonneg (u - v)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hu hv) hsq
  have hhalf : chernoffMoment (1 / 2) μ₀ μ₁ = c₁ * c₂ := by
    rw [hprod]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul h1p₁.le p₁, ← Real.sqrt_mul hp₁0.le (1 - p₁),
      ← Real.sqrt_mul h1p₂.le p₂, ← Real.sqrt_mul hp₂0.le (1 - p₂),
      mul_comm (1 - p₁) p₁, mul_comm (1 - p₂) p₂]
    ring
  have hge_prod : ∀ α : ℝ, c₁ * c₂ ≤ chernoffMoment α μ₀ μ₁ := by
    intro α
    rw [hprod]
    exact mul_le_mul (hge₁ α) (hge₂ α) hc₂_pos.le (hc₁_pos.le.trans (hge₁ α))
  rw [chernoffInfReal_def, ← neg_add, ← Real.log_mul hc₁_pos.ne' hc₂_pos.ne']
  congr 1
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow ((fun α : ℝ ↦ Real.log (chernoffMoment α μ₀ μ₁)) ''
        Set.Icc (0 : ℝ) 1) :=
      ⟨Real.log (c₁ * c₂), fun _ ⟨α, _, hα⟩ ↦
        hα ▸ Real.log_le_log (mul_pos hc₁_pos hc₂_pos) (hge_prod α)⟩
    refine csInf_le hbdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    rw [hhalf]
  · refine le_csInf ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨α, _, rfl⟩
    exact Real.log_le_log (mul_pos hc₁_pos hc₂_pos) (hge_prod α)

/-- **Equal Chernoff Exponents Without Conditionally i.i.d. Quantized Reports**:
On a genuine $K = 2, L = 2$ real-observation model on $(0, 1)$, two distinct binary
quantizers $\kappa_1 \neq \kappa_2$ inducing $(1/4, 3/4)$ and $(1/3, 2/3)$ for
$p(1 \mid H_0), p(1 \mid H_1)$ have single-sensor Chernoff exponents both uniquely minimized on
$[0, 1]$ at $\alpha_1^* = \alpha_2^* = 1/2$ and achieve exact equality in the arithmetic-mean
Chernoff decomposition, yet produce distinct conditional quantized distributions and strictly
smaller average Chernoff information than repeating $\kappa_1$. -/
theorem erratum2_equal_chernoff_exponents_not_iid :
    ∃ (obsLaw : Fin 2 → ProbabilityMeasure ℝ) (κ₁ κ₂ : Kernel ℝ (Fin 2)),
      IsMarkovKernel κ₁ ∧
      IsMarkovKernel κ₂ ∧
      κ₁ ≠ κ₂ ∧
      (obsLaw 0 : Measure ℝ) ≪ volume ∧
      (obsLaw 1 : Measure ℝ) ≪ volume ∧
      (obsLaw 0 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (obsLaw 1 : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (sensorQuantizedLaw obsLaw κ₁ 0).real {1} = 1 / 4 ∧
      (sensorQuantizedLaw obsLaw κ₁ 1).real {1} = 3 / 4 ∧
      (sensorQuantizedLaw obsLaw κ₂ 0).real {1} = 1 / 3 ∧
      (sensorQuantizedLaw obsLaw κ₂ 1).real {1} = 2 / 3 ∧
      IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α
        (sensorQuantizedLaw obsLaw κ₁ 0) (sensorQuantizedLaw obsLaw κ₁ 1)))
        (Set.Icc (0 : ℝ) 1) (1 / 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun β : ℝ ↦ Real.log (chernoffMoment β
          (sensorQuantizedLaw obsLaw κ₁ 0) (sensorQuantizedLaw obsLaw κ₁ 1)))
          (Set.Icc (0 : ℝ) 1) α → α = 1 / 2) ∧
      IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α
        (sensorQuantizedLaw obsLaw κ₂ 0) (sensorQuantizedLaw obsLaw κ₂ 1)))
        (Set.Icc (0 : ℝ) 1) (1 / 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun β : ℝ ↦ Real.log (chernoffMoment β
          (sensorQuantizedLaw obsLaw κ₂ 0) (sensorQuantizedLaw obsLaw κ₂ 1)))
          (Set.Icc (0 : ℝ) 1) α → α = 1 / 2) ∧
      avgChernoffInfReal 2 (jointQuantizedLaw obsLaw ![κ₁, κ₂]) =
        (chernoffInfReal (sensorQuantizedLaw obsLaw κ₁ 0) (sensorQuantizedLaw obsLaw κ₁ 1) +
          chernoffInfReal (sensorQuantizedLaw obsLaw κ₂ 0)
            (sensorQuantizedLaw obsLaw κ₂ 1)) / 2 ∧
      sensorQuantizedLaw obsLaw κ₁ 0 ≠ sensorQuantizedLaw obsLaw κ₂ 0 ∧
      avgChernoffInfReal 2 (jointQuantizedLaw obsLaw ![κ₁, κ₂]) <
        avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ₁)) := by
  let a : Fin 4 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1 / 4 | 2 => 1 / 2 | 3 => 3 / 4
  let b : Fin 4 → ℝ := fun i ↦ match i with | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 3 / 4 | 3 => 1
  let w₀ : Fin 4 → ℝ := fun i ↦ match i with | 0 => 1 / 6 | 1 => 1 / 12 | 2 => 1 / 4 | 3 => 1 / 2
  let w₁ : Fin 4 → ℝ := fun i ↦ match i with | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 1 / 6 | 3 => 1 / 12
  have hab : ∀ i, a i < b i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hw₀ : ∀ i, 0 ≤ w₀ i := fun i ↦ by fin_cases i <;> norm_num [w₀]
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i ↦ by fin_cases i <;> norm_num [w₁]
  have hw₀_sum : ∑ i : Fin 4, w₀ i = 1 := by rw [Fin.sum_univ_four]; norm_num [w₀]
  have hw₁_sum : ∑ i : Fin 4, w₁ i = 1 := by rw [Fin.sum_univ_four]; norm_num [w₁]
  let obsLaw := stepObsLaw a b w₀ w₁ hab hw₀ hw₁ hw₀_sum hw₁_sum
  obtain ⟨hac0, hac1, hsupp0, hsupp1⟩ := stepObsLaw_props a b w₀ w₁ hab
    (fun i ↦ by fin_cases i <;> norm_num [a])
    (fun i ↦ by fin_cases i <;> norm_num [b]) hw₀ hw₁ hw₀_sum hw₁_sum
  let d₁ : ℝ → Fin 2 := fun x ↦ if x ≤ 1 / 2 then 1 else 0
  let d₂ : ℝ → Fin 2 := fun x ↦ if 1 / 4 < x ∧ x ≤ 3 / 4 then 1 else 0
  have hd₁ : Measurable d₁ := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hd₂ : Measurable d₂ :=
    Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) measurable_const measurable_const
  let κ₁ : Kernel ℝ (Fin 2) := Kernel.deterministic d₁ hd₁
  let κ₂ : Kernel ℝ (Fin 2) := Kernel.deterministic d₂ hd₂
  have hκ_ne : κ₁ ≠ κ₂ := by
    intro h
    have h0 : κ₁ (0 : ℝ) = κ₂ (0 : ℝ) := DFunLike.congr_fun h 0
    have h1 : (κ₁ (0 : ℝ)) {1} = (κ₂ (0 : ℝ)) {1} := by rw [h0]
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton 1),
      Measure.dirac_apply' _ (MeasurableSet.singleton 1)] at h1
    simp [d₁, d₂] at h1
  have hpre₁ : d₁ ⁻¹' {(1 : Fin 2)} = Set.Iic (1 / 2 : ℝ) := by ext x; simp [d₁]
  have hpre₂ : d₂ ⁻¹' {(1 : Fin 2)} = Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ) := by
    ext x
    simp [d₂, Set.mem_Ioc]
  have h10_1 : (sensorQuantizedLaw obsLaw κ₁ 0).real {1} = 1 / 4 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_zero, hpre₁,
      stepMeasure_real_apply a b w₀ hab hw₀ measurableSet_Iic, Fin.sum_univ_four]
    dsimp only [a, b, w₀]
    rw [stepMeasure_term_of_subset _ 0 (1 / 4) (1 / 6) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 4) (1 / 2) (1 / 12) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 2) (3 / 4) (1 / 4) (disjoint_Iic_Ioo (by norm_num)),
      stepMeasure_term_of_disjoint _ (3 / 4) 1 (1 / 2) (disjoint_Iic_Ioo (by norm_num))]
    norm_num
  have h11_1 : (sensorQuantizedLaw obsLaw κ₁ 1).real {1} = 3 / 4 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_one, hpre₁,
      stepMeasure_real_apply a b w₁ hab hw₁ measurableSet_Iic, Fin.sum_univ_four]
    dsimp only [a, b, w₁]
    rw [stepMeasure_term_of_subset _ 0 (1 / 4) (1 / 4) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 4) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        (Ioo_subset_Iic (by norm_num)),
      stepMeasure_term_of_disjoint _ (1 / 2) (3 / 4) (1 / 6) (disjoint_Iic_Ioo (by norm_num)),
      stepMeasure_term_of_disjoint _ (3 / 4) 1 (1 / 12) (disjoint_Iic_Ioo (by norm_num))]
    norm_num
  have h20_1 : (sensorQuantizedLaw obsLaw κ₂ 0).real {1} = 1 / 3 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_zero, hpre₂,
      stepMeasure_real_apply a b w₀ hab hw₀ measurableSet_Ioc, Fin.sum_univ_four]
    dsimp only [a, b, w₀]
    rw [stepMeasure_term_of_disjoint _ 0 (1 / 4) (1 / 6) (disjoint_Ioc_Ioo_left (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 4) (1 / 2) (1 / 12) (by norm_num) (by norm_num)
        (Ioo_subset_Ioc (by norm_num) (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 2) (3 / 4) (1 / 4) (by norm_num) (by norm_num)
        (Ioo_subset_Ioc (by norm_num) (by norm_num)),
      stepMeasure_term_of_disjoint _ (3 / 4) 1 (1 / 2) (disjoint_Ioc_Ioo_right (by norm_num))]
    norm_num
  have h21_1 : (sensorQuantizedLaw obsLaw κ₂ 1).real {1} = 2 / 3 := by
    rw [sensorQuantizedLaw_deterministic_real, stepObsLaw_one, hpre₂,
      stepMeasure_real_apply a b w₁ hab hw₁ measurableSet_Ioc, Fin.sum_univ_four]
    dsimp only [a, b, w₁]
    rw [stepMeasure_term_of_disjoint _ 0 (1 / 4) (1 / 4) (disjoint_Ioc_Ioo_left (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 4) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        (Ioo_subset_Ioc (by norm_num) (by norm_num)),
      stepMeasure_term_of_subset _ (1 / 2) (3 / 4) (1 / 6) (by norm_num) (by norm_num)
        (Ioo_subset_Ioc (by norm_num) (by norm_num)),
      stepMeasure_term_of_disjoint _ (3 / 4) 1 (1 / 12) (disjoint_Ioc_Ioo_right (by norm_num))]
    norm_num
  have h10_0 : (sensorQuantizedLaw obsLaw κ₁ 0).real {0} = 3 / 4 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, h10_1]
    norm_num
  have h11_0 : (sensorQuantizedLaw obsLaw κ₁ 1).real {0} = 1 / 4 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, h11_1]
    norm_num
  have h20_0 : (sensorQuantizedLaw obsLaw κ₂ 0).real {0} = 2 / 3 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, h20_1]
    norm_num
  have h21_0 : (sensorQuantizedLaw obsLaw κ₂ 1).real {0} = 1 / 3 := by
    rw [binaryQuantizedZeroProb_eq_one_sub, binaryQuantizedOneProb_def, h21_1]
    norm_num
  obtain ⟨hmin₁, huniq₁, hci₁⟩ := binary_symmetric_chernoffMoment_min (p := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [h10_0]; norm_num) h10_1 h11_0 (by rw [h11_1]; norm_num)
  obtain ⟨hmin₂, huniq₂, hci₂⟩ := binary_symmetric_chernoffMoment_min (p := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [h20_0]; norm_num) h20_1 h21_0 (by rw [h21_1]; norm_num)
  have hκ_12 : ∀ k : Fin 2, IsMarkovKernel (![κ₁, κ₂] k) := by
    intro k
    fin_cases k
    · dsimp; infer_instance
    · dsimp; infer_instance
  have hprod_eval : ∀ α : ℝ,
      chernoffMoment α (jointQuantizedLaw obsLaw ![κ₁, κ₂] 0)
        (jointQuantizedLaw obsLaw ![κ₁, κ₂] 1) =
        ((1 - (1 / 4 : ℝ)) ^ α * (1 / 4 : ℝ) ^ (1 - α) +
          (1 / 4 : ℝ) ^ α * (1 - (1 / 4 : ℝ)) ^ (1 - α)) *
        ((1 - (1 / 3 : ℝ)) ^ α * (1 / 3 : ℝ) ^ (1 - α) +
          (1 / 3 : ℝ) ^ α * (1 - (1 / 3 : ℝ)) ^ (1 - α)) := by
    intro α
    rw [@chernoffMoment_jointQuantizedLaw _ _ 2 2 obsLaw ![κ₁, κ₂] hκ_12 α,
      Fin.prod_univ_two, chernoffMoment_def, chernoffMoment_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h10_0, h10_1, h11_0, h11_1, h20_0, h20_1, h21_0, h21_1]
    norm_num
  have hjoint_ci :
      chernoffInfReal (jointQuantizedLaw obsLaw ![κ₁, κ₂] 0)
        (jointQuantizedLaw obsLaw ![κ₁, κ₂] 1) =
        chernoffInfReal (sensorQuantizedLaw obsLaw κ₁ 0) (sensorQuantizedLaw obsLaw κ₁ 1) +
          chernoffInfReal (sensorQuantizedLaw obsLaw κ₂ 0) (sensorQuantizedLaw obsLaw κ₂ 1) := by
    rw [chernoffMoment_product_eq_half (p₁ := 1 / 4) (p₂ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hprod_eval, hci₁, hci₂]
  have hmean_eq :
      avgChernoffInfReal 2 (jointQuantizedLaw obsLaw ![κ₁, κ₂]) =
        (chernoffInfReal (sensorQuantizedLaw obsLaw κ₁ 0) (sensorQuantizedLaw obsLaw κ₁ 1) +
          chernoffInfReal (sensorQuantizedLaw obsLaw κ₂ 0)
            (sensorQuantizedLaw obsLaw κ₂ 1)) / 2 := by
    rw [avgChernoffInfReal_def, hjoint_ci]
    norm_num
  have hlaw_ne : sensorQuantizedLaw obsLaw κ₁ 0 ≠ sensorQuantizedLaw obsLaw κ₂ 0 := by
    intro h
    have hr : (sensorQuantizedLaw obsLaw κ₁ 0).real {1} =
        (sensorQuantizedLaw obsLaw κ₂ 0).real {1} := by rw [h]
    rw [h10_1, h20_1] at hr
    norm_num at hr
  have hlt_const :
      avgChernoffInfReal 2 (jointQuantizedLaw obsLaw ![κ₁, κ₂]) <
        avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ₁)) := by
    rw [hmean_eq, avgChernoffInfReal_jointQuantizedLaw_const, hci₁, hci₂]
    set c₁ : ℝ := 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))
    set c₂ : ℝ := 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))
    have hc₁_pos : 0 < c₁ := by positivity
    have hcmp : c₁ < c₂ := by
      have hsq : c₁ ^ 2 < c₂ ^ 2 := by
        dsimp only [c₁, c₂]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hlog : Real.log c₁ < Real.log c₂ := Real.log_lt_log hc₁_pos hcmp
    linarith
  exact ⟨obsLaw, κ₁, κ₂, inferInstance, inferInstance, hκ_ne, hac0, hac1, hsupp0, hsupp1,
    h10_1, h11_1, h20_1, h21_1, hmin₁, huniq₁, hmin₂, huniq₂, hmean_eq, hlaw_ne, hlt_const⟩

/-- **Repaired Average-vs-Supremum Step for Identical Quantizer Optimality**: for any $K \ge 1$
and $f : \mathrm{Fin}\ K \to \mathbb{R}_{\ge 0}^\infty$, the arithmetic mean is bounded above by the
supremum $\frac{1}{K} \sum_{k=1}^K f(k) \le \sup_k f(k)$, attained at $k_0 = \arg\max_k f(k)$,
without requiring equal minimizers $\alpha_k^*$ to induce identical distributions. -/
theorem repaired_chernoff_max_step (K : ℕ) [NeZero K] (f : Fin K → ℝ≥0∞) :
    (∑ k : Fin K, f k) / (K : ℝ≥0∞) ≤ ⨆ k : Fin K, f k := by
  have hsum : ∑ k : Fin K, f k ≤ (K : ℝ≥0∞) * ⨆ k : Fin K, f k := by
    calc
      ∑ k : Fin K, f k ≤ ∑ _k : Fin K, ⨆ j : Fin K, f j :=
        Finset.sum_le_sum fun k _ ↦ le_iSup f k
      _ = (K : ℝ≥0∞) * ⨆ k : Fin K, f k := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hKtop : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  calc
    (∑ k : Fin K, f k) / (K : ℝ≥0∞)
      ≤ ((K : ℝ≥0∞) * ⨆ k : Fin K, f k) / (K : ℝ≥0∞) :=
        ENNReal.div_le_div_right hsum (K : ℝ≥0∞)
    _ = ⨆ k : Fin K, f k := by rw [mul_comm, ENNReal.mul_div_cancel_right hK0 hKtop]

/-- Attainment of the supremum in `repaired_chernoff_max_step` at a maximizing sensor index
$k_0 \in \mathrm{Fin}\ K$. -/
theorem repaired_chernoff_max_step_attained (K : ℕ) [NeZero K] (f : Fin K → ℝ≥0∞) :
    ∃ k₀ : Fin K, (∑ k : Fin K, f k) / (K : ℝ≥0∞) ≤ f k₀ ∧ f k₀ = ⨆ k : Fin K, f k := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hsup : f k₀ = ⨆ k : Fin K, f k :=
    le_antisymm (le_iSup f k₀) (iSup_le fun k ↦ hk₀ k (Finset.mem_univ k))
  exact ⟨k₀, (repaired_chernoff_max_step K f).trans_eq hsup.symm, hsup⟩

end Erratum2

/-! ### Erratum 3: Unnormalized empirical batch average for gamma -/

section Erratum3

/-- **Repaired Normalized Batch Empirical Average**: for any batch size $B \ge 1$ and controller
outputs $G(x_t) \in [0, 1]$, the $1/B$-normalized empirical average
$\frac{1}{B} \sum_{t=1}^B G(x_t)$ lies in $[0, 1]$. -/
theorem repaired_normalized_batch_gamma_mem_Icc (B : ℕ) [NeZero B]
    (G : ℝ → ℝ) (x : Fin B → ℝ) (hG : ∀ t, G (x t) ∈ Set.Icc (0 : ℝ) 1) :
    (∑ t : Fin B, G (x t)) / (B : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hB : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  refine ⟨div_nonneg (Finset.sum_nonneg fun t _ ↦ (hG t).1) hB.le, (div_le_one hB).2 ?_⟩
  calc
    ∑ t : Fin B, G (x t) ≤ ∑ _t : Fin B, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ (hG t).2
    _ = B := by simp

/-- **Unnormalized Empirical Batch Sum Exceeds 1 Counterexample**:
For the logistic probability controller $G(x) = \mathrm{sigmoid}(x) \in [0, 1]$, batch size
$B = 2$, and batch samples $x_t = 1$, the unnormalized batch sum satisfies
$\sum_{t=1}^2 G(x_t) > 1$ (so $1 - \sum_{t=1}^2 G(x_t) < 0$), whereas the $1/B$-normalized
empirical average lies in $[0, 1]$. -/
theorem erratum3_unnormalized_batch_gamma_counterexample :
    let G : ℝ → ℝ := Real.sigmoid
    let x : Fin 2 → ℝ := fun _ ↦ 1
    (∀ y, G y ∈ Set.Icc (0 : ℝ) 1) ∧
      1 < (∑ t : Fin 2, G (x t)) ∧
      1 - (∑ t : Fin 2, G (x t)) < 0 ∧
      0 ≤ (∑ t : Fin 2, G (x t)) / (2 : ℝ) ∧
      (∑ t : Fin 2, G (x t)) / (2 : ℝ) ≤ 1 := by
  intro G x
  have hG_mem : ∀ y : ℝ, G y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y ↦ ⟨Real.sigmoid_nonneg y, Real.sigmoid_le_one y⟩
  have hsum_gt : 1 < ∑ t : Fin 2, G (x t) := by
    rw [Fin.sum_univ_two]
    dsimp only [G, x]
    have hgt : (2 : ℝ)⁻¹ < Real.sigmoid 1 :=
      Real.sigmoid_zero ▸ Real.sigmoid_strictMono zero_lt_one
    linarith
  have hsub_neg : 1 - (∑ t : Fin 2, G (x t)) < 0 := sub_neg.2 hsum_gt
  have hnorm_mem := repaired_normalized_batch_gamma_mem_Icc 2 G x (fun t ↦ hG_mem (x t))
  exact ⟨hG_mem, hsum_gt, hsub_neg, hnorm_mem.1, hnorm_mem.2⟩

end Erratum3

end Papers.arxiv_2404_00309
