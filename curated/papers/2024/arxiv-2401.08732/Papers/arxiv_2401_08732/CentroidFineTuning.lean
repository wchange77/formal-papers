module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linfeng Ye, Shayan Mohajer Hamidi, Renhao
   Tan, En-Hui Yang, "Bayes Conditional Distribution Estimation for Knowledge Distillation Based
   on Conditional Mutual Information", arXiv:2401.08732 (v1), https://arxiv.org/abs/2401.08732v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08732.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Order.Field

/-!
# Empirical CMI, Temperature Scaling Limits, and Frozen-Centroid MCMI Fine-Tuning

Empirical conditional mutual information (CMI) realization under dataset measures, cluster
concentration characterizations, temperature-softmax argmax invariance, low- and high-temperature
asymptotics, interior CMI peaking, and the frozen-centroid fine-tuning KL decomposition and
equality characterization for maximum conditional mutual information (MCMI) estimation in
`arXiv:2401.08732v1`, formalized under standard Lean axioms.

## Main declarations

* `classCentroid_empDatasetMeasure`, `modelCMI_empDatasetMeasure`, `empCMI_eq_avg_sum`,
  `empCMI_nonneg`, `empCMI_eq_zero_iff`: population-to-empirical realization of `classCentroid`
  and `modelCMI` under `empDatasetMeasure`, sample-average identity, nonnegativity, and zero-CMI
  classwise collapse characterization.
* `isArgmaxPredictor_tempSoftmax_iff`, `tendsto_weights_tempSoftmax_nhdsWithin_zero_of_lt`,
  `tendsto_weights_tempSoftmax_nhdsWithin_zero_of_argmax`, `tendsto_weights_tempSoftmax_atTop`,
  `tendsto_empCMI_tempSoftmax_atTop`, `exists_tempSoftmax_interior_empCMI_peak`: positive
  temperature argmax invariance, $T \to 0^+$ one-hot argmax convergence, $T \to \infty$ uniform
  and zero-CMI limits, and existence of an interior temperature peak $T^* > 1$.
* `mcmiFrozenObjective_self`, `mcmiFrozenObjective_eq_mcmiObjective_add_kl`,
  `mcmiObjective_le_mcmiFrozenObjective`, `mcmiFrozenObjective_eq_mcmiObjective_iff`,
  `mcmiObjective_le_mcmiFrozenObjective_tempSoftmax`: frozen-centroid MCMI fine-tuning KL drift
  identity, upper-bound inequality, exact centroid-matching equality characterization, and
  unconditional initialization from `tempSoftmax` teachers.

## Source correspondence

In `main.tex` (`arXiv:2401.08732v1`):
* Section 4.2, `\label{eq:emp_CMI}` and `\label{eq:Qemp}` (`main.tex:249-253`):
  `classCentroid_empDatasetMeasure`, `modelCMI_empDatasetMeasure`, `empCMI_eq_avg_sum`,
  `empCMI_nonneg`, `empCMI_eq_zero_iff`.
* Section 4.3 (`main.tex:274-283`) and Appendix A.4 (`main.tex:650-655`):
  `isArgmaxPredictor_tempSoftmax_iff`, `tendsto_weights_tempSoftmax_nhdsWithin_zero_of_lt`,
  `tendsto_weights_tempSoftmax_nhdsWithin_zero_of_argmax`, `tendsto_weights_tempSoftmax_atTop`,
  `tendsto_empCMI_tempSoftmax_atTop`, `exists_tempSoftmax_interior_empCMI_peak`.
* Section 5, `\label{eq:lossMCMI}` (`main.tex:330-351`): `mcmiFrozenObjective_self`,
  `mcmiFrozenObjective_eq_mcmiObjective_add_kl`, `mcmiObjective_le_mcmiFrozenObjective`,
  `mcmiFrozenObjective_eq_mcmiObjective_iff`,
  `mcmiObjective_le_mcmiFrozenObjective_tempSoftmax`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08732

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (b i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

section EmpiricalCMI

private lemma empDatasetMeasure_snd_singleton {𝒳 L : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace L] [MeasurableSingletonClass L] {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → L)
    (c : L) :
    (empDatasetMeasure x y).snd {c} =
      (N : ℝ≥0∞)⁻¹ * ((classSampleSet y c).card : ℝ≥0∞) := by
  classical
  have hSc : MeasurableSet (Prod.snd ⁻¹' ({c} : Set L) : Set (𝒳 × L)) :=
    measurable_snd (measurableSet_singleton c)
  rw [Measure.snd_apply (measurableSet_singleton c), empDatasetMeasure_def, smul_apply,
    smul_eq_mul]
  congr 1
  have hsum : ∀ s : Finset (Fin N),
      (∑ n ∈ s, Measure.dirac (x n, y n)) (Prod.snd ⁻¹' ({c} : Set L)) =
        ((s.filter fun n ↦ y n = c).card : ℝ≥0∞) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih,
        Measure.dirac_apply' (x a, y a) hSc, Finset.filter_insert]
      by_cases hya : y a = c <;> simp [hya, ha, add_comm]
  rw [hsum Finset.univ]
  congr 2
  ext j
  simp

/-- Population class-conditional output centroid under `empDatasetMeasure` recovers
`empClassCentroid` for every coordinate-measurable classifier. -/
theorem classCentroid_empDatasetMeasure {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    [MeasurableSingletonClass L] {N : ℕ} [NeZero N] (x : Fin N → 𝒳) (y : Fin N → L)
    {f : 𝒳 → StdSimplex ℝ L} (hf : ∀ i : L, Measurable fun u ↦ (f u).weights i) (c : L) :
    classCentroid (empDatasetMeasure x y) f c = empClassCentroid x y f c := by
  ext i
  have hsnd := empDatasetMeasure_snd_singleton x y c
  rcases (classSampleSet y c).eq_empty_or_nonempty with hemp | hne
  · have hz : (empDatasetMeasure x y).snd {c} = 0 := by simp [hsnd, hemp]
    rw [classCentroid_apply_of_eq_zero _ _ hz, empClassCentroid_apply, hemp]
    simp
  · have hN_inv : (N : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N)
    have hcard_ne : ((classSampleSet y c).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 hne.card_pos.ne'
    have hnz : (empDatasetMeasure x y).snd {c} ≠ 0 := by
      rw [hsnd]
      exact mul_ne_zero hN_inv hcard_ne
    rw [classCentroid_apply_of_ne_zero _ _ hnz, empClassCentroid_apply]
    have hSc : MeasurableSet (Prod.snd ⁻¹' ({c} : Set L) : Set (𝒳 × L)) :=
      measurable_snd (measurableSet_singleton c)
    let g : 𝒳 × L → ℝ :=
      (Prod.snd ⁻¹' ({c} : Set L)).indicator fun z : 𝒳 × L ↦ (f z.1).weights i
    have hg : StronglyMeasurable g :=
      (((hf i).comp measurable_fst).indicator hSc).stronglyMeasurable
    rw [← integral_indicator hSc]
    change (∫ z, g z ∂empDatasetMeasure x y) / (empDatasetMeasure x y).snd.real {c} = _
    rw [empDatasetMeasure_def, integral_smul_measure,
      integral_finsetSum_measure (fun n _ ↦ integrable_dirac' hg (by simp)),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    have hdirac : (∑ n : Fin N, ∫ z, g z ∂Measure.dirac (x n, y n)) =
        ∑ j ∈ classSampleSet y c, (f (x j)).weights i := by
      classical
      trans ∑ n : Fin N, if y n = c then (f (x n)).weights i else 0
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_dirac' g (x n, y n) hg]
        by_cases hyn : y n = c <;> simp [g, hyn]
      · rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
    have hreal : (empDatasetMeasure x y).snd.real {c} =
        (N : ℝ)⁻¹ * ((classSampleSet y c).card : ℝ) := by
      rw [Measure.real, hsnd, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
    have hN_real : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N))
    rw [hdirac, ← empDatasetMeasure_def, hreal, mul_div_mul_left _ _ hN_real, div_eq_inv_mul]

section FiniteEmpiricalCMI

variable {𝒳 L : Type*} [Fintype L] {N : ℕ}

private lemma weights_empClassCentroidSimplex (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) (c : L) (hne : (classSampleSet y c).Nonempty) :
    ⇑(empClassCentroidSimplex x y f c hne).weights = empClassCentroid x y f c := by
  ext i; exact weights_empClassCentroidSimplex_apply x y f c hne i

omit [Fintype L] in
private lemma weights_eq_zero_of_empClassCentroid_eq_zero {x : Fin N → 𝒳} {y : Fin N → L}
    {f : 𝒳 → StdSimplex ℝ L} {c i : L} {j : Fin N} (hj : j ∈ classSampleSet y c)
    (hc : empClassCentroid x y f c i = 0) : (f (x j)).weights i = 0 := by
  have hne : (classSampleSet y c).Nonempty := ⟨j, hj⟩
  have hcard : ((classSampleSet y c).card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 hne.card_pos.ne')
  rw [empClassCentroid_apply] at hc
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (f (x k)).weights_nonneg i).1
    ((mul_eq_zero.1 hc).resolve_left hcard) j hj

private lemma emp_kl_nonneg (x : Fin N → 𝒳) (y : Fin N → L) (f : 𝒳 → StdSimplex ℝ L) {c : L}
    {j : Fin N} (hj : j ∈ classSampleSet y c) :
    0 ≤ discreteKLDiv (f (x j)).weights (empClassCentroid x y f c) := by
  have hne : (classSampleSet y c).Nonempty := ⟨j, hj⟩
  rw [← weights_empClassCentroidSimplex x y f c hne, ← simplexKLDiv_def]
  exact simplexKLDiv_nonneg fun i hi ↦ weights_eq_zero_of_empClassCentroid_eq_zero hj
    (by rwa [weights_empClassCentroidSimplex_apply] at hi)

/-- Sample-average representation of empirical CMI:
$\mathrm{CMI}_{\mathrm{emp}}(f) = \frac{1}{N} \sum_{n=1}^N \mathrm{KL}(P_{x_n} \Vert
Q_{\mathrm{emp}}^{y_n})$. -/
theorem empCMI_eq_avg_sum (x : Fin N → 𝒳) (y : Fin N → L) (f : 𝒳 → StdSimplex ℝ L) :
    empCMI x y f = (N : ℝ)⁻¹ * ∑ n : Fin N,
      discreteKLDiv (f (x n)).weights (empClassCentroid x y f (y n)) := by
  classical
  rw [empCMI_def]; congr 1
  trans ∑ c : L, ∑ j : Fin N,
      if y j = c then discreteKLDiv (f (x j)).weights (empClassCentroid x y f (y j)) else 0
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_filter, show classSampleSet y c = Finset.univ.filter (fun j ↦ y j = c) by
      ext j; simp]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Population `modelCMI` evaluated under `empDatasetMeasure` recovers `empCMI` for every
coordinate-measurable classifier. -/
theorem modelCMI_empDatasetMeasure [MeasurableSpace 𝒳] [MeasurableSpace L]
    [MeasurableSingletonClass L] [NeZero N] (x : Fin N → 𝒳) (y : Fin N → L)
    {f : 𝒳 → StdSimplex ℝ L} (hf : ∀ i : L, Measurable fun u ↦ (f u).weights i) :
    modelCMI (empDatasetMeasure x y) f = empCMI x y f := by
  rw [modelCMI_def]
  simp_rw [classCentroid_empDatasetMeasure x y hf]
  let g : 𝒳 × L → ℝ := fun z ↦ discreteKLDiv (f z.1).weights (empClassCentroid x y f z.2)
  have hg_meas : Measurable g := by
    have heq : g = fun z : 𝒳 × L ↦ ∑ i : L,
        (f z.1).weights i * Real.log ((f z.1).weights i / empClassCentroid x y f z.2 i) := by
      ext z
      exact discreteKLDiv_eq_sum (f z.1).weights (empClassCentroid x y f z.2)
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hfw : Measurable fun z : 𝒳 × L ↦ (f z.1).weights i := (hf i).comp measurable_fst
    have hcent : Measurable fun z : 𝒳 × L ↦ empClassCentroid x y f z.2 i := by
      have hce : (fun z : 𝒳 × L ↦ empClassCentroid x y f z.2 i) = fun z : 𝒳 × L ↦
          ∑ c : L, (Prod.snd ⁻¹' ({c} : Set L)).indicator
            (fun _ : 𝒳 × L ↦ empClassCentroid x y f c i) z := by
        ext z; classical
        rw [Finset.sum_eq_single z.2]
        · simp
        · intro c _ hcz; simp [Ne.symm hcz]
        · intro hz; exact absurd (Finset.mem_univ z.2) hz
      rw [hce]
      exact Finset.measurable_sum _ fun c _ ↦
        measurable_const.indicator (measurable_snd (measurableSet_singleton c))
    exact hfw.mul (Real.measurable_log.comp (hfw.div hcent))
  have hg : StronglyMeasurable g := hg_meas.stronglyMeasurable
  change (∫ z, g z ∂empDatasetMeasure x y) = empCMI x y f
  rw [empDatasetMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun n _ ↦ integrable_dirac' hg (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, empCMI_eq_avg_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ integral_dirac' g (x n, y n) hg

/-- Empirical CMI $\mathrm{CMI}_{\mathrm{emp}}(f)$ is nonnegative. -/
theorem empCMI_nonneg (x : Fin N → 𝒳) (y : Fin N → L) (f : 𝒳 → StdSimplex ℝ L) :
    0 ≤ empCMI x y f := by
  rw [empCMI_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ hj ↦ emp_kl_nonneg x y f hj)

/-- Empirical CMI vanishes if and only if the classifier assigns identical probability vectors to
all training samples sharing the same ground-truth label. -/
theorem empCMI_eq_zero_iff (x : Fin N → 𝒳) (y : Fin N → L) (f : 𝒳 → StdSimplex ℝ L) :
    empCMI x y f = 0 ↔ ∀ i j : Fin N, y i = y j → f (x i) = f (x j) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [empCMI_def]
  · have hinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hN)
    rw [empCMI_eq_avg_sum]
    have hnn : ∀ n : Fin N,
        0 ≤ discreteKLDiv (f (x n)).weights (empClassCentroid x y f (y n)) :=
      fun n ↦ emp_kl_nonneg x y f (mem_classSampleSet_iff.2 rfl)
    constructor
    · intro h0 i j hyij
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun n _ ↦ hnn n).1
        ((mul_eq_zero.1 h0).resolve_left hinv)
      have heq_cent : ∀ n : Fin N, ⇑(f (x n)).weights = empClassCentroid x y f (y n) := fun n ↦ by
        have hmem : n ∈ classSampleSet y (y n) := mem_classSampleSet_iff.2 rfl
        have hne : (classSampleSet y (y n)).Nonempty := ⟨n, hmem⟩
        have hs : f (x n) = empClassCentroidSimplex x y f (y n) hne :=
          (simplexKLDiv_eq_zero_iff fun m hm ↦ weights_eq_zero_of_empClassCentroid_eq_zero hmem
            (by rwa [weights_empClassCentroidSimplex_apply] at hm)).1
            (by rw [simplexKLDiv_def, weights_empClassCentroidSimplex]
                exact hzero n (Finset.mem_univ n))
        rw [hs, weights_empClassCentroidSimplex]
      ext m
      exact (congrFun (heq_cent i) m).trans (by rw [hyij]; exact (congrFun (heq_cent j) m).symm)
    · intro hconst
      suffices (∑ n : Fin N,
          discreteKLDiv (f (x n)).weights (empClassCentroid x y f (y n))) = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hne : (classSampleSet y (y n)).Nonempty := ⟨n, mem_classSampleSet_iff.2 rfl⟩
      have hcent : empClassCentroid x y f (y n) = ⇑(f (x n)).weights := by
        ext m; rw [empClassCentroid_apply]
        have hsum_eq : ∑ k ∈ classSampleSet y (y n), (f (x k)).weights m =
            ((classSampleSet y (y n)).card : ℝ) * (f (x n)).weights m := by
          trans ∑ _k ∈ classSampleSet y (y n), (f (x n)).weights m
          · exact Finset.sum_congr rfl fun k hk ↦ by rw [hconst k n (mem_classSampleSet_iff.1 hk)]
          · simp
        rw [hsum_eq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hne.card_pos.ne')]
      rw [hcent, discreteKLDiv_self]

end FiniteEmpiricalCMI

end EmpiricalCMI

section TemperatureRole

private lemma isArgmaxPredictor_tempSoftmax_iff_logits {𝒳 L : Type*} [Fintype L] [Nonempty L]
    {T : ℝ} (hT : 0 < T) (logits : 𝒳 → L → ℝ) (yTilde : 𝒳 → L) :
    IsArgmaxPredictor (tempSoftmax T logits) yTilde ↔
      ∀ (x : 𝒳) (c : L), logits x c ≤ logits x (yTilde x) := by
  rw [isArgmaxPredictor_iff]; refine forall_congr' fun x ↦ forall_congr' fun c ↦ ?_
  have hZ : 0 < ∑ k : L, Real.exp (logits x k / T) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [weights_tempSoftmax_apply, weights_tempSoftmax_apply, div_le_div_iff_of_pos_right hZ,
    Real.exp_le_exp, div_le_div_iff_of_pos_right hT]

/-- Positive temperature scaling $T > 0$ preserves argmax label predictions identically:
$\arg\max_c P_{x, T}[c] = \arg\max_c P_{x, 1}[c]$. -/
theorem isArgmaxPredictor_tempSoftmax_iff {𝒳 L : Type*} [Fintype L] [Nonempty L]
    {T : ℝ} (hT : 0 < T) (logits : 𝒳 → L → ℝ) (yTilde : 𝒳 → L) :
    IsArgmaxPredictor (tempSoftmax T logits) yTilde ↔
      IsArgmaxPredictor (tempSoftmax 1 logits) yTilde := by
  rw [isArgmaxPredictor_tempSoftmax_iff_logits hT,
    isArgmaxPredictor_tempSoftmax_iff_logits zero_lt_one]

/-- Low-temperature decay of suboptimal softmax coordinates: whenever `logits x c < logits x cStar`,
`(tempSoftmax T logits x).weights c → 0` as $T \to 0^+$. -/
theorem tendsto_weights_tempSoftmax_nhdsWithin_zero_of_lt {𝒳 L : Type*} [Fintype L] [Nonempty L]
    (logits : 𝒳 → L → ℝ) (x : 𝒳) {c cStar : L} (hlt : logits x c < logits x cStar) :
    Tendsto (fun T : ℝ ↦ (tempSoftmax T logits x).weights c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hneg : logits x c - logits x cStar < 0 := sub_neg.2 hlt
  have hlin : Tendsto (fun T : ℝ ↦ (logits x c - logits x cStar) / T)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    simp_rw [div_eq_mul_inv]
    exact Filter.Tendsto.const_mul_atTop_of_neg hneg tendsto_inv_nhdsGT_zero
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp ((logits x c - logits x cStar) / T))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun T ↦ (tempSoftmax T logits x).weights_nonneg c) (fun T ↦ ?_)
  rw [weights_tempSoftmax_apply, sub_div, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
    (Finset.single_le_sum (f := fun k ↦ Real.exp (logits x k / T))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ cStar))

/-- Low-temperature concentration at a strict argmax logit: if `cStar` strictly dominates every
other class logit at `x`, then `(tempSoftmax T logits x).weights cStar → 1` as $T \to 0^+$. -/
theorem tendsto_weights_tempSoftmax_nhdsWithin_zero_of_argmax {𝒳 L : Type*} [Fintype L]
    [Nonempty L] (logits : 𝒳 → L → ℝ) (x : 𝒳) {cStar : L}
    (hmax : ∀ c : L, c ≠ cStar → logits x c < logits x cStar) :
    Tendsto (fun T : ℝ ↦ (tempSoftmax T logits x).weights cStar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  have herase : Tendsto (fun T : ℝ ↦ ∑ c ∈ Finset.univ.erase cStar,
      (tempSoftmax T logits x).weights c) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_sum_finset (Finset.univ.erase cStar) fun c hc ↦
      tendsto_weights_tempSoftmax_nhdsWithin_zero_of_lt logits x
        (hmax c (Finset.ne_of_mem_erase hc))
  have hsub : Tendsto (fun T : ℝ ↦ 1 - ∑ c ∈ Finset.univ.erase cStar,
      (tempSoftmax T logits x).weights c) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub herase
  refine hsub.congr fun T ↦ ?_
  have htot := (tempSoftmax T logits x).total_of_fintype
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cStar)] at htot
  linarith

/-- As temperature $T \to \infty$, every coordinate of `tempSoftmax T logits x` converges to the
uniform class probability $|L|^{-1}$. -/
theorem tendsto_weights_tempSoftmax_atTop {𝒳 L : Type*} [Fintype L] [Nonempty L]
    (logits : 𝒳 → L → ℝ) (x : 𝒳) (c : L) :
    Tendsto (fun T : ℝ ↦ (tempSoftmax T logits x).weights c) atTop
      (nhds (Fintype.card L : ℝ)⁻¹) := by
  have hexp : ∀ k : L, Tendsto (fun T : ℝ ↦ Real.exp (logits x k / T)) atTop (nhds 1) := fun k ↦ by
    have hdiv : Tendsto (fun T : ℝ ↦ logits x k * T⁻¹) atTop (nhds (logits x k * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simp only [← div_eq_mul_inv, mul_zero] at hdiv
    have hc := (Real.continuous_exp.tendsto 0).comp hdiv; rwa [Real.exp_zero] at hc
  have hsum : Tendsto (fun T : ℝ ↦ ∑ k : L, Real.exp (logits x k / T)) atTop
      (nhds (Fintype.card L : ℝ)) := by simpa using tendsto_sum_finset Finset.univ fun k _ ↦ hexp k
  simp_rw [weights_tempSoftmax_apply]
  have hq := Filter.Tendsto.div (hexp c) hsum (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rwa [one_div] at hq

/-- High-temperature limit of empirical CMI: as $T \to \infty$,
$\mathrm{CMI}_{\mathrm{emp}}(\mathrm{tempSoftmax}_T) \to 0$. -/
theorem tendsto_empCMI_tempSoftmax_atTop {𝒳 L : Type*} [Fintype L] [Nonempty L] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → L) (logits : 𝒳 → L → ℝ) :
    Tendsto (fun T : ℝ ↦ empCMI x y (tempSoftmax T logits)) atTop (nhds 0) := by
  set u : ℝ := (Fintype.card L : ℝ)⁻¹
  have hu_ne : u ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  simp_rw [empCMI_def]
  suffices hkl : ∀ (c : L) (j : Fin N), j ∈ classSampleSet y c →
      Tendsto (fun T : ℝ ↦ discreteKLDiv (tempSoftmax T logits (x j)).weights
        (empClassCentroid x y (tempSoftmax T logits) c)) atTop (nhds 0) by
    have houter := tendsto_sum_finset Finset.univ fun c _ ↦
      show Tendsto (fun T : ℝ ↦ ∑ j ∈ classSampleSet y c,
        discreteKLDiv (tempSoftmax T logits (x j)).weights
          (empClassCentroid x y (tempSoftmax T logits) c)) atTop (nhds 0) by
        simpa using tendsto_sum_finset (classSampleSet y c) fun j hj ↦ hkl c j hj
    simp only [Finset.sum_const_zero] at houter
    have hmul := houter.const_mul (N : ℝ)⁻¹; rwa [mul_zero] at hmul
  intro c j hj; have hne : (classSampleSet y c).Nonempty := ⟨j, hj⟩
  have hcard : ((classSampleSet y c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  simp_rw [discreteKLDiv_eq_sum]
  suffices hcoord : ∀ i : L, Tendsto (fun T : ℝ ↦ (tempSoftmax T logits (x j)).weights i *
      Real.log ((tempSoftmax T logits (x j)).weights i /
        empClassCentroid x y (tempSoftmax T logits) c i)) atTop (nhds 0) by
    simpa using tendsto_sum_finset Finset.univ fun i _ ↦ hcoord i
  intro i
  have hcent : Tendsto (fun T : ℝ ↦ empClassCentroid x y (tempSoftmax T logits) c i)
      atTop (nhds u) := by
    simp_rw [empClassCentroid_apply]
    have hcsum := tendsto_sum_finset (classSampleSet y c) fun k _ ↦
      tendsto_weights_tempSoftmax_atTop logits (x k) i
    simp only [Finset.sum_const, nsmul_eq_mul] at hcsum
    have hcm := hcsum.const_mul ((classSampleSet y c).card : ℝ)⁻¹
    rwa [inv_mul_cancel_left₀ hcard] at hcm
  have hratio : Tendsto (fun T : ℝ ↦ (tempSoftmax T logits (x j)).weights i /
      empClassCentroid x y (tempSoftmax T logits) c i) atTop (nhds 1) := by
    have hd := Filter.Tendsto.div (tendsto_weights_tempSoftmax_atTop logits (x j) i) hcent hu_ne
    rwa [show (Fintype.card L : ℝ)⁻¹ / u = 1 from div_self hu_ne] at hd
  have hlog : Tendsto (fun T : ℝ ↦ Real.log ((tempSoftmax T logits (x j)).weights i /
      empClassCentroid x y (tempSoftmax T logits) c i)) atTop (nhds 0) := by
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio; rwa [Real.log_one] at hl
  have hprod := Filter.Tendsto.mul (tendsto_weights_tempSoftmax_atTop logits (x j) i) hlog
  rwa [mul_zero] at hprod

private lemma jensenShannon_bool_le {u₀ u₁ ε : ℝ} (hu₀ : 0 < u₀) (hu₁ : 0 < u₁)
    (hε₀ : u₀ ≤ ε) (hε₁ : u₁ ≤ ε) (hε : ε ≤ 2⁻¹)
    {p₀ p₁ : StdSimplex ℝ Bool} (hp₀ : p₀.weights false = u₀) (hp₁ : p₁.weights false = u₁) :
    (2 : ℝ)⁻¹ * (discreteKLDiv p₀.weights (fun b ↦ (2 : ℝ)⁻¹ * (p₀.weights b + p₁.weights b)) +
      discreteKLDiv p₁.weights (fun b ↦ (2 : ℝ)⁻¹ * (p₀.weights b + p₁.weights b))) ≤ ε := by
  have hp₀_t : p₀.weights true = 1 - u₀ := by
    have h := p₀.total_of_fintype; rw [Fintype.sum_bool, hp₀] at h; linarith
  have hp₁_t : p₁.weights true = 1 - u₁ := by
    have h := p₁.total_of_fintype; rw [Fintype.sum_bool, hp₁] at h; linarith
  have hpair : ∀ {a b : ℝ}, 0 < a → 0 < b →
      a * Real.log (a / ((2 : ℝ)⁻¹ * (a + b))) + b * Real.log (b / ((2 : ℝ)⁻¹ * (a + b))) ≤
        (a - b) ^ 2 / (a + b) := fun {a b} ha hb ↦ by
    have hm : 0 < (2 : ℝ)⁻¹ * (a + b) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hm)) ha.le
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hm)) hb.le
    have halg : a * (a / ((2 : ℝ)⁻¹ * (a + b)) - 1) + b * (b / ((2 : ℝ)⁻¹ * (a + b)) - 1) =
        (a - b) ^ 2 / (a + b) := by field_simp [show a + b ≠ 0 by positivity]; ring
    linarith
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hp₀, hp₁, hp₀_t, hp₁_t]
  have hf_b := (hpair hu₀ hu₁).trans (show (u₀ - u₁) ^ 2 / (u₀ + u₁) ≤ ε by
    rw [div_le_iff₀ (by positivity)]; nlinarith)
  have ht_b := (hpair (show 0 < 1 - u₀ by linarith) (show 0 < 1 - u₁ by linarith)).trans
    (show (1 - u₀ - (1 - u₁)) ^ 2 / (1 - u₀ + (1 - u₁)) ≤ ε by
      rw [div_le_iff₀ (by linarith)]; nlinarith)
  linarith

private lemma discreteKLDiv_ge_sq_sqrt_sub {L : Type*} [Fintype L] (p : StdSimplex ℝ L)
    {q : L → ℝ} (hp : ∀ i, 0 < p.weights i) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∑ i : L, q i = 1)
    (c : L) : (Real.sqrt (p.weights c) - Real.sqrt (q c)) ^ 2 ≤ discreteKLDiv p.weights q := by
  have hterm : ∀ i : L, (Real.sqrt (p.weights i) - Real.sqrt (q i)) ^ 2 - (q i - p.weights i) ≤
      p.weights i * Real.log (p.weights i / q i) := fun i ↦ by
    have hpi := hp i; have hqi := hq₀ i
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hqi hpi))
    rw [Real.log_sqrt (div_nonneg hqi.le hpi.le), Real.log_div hqi.ne' hpi.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
    have hsp_ne : Real.sqrt (p.weights i) ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have hsp2 : Real.sqrt (p.weights i) ^ 2 = p.weights i := Real.sq_sqrt hpi.le
    have hsq2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt hqi.le
    have hsq_eq : (Real.sqrt (p.weights i) - Real.sqrt (q i)) ^ 2 - (q i - p.weights i) =
        2 * (p.weights i - p.weights i * Real.sqrt (q i / p.weights i)) := by
      rw [Real.sqrt_div hqi.le]
      have hdiv : p.weights i * (Real.sqrt (q i) / Real.sqrt (p.weights i)) =
          Real.sqrt (p.weights i) * Real.sqrt (q i) := by
        conv_lhs => arg 1; rw [← hsp2]
        field_simp [hsp_ne]
      rw [hdiv]; nlinarith [hsp2, hsq2]
    rw [Real.log_div hpi.ne' hqi.ne']; linarith
  have hsum : ∑ i : L, (Real.sqrt (p.weights i) - Real.sqrt (q i)) ^ 2 ≤
      discreteKLDiv p.weights q := by
    rw [discreteKLDiv_eq_sum]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
    rwa [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq₁, p.total_of_fintype, sub_self,
      sub_zero] at hle
  exact (Finset.single_le_sum (f := fun i : L ↦ (Real.sqrt (p.weights i) - Real.sqrt (q i)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)).trans hsum

/-- Existence of an interior temperature peak for empirical CMI: there exist a logit network, a
labeled dataset, and an intermediate temperature $T^* > 1$ at which empirical CMI strictly exceeds
its $T = 1$ value while decaying to $0$ as $T \to \infty$. -/
theorem exists_tempSoftmax_interior_empCMI_peak :
    ∃ (logits : Bool → Bool → ℝ) (x y : Fin 2 → Bool) (TStar : ℝ), 1 < TStar ∧
      empCMI x y (tempSoftmax 1 logits) < empCMI x y (tempSoftmax TStar logits) ∧
      Tendsto (fun T : ℝ ↦ empCMI x y (tempSoftmax T logits)) atTop (nhds 0) := by
  let logits : Bool → Bool → ℝ := fun inp c ↦
      if c then (if inp then 10 * Real.log 100 else 10 * Real.log 2) else 0
  let x : Fin 2 → Bool := ![false, true]; let y : Fin 2 → Bool := fun _ ↦ false
  refine ⟨logits, x, y, 10, by norm_num, ?_, tendsto_empCMI_tempSoftmax_atTop x y logits⟩
  have hsample_f : classSampleSet y false = Finset.univ := by ext j; simp [y]
  have hsample_t : classSampleSet y true = ∅ := by ext j; simp [y]
  have hemp_formula : ∀ f : Bool → StdSimplex ℝ Bool, empCMI x y f = (2 : ℝ)⁻¹ *
      (discreteKLDiv (f false).weights
        (fun b ↦ (2 : ℝ)⁻¹ * ((f false).weights b + (f true).weights b)) +
      discreteKLDiv (f true).weights
        (fun b ↦ (2 : ℝ)⁻¹ * ((f false).weights b + (f true).weights b))) :=
    fun f ↦ by
      have hcent : empClassCentroid x y f false =
          fun b ↦ (2 : ℝ)⁻¹ * ((f false).weights b + (f true).weights b) := by
        ext b; rw [empClassCentroid_apply, hsample_f]; simp [Fin.sum_univ_two, x]
      rw [empCMI_def, Fintype.sum_bool, hsample_t, hsample_f, hcent]; simp [Fin.sum_univ_two, x]
  have hexp_mul : ∀ {a : ℝ}, 0 < a → Real.exp (10 * Real.log a) = a ^ (10 : ℕ) := fun {a} ha ↦ by
    rw [show (10 : ℝ) * Real.log a = ((10 : ℕ) : ℝ) * Real.log a by norm_num,
      Real.exp_nat_mul, Real.exp_log ha]
  have hw1_f : (tempSoftmax 1 logits false).weights false = (1025 : ℝ)⁻¹ := by
    rw [weights_tempSoftmax_apply, Fintype.sum_bool]
    simp only [logits, Bool.false_eq_true, ↓reduceIte, div_one, Real.exp_zero]
    rw [hexp_mul (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hw1_t : (tempSoftmax 1 logits true).weights false = (1 + (100 : ℝ) ^ (10 : ℕ))⁻¹ := by
    rw [weights_tempSoftmax_apply, Fintype.sum_bool]
    simp only [logits, Bool.false_eq_true, ↓reduceIte, div_one, Real.exp_zero]
    rw [hexp_mul (by norm_num : (0 : ℝ) < 100)]; ring
  have hcmi1_le : empCMI x y (tempSoftmax 1 logits) ≤ (1025 : ℝ)⁻¹ := by
    rw [hemp_formula]
    exact jensenShannon_bool_le (ε := (1025 : ℝ)⁻¹) (by norm_num) (by positivity) le_rfl
      (by norm_num) (by norm_num) hw1_f hw1_t
  have hw10_f : (tempSoftmax 10 logits false).weights false = (3 : ℝ)⁻¹ := by
    rw [weights_tempSoftmax_apply, Fintype.sum_bool]
    simp only [logits, Bool.false_eq_true, ↓reduceIte, zero_div, Real.exp_zero]
    rw [mul_div_cancel_left₀ _ (by norm_num : (10 : ℝ) ≠ 0),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hw10_t : (tempSoftmax 10 logits true).weights false = (101 : ℝ)⁻¹ := by
    rw [weights_tempSoftmax_apply, Fintype.sum_bool]
    simp only [logits, Bool.false_eq_true, ↓reduceIte, zero_div, Real.exp_zero]
    rw [mul_div_cancel_left₀ _ (by norm_num : (10 : ℝ) ≠ 0),
      Real.exp_log (by norm_num : (0 : ℝ) < 100)]; norm_num
  let q10 : Bool → ℝ := fun b ↦
    (2 : ℝ)⁻¹ * ((tempSoftmax 10 logits false).weights b + (tempSoftmax 10 logits true).weights b)
  have hq10_pos : ∀ b : Bool, 0 < q10 b := fun b ↦ mul_pos (by norm_num)
    (add_pos (weights_tempSoftmax_pos _ _ _ _) (weights_tempSoftmax_pos _ _ _ _))
  have hq10_sum : ∑ b : Bool, q10 b = 1 := by
    have hf := (tempSoftmax 10 logits false).total_of_fintype
    have ht := (tempSoftmax 10 logits true).total_of_fintype
    rw [Fintype.sum_bool] at hf ht ⊢; dsimp [q10]; linarith
  have hkl1_nn : 0 ≤ discreteKLDiv (tempSoftmax 10 logits true).weights q10 :=
    discreteKLDiv_nonneg (tempSoftmax 10 logits true).weights_nonneg (fun b ↦ (hq10_pos b).le)
      (tempSoftmax 10 logits true).total_of_fintype hq10_sum fun b hb ↦ absurd hb (hq10_pos b).ne'
  have hkl0_lb : (81 : ℝ)⁻¹ ≤ discreteKLDiv (tempSoftmax 10 logits false).weights q10 := by
    refine le_trans ?_ (discreteKLDiv_ge_sq_sqrt_sub (tempSoftmax 10 logits false)
      (weights_tempSoftmax_pos 10 logits false) hq10_pos hq10_sum false)
    have hq10_f : q10 false = 52 / 303 := by dsimp [q10]; rw [hw10_f, hw10_t]; norm_num
    rw [hw10_f, hq10_f]
    have hsr1 : (5 / 9 : ℝ) ≤ Real.sqrt (3 : ℝ)⁻¹ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 9)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hsr2 : Real.sqrt (52 / 303 : ℝ) ≤ 4 / 9 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 9)]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt (3 : ℝ)⁻¹ - Real.sqrt (52 / 303 : ℝ) - 1 / 9)]
  have hcmi10_ge : (162 : ℝ)⁻¹ ≤ empCMI x y (tempSoftmax 10 logits) := by
    rw [hemp_formula]
    change (162 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * (discreteKLDiv (tempSoftmax 10 logits false).weights q10 +
      discreteKLDiv (tempSoftmax 10 logits true).weights q10)
    linarith
  linarith

end TemperatureRole

section MCMIAndFrozenCentroids

variable {𝒳 L : Type*} [Fintype L] {N : ℕ}

private def simplexOfWeights {q : L → ℝ} (hq₀ : ∀ i : L, 0 ≤ q i) (hq₁ : ∑ i : L, q i = 1) :
    StdSimplex ℝ L where
  weights := Finsupp.equivFunOnFinite.symm q
  nonneg i := by simpa using hq₀ i
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using hq₁

private lemma weights_simplexOfWeights {q : L → ℝ} (hq₀ : ∀ i : L, 0 ≤ q i)
    (hq₁ : ∑ i : L, q i = 1) :
    ⇑(simplexOfWeights hq₀ hq₁).weights = q := by
  ext i; simp [simplexOfWeights]

private lemma weights_simplexOfWeights_apply {q : L → ℝ} (hq₀ : ∀ i : L, 0 ≤ q i)
    (hq₁ : ∑ i : L, q i = 1) (i : L) :
    (simplexOfWeights hq₀ hq₁).weights i = q i := by
  simp [simplexOfWeights]

/-- Evaluating `mcmiFrozenObjective` at the classifier's own empirical class centroids recovers
`mcmiObjective` identically. -/
@[simp, grind =]
theorem mcmiFrozenObjective_self (lam : ℝ) (x : Fin N → 𝒳) (y : Fin N → L)
    (f : 𝒳 → StdSimplex ℝ L) :
    mcmiFrozenObjective lam x y (empClassCentroid x y f) f = mcmiObjective lam x y f := by
  rw [mcmiFrozenObjective_def, mcmiObjective_def, empCMI_def]

/-- Exact centroid-drift KL identity for frozen-centroid MCMI fine-tuning: under support
domination of `f` by `qFrozen`, the frozen objective equals the exact MCMI objective plus
$\frac{\lambda}{N} \sum_{c \in L} |\mathcal{D}_c| \, \mathrm{KL}(Q_{\mathrm{emp}}^c \Vert
Q_{\mathrm{frozen}}^c)$. -/
theorem mcmiFrozenObjective_eq_mcmiObjective_add_kl (lam : ℝ) (x : Fin N → 𝒳) (y : Fin N → L)
    (qFrozen : L → L → ℝ) (f : 𝒳 → StdSimplex ℝ L)
    (hsupp : ∀ (n : Fin N) (i : L), qFrozen (y n) i = 0 → (f (x n)).weights i = 0) :
    mcmiFrozenObjective lam x y qFrozen f = mcmiObjective lam x y f +
      lam * ((N : ℝ)⁻¹ * ∑ c : L, ((classSampleSet y c).card : ℝ) *
        discreteKLDiv (empClassCentroid x y f c) (qFrozen c)) := by
  rw [mcmiFrozenObjective_def, mcmiObjective_def, empCMI_def, add_assoc]; congr 1
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]; congr 2
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases (classSampleSet y c).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · set M : ℝ := ((classSampleSet y c).card : ℝ)
    have hM_ne : M ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
    simp_rw [discreteKLDiv_eq_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := classSampleSet y c), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set qEmp : ℝ := empClassCentroid x y f c i
    have hsum_f : ∑ j ∈ classSampleSet y c, (f (x j)).weights i = M * qEmp := by
      rw [show qEmp = M⁻¹ * ∑ j ∈ classSampleSet y c, (f (x j)).weights i from
        empClassCentroid_apply x y f c i, mul_inv_cancel_left₀ hM_ne]
    by_cases hqEmp : qEmp = 0
    · have hj0 : ∀ j ∈ classSampleSet y c, (f (x j)).weights i = 0 := fun j hj ↦
        weights_eq_zero_of_empClassCentroid_eq_zero hj hqEmp
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [hj0 j hj],
        Finset.sum_eq_zero fun j hj ↦ by simp [hj0 j hj], hqEmp]; ring
    · have hqFrz : qFrozen c i ≠ 0 := fun hz ↦ hqEmp <| by
        rw [show qEmp = M⁻¹ * ∑ j ∈ classSampleSet y c, (f (x j)).weights i from
          empClassCentroid_apply x y f c i]
        suffices ∑ j ∈ classSampleSet y c, (f (x j)).weights i = 0 by simp [this]
        exact Finset.sum_eq_zero fun j hj ↦ hsupp j i (by rwa [mem_classSampleSet_iff.1 hj])
      have hpoint : ∀ j ∈ classSampleSet y c,
          (f (x j)).weights i * Real.log ((f (x j)).weights i / qFrozen c i) =
            (f (x j)).weights i * Real.log ((f (x j)).weights i / qEmp) +
              (f (x j)).weights i * Real.log (qEmp / qFrozen c i) := fun j _ ↦ by
        by_cases hfj : (f (x j)).weights i = 0
        · simp [hfj]
        · rw [Real.log_div hfj hqFrz, Real.log_div hfj hqEmp, Real.log_div hqEmp hqFrz]; ring
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_f]; ring

/-- When `0 ≤ lam` and each `qFrozen c` is a probability distribution dominating
`(f (x n)).weights` on its class fiber, `mcmiObjective ≤ mcmiFrozenObjective`. -/
theorem mcmiObjective_le_mcmiFrozenObjective {lam : ℝ} (hlam : 0 ≤ lam) (x : Fin N → 𝒳)
    (y : Fin N → L) (qFrozen : L → L → ℝ) (f : 𝒳 → StdSimplex ℝ L)
    (hq₀ : ∀ c i : L, 0 ≤ qFrozen c i) (hq₁ : ∀ c : L, ∑ i : L, qFrozen c i = 1)
    (hsupp : ∀ (n : Fin N) (i : L), qFrozen (y n) i = 0 → (f (x n)).weights i = 0) :
    mcmiObjective lam x y f ≤ mcmiFrozenObjective lam x y qFrozen f := by
  rw [mcmiFrozenObjective_eq_mcmiObjective_add_kl lam x y qFrozen f hsupp]
  suffices 0 ≤ lam * ((N : ℝ)⁻¹ * ∑ c : L, ((classSampleSet y c).card : ℝ) *
      discreteKLDiv (empClassCentroid x y f c) (qFrozen c)) by linarith
  refine mul_nonneg hlam (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun c _ ↦ ?_))
  rcases (classSampleSet y c).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · refine mul_nonneg (Nat.cast_nonneg _) (discreteKLDiv_nonneg (fun i ↦ ?_) (hq₀ c) ?_ (hq₁ c)
      fun i hi ↦ ?_)
    · rw [← weights_empClassCentroidSimplex_apply x y f c hne i]
      exact (empClassCentroidSimplex x y f c hne).weights_nonneg i
    · simp_rw [← weights_empClassCentroidSimplex_apply x y f c hne]
      exact (empClassCentroidSimplex x y f c hne).total_of_fintype
    · rw [empClassCentroid_apply]
      suffices ∑ j ∈ classSampleSet y c, (f (x j)).weights i = 0 by simp [this]
      exact Finset.sum_eq_zero fun j hj ↦ hsupp j i (by rwa [mem_classSampleSet_iff.1 hj])

/-- Exact equality characterization for frozen-centroid MCMI fine-tuning: when `0 < lam` on a
nonempty dataset, `mcmiFrozenObjective` coincides with `mcmiObjective` if and only if the
classifier's empirical class centroids match `qFrozen` on every populated class fiber. -/
theorem mcmiFrozenObjective_eq_mcmiObjective_iff [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (x : Fin N → 𝒳) (y : Fin N → L) (qFrozen : L → L → ℝ) (f : 𝒳 → StdSimplex ℝ L)
    (hq₀ : ∀ c i : L, 0 ≤ qFrozen c i) (hq₁ : ∀ c : L, ∑ i : L, qFrozen c i = 1)
    (hsupp : ∀ (n : Fin N) (i : L), qFrozen (y n) i = 0 → (f (x n)).weights i = 0) :
    mcmiFrozenObjective lam x y qFrozen f = mcmiObjective lam x y f ↔
      ∀ c : L, (classSampleSet y c).Nonempty → empClassCentroid x y f c = qFrozen c := by
  rw [mcmiFrozenObjective_eq_mcmiObjective_add_kl lam x y qFrozen f hsupp]
  have hN_inv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hsupp_cent : ∀ {c : L} (hne : (classSampleSet y c).Nonempty) (i : L),
      (simplexOfWeights (hq₀ c) (hq₁ c)).weights i = 0 →
        (empClassCentroidSimplex x y f c hne).weights i = 0 := fun {c} hne i hi ↦ by
    rw [weights_simplexOfWeights_apply] at hi
    rw [weights_empClassCentroidSimplex_apply, empClassCentroid_apply]
    suffices ∑ j ∈ classSampleSet y c, (f (x j)).weights i = 0 by simp [this]
    exact Finset.sum_eq_zero fun j hj ↦ hsupp j i (by rwa [mem_classSampleSet_iff.1 hj])
  have hterm_nn : ∀ c : L, 0 ≤ ((classSampleSet y c).card : ℝ) *
      discreteKLDiv (empClassCentroid x y f c) (qFrozen c) := fun c ↦ by
    rcases (classSampleSet y c).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · rw [← weights_empClassCentroidSimplex x y f c hne,
        ← weights_simplexOfWeights (hq₀ c) (hq₁ c), ← simplexKLDiv_def]
      exact mul_nonneg (Nat.cast_nonneg _) (simplexKLDiv_nonneg (hsupp_cent hne))
  constructor
  · intro heq c hne
    have hmul0 : lam * ((N : ℝ)⁻¹ * ∑ k : L, ((classSampleSet y k).card : ℝ) *
        discreteKLDiv (empClassCentroid x y f k) (qFrozen k)) = 0 := by linarith
    have hsum0 : (∑ k : L, ((classSampleSet y k).card : ℝ) *
        discreteKLDiv (empClassCentroid x y f k) (qFrozen k)) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 hmul0).resolve_left hlam.ne')).resolve_left hN_inv
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).1 hsum0 c
      (Finset.mem_univ c)
    have hcard_ne : ((classSampleSet y c).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 hne.card_pos.ne'
    have hkl0 : discreteKLDiv (empClassCentroid x y f c) (qFrozen c) = 0 :=
      (mul_eq_zero.1 hc0).resolve_left hcard_ne
    rw [← weights_empClassCentroidSimplex x y f c hne,
      ← weights_simplexOfWeights (hq₀ c) (hq₁ c), ← simplexKLDiv_def] at hkl0
    have hsim := (simplexKLDiv_eq_zero_iff (hsupp_cent hne)).1 hkl0
    rw [← weights_empClassCentroidSimplex x y f c hne, hsim,
      weights_simplexOfWeights (hq₀ c) (hq₁ c)]
  · intro hmatch
    suffices (∑ c : L, ((classSampleSet y c).card : ℝ) *
        discreteKLDiv (empClassCentroid x y f c) (qFrozen c)) = 0 by
      rw [this, mul_zero, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rcases (classSampleSet y c).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · rw [hmatch c hne, discreteKLDiv_self, mul_zero]

/-- Frozen-centroid fine-tuning initialized from any `tempSoftmax` pre-trained teacher satisfies
`mcmiObjective ≤ mcmiFrozenObjective` unconditionally for every classifier `f` when `0 ≤ lam`. -/
theorem mcmiObjective_le_mcmiFrozenObjective_tempSoftmax [Nonempty L] {lam : ℝ} (hlam : 0 ≤ lam)
    (x : Fin N → 𝒳) (y : Fin N → L) (T₀ : ℝ) (logits₀ : 𝒳 → L → ℝ) (f : 𝒳 → StdSimplex ℝ L) :
    mcmiObjective lam x y f ≤
      mcmiFrozenObjective lam x y (empClassCentroid x y (tempSoftmax T₀ logits₀)) f := by
  classical
  let c₀ : L := Classical.arbitrary L
  let qRef : L → L → ℝ := fun c i ↦
    if (classSampleSet y c).Nonempty then empClassCentroid x y (tempSoftmax T₀ logits₀) c i
    else (StdSimplex.single (R := ℝ) c₀).weights i
  have hpos_cent : ∀ {c : L}, (classSampleSet y c).Nonempty → ∀ i : L,
      0 < empClassCentroid x y (tempSoftmax T₀ logits₀) c i := fun hne i ↦ by
    rw [empClassCentroid_apply]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hne.card_pos))
      (Finset.sum_pos (fun j _ ↦ weights_tempSoftmax_pos T₀ logits₀ (x j) i) hne)
  have heq_frozen : mcmiFrozenObjective lam x y (empClassCentroid x y (tempSoftmax T₀ logits₀)) f =
      mcmiFrozenObjective lam x y qRef f := by
    rw [mcmiFrozenObjective_def, mcmiFrozenObjective_def]; congr 3
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases (classSampleSet y c).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      have hq : empClassCentroid x y (tempSoftmax T₀ logits₀) c = qRef c := by
        ext i; simp [qRef, hne]
      rw [hq]
  rw [heq_frozen]
  refine mcmiObjective_le_mcmiFrozenObjective hlam x y qRef f (fun c i ↦ ?_) (fun c ↦ ?_)
    fun n i h0 ↦ ?_
  · dsimp [qRef]; split_ifs with hne
    · exact (hpos_cent hne i).le
    · exact (StdSimplex.single (R := ℝ) c₀).weights_nonneg i
  · dsimp [qRef]; split_ifs with hne
    · simp_rw [← weights_empClassCentroidSimplex_apply x y (tempSoftmax T₀ logits₀) c hne]
      exact (empClassCentroidSimplex x y (tempSoftmax T₀ logits₀) c hne).total_of_fintype
    · exact (StdSimplex.single (R := ℝ) c₀).total_of_fintype
  · have hne : (classSampleSet y (y n)).Nonempty := ⟨n, mem_classSampleSet_iff.2 rfl⟩
    dsimp [qRef] at h0; split_ifs at h0; exact absurd h0 (hpos_cent hne i).ne'

end MCMIAndFrozenCentroids

end Papers.arxiv_2401_08732

end
