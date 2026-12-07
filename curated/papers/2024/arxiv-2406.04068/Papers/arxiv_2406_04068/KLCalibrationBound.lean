module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2406_04068.ConfidenceCalibration

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Kullback–Leibler Confidence Calibration Bound (`klbound`, Section 4.1 / Appendix B)

This module formalizes **Corollary `klbound`** from Section 4.1 (`sec:confcal`) and Appendix B
(`sec:confcalproofs`) of Chidambaram and Ge (2024) (`arXiv:2406.04068v1`):

1. `klPotential` and `binaryEntropyPotential`: the KL Bregman potential $\sum_i x_i \log x_i$
   and logistic / negative binary entropy potential $p \log p + (1 - p) \log(1 - p)$, with exact
   interior Bregman divergence evaluations (`bregmanDivergence_klPotential_eq`,
   `bregmanDivergence_binaryEntropyPotential_eq`).
2. `bregmanDivergence_binaryEntropyPotential_le_klPotential`: pointwise data-processing bound
   via `InformationTheory.binaryKL_measureReal_le_klDiv`.
3. `klbound_ennreal`: boundary-free extended-nonnegative (`klDiv` / `binaryKL`) form via
   `klDiv_map_le` and `TauCeti.klDiv_compProd_right`, requiring no interior positivity or
   integrability hypotheses.
4. `klbound_interior` and `klbound_bounded_interior`: interior `C¹` Bregman divergence forms
   via `confbreglb`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section KLBound

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Multi-class KL Bregman potential $\phi(x) = \sum_{i = 1}^k x_i \log x_i$. -/
@[expose] noncomputable def klPotential {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin k, x i * Real.log (x i)

/-- Binary logistic / negative binary entropy potential
$\varphi(p) = p \log p + (1 - p) \log(1 - p)$. -/
@[expose] noncomputable def binaryEntropyPotential (p : ℝ) : ℝ :=
  p * Real.log p + (1 - p) * Real.log (1 - p)

lemma klPotential_def {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    klPotential x = ∑ i : Fin k, x i * Real.log (x i) :=
  rfl

lemma binaryEntropyPotential_def (p : ℝ) :
    binaryEntropyPotential p = p * Real.log p + (1 - p) * Real.log (1 - p) :=
  rfl

lemma continuousOn_klPotential (k : ℕ) : ContinuousOn (klPotential (k := k)) (simplexSet k) := by
  have hcont : Continuous (klPotential (k := k)) := by
    have hsum : ∀ s : Finset (Fin k),
        Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ i ∈ s, x i * Real.log (x i)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simpa using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin k) ↦ (0 : ℝ)))
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (Real.continuous_mul_log.comp (EuclideanSpace.proj i).continuous).add ih
    exact hsum Finset.univ
  exact hcont.continuousOn

lemma continuousOn_binaryEntropyPotential :
    ContinuousOn binaryEntropyPotential (Set.Icc (0 : ℝ) 1) :=
  ((Real.continuous_mul_log).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).continuousOn

lemma convexOn_binaryEntropyPotential :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropyPotential := by
  have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p : ℝ ↦ p * Real.log p) :=
    Real.convexOn_mul_log.subset (fun _ hx ↦ hx.1) (convex_Icc 0 1)
  have h2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p : ℝ ↦ (1 - p) * Real.log (1 - p)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hy' : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      linarith
    dsimp only
    rw [hlin]
    exact Real.convexOn_mul_log.2 hx' hy' ha hb hab
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1s := h1.2 hx hy ha hb hab
  have h2s := h2.2 hx hy ha hb hab
  simp only [binaryEntropyPotential_def, smul_eq_mul] at *
  linarith

lemma hasFDerivAt_klPotential {k : ℕ} {y : EuclideanSpace ℝ (Fin k)} (hy : ∀ i, 0 < y i) :
    HasFDerivAt klPotential
      (∑ i : Fin k, (Real.log (y i) + 1) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)) y := by
  change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin k, x i * Real.log (x i)) _ y
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hderiv : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (y i) + 1) (y i) :=
    Real.hasDerivAt_mul_log (hy i).ne'
  have hproj : HasFDerivAt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) y :=
    ContinuousLinearMap.hasFDerivAt _
  refine ((hderiv.hasFDerivAt.comp y hproj).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp)).congr_fderiv ?_
  ext v
  simp [PiLp.proj_apply, smul_eq_mul, mul_comm]

lemma bregmanDivergence_klPotential_eq {k : ℕ} {x y : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ simplexSet k) (hy_mem : y ∈ simplexSet k) (hy : ∀ i, 0 < y i) :
    bregmanDivergence klPotential x y = ∑ i : Fin k, x i * Real.log (x i / y i) := by
  have hf := (hasFDerivAt_klPotential hy).fderiv
  rw [bregmanDivergence_def, hf, sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, PiLp.sub_apply,
    smul_eq_mul, klPotential_def]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hsum_x : ∑ i : Fin k, x i = 1 := (mem_simplexSet_iff.mp hx).sum_eq_one
  have hsum_y : ∑ i : Fin k, y i = 1 := (mem_simplexSet_iff.mp hy_mem).sum_eq_one
  have hterm : ∑ i : Fin k, (x i * Real.log (x i) - y i * Real.log (y i) -
      (Real.log (y i) + 1) * (x i - y i)) =
      ∑ i : Fin k, (x i * Real.log (x i / y i) - x i + y i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le ((mem_simplexSet_iff.mp hx).nonneg i) with hxi0 | hxi_pos
    · rw [← hxi0]
      simp
      ring
    · rw [Real.log_div hxi_pos.ne' (hy i).ne']
      ring
  rw [hterm]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum_x, hsum_y]
  ring

lemma hasDerivAt_binaryEntropyPotential {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt binaryEntropyPotential (Real.log q - Real.log (1 - q)) q := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log q + 1) q :=
    Real.hasDerivAt_mul_log hq0.ne'
  have h1_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) q := by
    simpa using (hasDerivAt_id q).const_sub (1 : ℝ)
  have h2_outer : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (1 - q) + 1) (1 - q) :=
    Real.hasDerivAt_mul_log (sub_pos.mpr hq1).ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((Real.log (1 - q) + 1) * (-1)) q :=
    h2_outer.comp q h1_sub
  convert h1.add h2 using 1
  · ext t
    simp [binaryEntropyPotential]
  · ring

lemma bregmanDivergence_binaryEntropyPotential_eq {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    bregmanDivergence binaryEntropyPotential p q = binaryKLDiv p q := by
  rw [bregmanDivergence_real_eq, (hasDerivAt_binaryEntropyPotential hq0 hq1).deriv,
    binaryEntropyPotential_def, binaryEntropyPotential_def, binaryKLDiv_def]
  have hterm1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
    by_cases hp : p = 0
    · simp [hp]
    · rw [Real.log_div hp hq0.ne']
      ring
  have hterm2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    by_cases hp1 : 1 - p = 0
    · simp [hp1]
    · rw [Real.log_div hp1 (sub_pos.mpr hq1).ne']
      ring
  rw [hterm1, hterm2]
  ring

private lemma simplex_coord_lt_one {k : ℕ} (hk : 2 ≤ k)
    {y : EuclideanSpace ℝ (Fin k)} (hy_mem : y ∈ simplexSet k) (hy : ∀ j, 0 < y j) (i : Fin k) :
    y i < 1 := by
  obtain ⟨j, hjne⟩ : ∃ j : Fin k, j ≠ i := by
    rcases ne_or_eq i ⟨0, by omega⟩ with hne | rfl
    · exact ⟨⟨0, by omega⟩, hne.symm⟩
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have := congrArg Fin.val h
      simp at this
  have hsum_ge : y i + y j ≤ ∑ m : Fin k, y m := by
    rw [← Finset.add_sum_erase Finset.univ (fun m ↦ y m) (Finset.mem_univ i)]
    refine add_le_add le_rfl ?_
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩
    exact Finset.single_le_sum (fun m _ ↦ ((mem_simplexSet_iff.mp hy_mem).nonneg m)) hj_mem
  rw [(mem_simplexSet_iff.mp hy_mem).sum_eq_one] at hsum_ge
  linarith [hy j]

/-- Pointwise domination between KL divergence and binary KL / logistic loss via data processing
(`binaryKL_measureReal_le_klDiv`). -/
theorem bregmanDivergence_binaryEntropyPotential_le_klPotential {k : ℕ} (hk : 2 ≤ k)
    {x y : EuclideanSpace ℝ (Fin k)} (hx : x ∈ simplexSet k) (hy_mem : y ∈ simplexSet k)
    (hy : ∀ j, 0 < y j) (i : Fin k) :
    bregmanDivergence binaryEntropyPotential (x i) (y i) ≤ bregmanDivergence klPotential x y := by
  have hyi_pos : 0 < y i := hy i
  have hyi_lt : y i < 1 := simplex_coord_lt_one hk hy_mem hy i
  have hxi_mem : x i ∈ Set.Icc (0 : ℝ) 1 := (mem_simplexSet_iff.mp hx).mem_Icc i
  have hyi_mem : y i ∈ Set.Icc (0 : ℝ) 1 := (mem_simplexSet_iff.mp hy_mem).mem_Icc i
  let P : Measure (Fin k) := (mem_simplexSet_iff.mp hx).toPMF.toMeasure
  let Q : Measure (Fin k) := (mem_simplexSet_iff.mp hy_mem).toPMF.toMeasure
  have hP_prob : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hQ_prob : IsProbabilityMeasure Q := PMF.toMeasure.isProbabilityMeasure _
  have hP_real : ∀ j : Fin k, P.real {j} = x j := fun j ↦ by
    change ((mem_simplexSet_iff.mp hx).toPMF.toMeasure).real {j} = x j
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j)]
    exact (mem_simplexSet_iff.mp hx).toReal_toPMF_apply j
  have hQ_real : ∀ j : Fin k, Q.real {j} = y j := fun j ↦ by
    change ((mem_simplexSet_iff.mp hy_mem).toPMF.toMeasure).real {j} = y j
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j)]
    exact (mem_simplexSet_iff.mp hy_mem).toReal_toPMF_apply j
  have hQ_ne : ∀ j : Fin k, Q {j} ≠ 0 := fun j h0 ↦ by
    have hj := hQ_real j
    rw [Measure.real_def, h0, ENNReal.toReal_zero] at hj
    linarith [hy j]
  have hkl : klDiv P Q = ENNReal.ofReal (bregmanDivergence klPotential x y) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    simp_rw [hP_real, hQ_real]
    rw [bregmanDivergence_klPotential_eq hx hy_mem hy]
  have hbin : binaryKL ⟨x i, hxi_mem⟩ ⟨y i, hyi_mem⟩ =
      ENNReal.ofReal (bregmanDivergence binaryEntropyPotential (x i) (y i)) := by
    rw [binaryKL_of_pos_of_lt_one ⟨x i, hxi_mem⟩ hyi_pos hyi_lt,
      bregmanDivergence_binaryEntropyPotential_eq hyi_pos hyi_lt, binaryKLDiv_def]
  have hdpi := binaryKL_measureReal_le_klDiv P Q (measurableSet_singleton i)
  have hP_sub : (⟨P.real {i}, by simp⟩ : unitInterval) = ⟨x i, hxi_mem⟩ :=
    Subtype.ext (hP_real i)
  have hQ_sub : (⟨Q.real {i}, by simp⟩ : unitInterval) = ⟨y i, hyi_mem⟩ :=
    Subtype.ext (hQ_real i)
  rw [hP_sub, hQ_sub, hbin, hkl] at hdpi
  have hbreg_nn : 0 ≤ bregmanDivergence klPotential x y := by
    rw [bregmanDivergence_klPotential_eq hx hy_mem hy]
    have heq_kl : ∑ j : Fin k, x j * Real.log (x j / y j) =
        ∑ j : Fin k, y j * klFun (x j / y j) := by
      have hsub : ∀ j : Fin k, y j * klFun (x j / y j) =
          x j * Real.log (x j / y j) - x j + y j := fun j ↦ by
        rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (hy j).ne']
        ring
      simp_rw [hsub, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        (mem_simplexSet_iff.mp hx).sum_eq_one, (mem_simplexSet_iff.mp hy_mem).sum_eq_one]
      ring
    rw [heq_kl]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hy j).le (klFun_nonneg (div_nonneg ((mem_simplexSet_iff.mp hx).nonneg j)
        (hy j).le))
  exact (ENNReal.ofReal_le_ofReal_iff hbreg_nn).mp hdpi

/-- Categorical measure on `Fin k` associated with a point `v ∈ simplexSet k` (and `dirac 0` off
the simplex). -/
noncomputable def simplexPredMeasure {k : ℕ} [NeZero k]
    (v : EuclideanSpace ℝ (Fin k)) : Measure (Fin k) :=
  let _ := Classical.propDecidable
  if hv : v ∈ simplexSet k then (mem_simplexSet_iff.mp hv).toPMF.toMeasure else Measure.dirac 0

lemma measurable_simplexPredMeasure {k : ℕ} [NeZero k] :
    Measurable (simplexPredMeasure (k := k)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum : (fun v : EuclideanSpace ℝ (Fin k) ↦ simplexPredMeasure v s) =
      fun v ↦ if v ∈ simplexSet k then
        ∑ i ∈ Finset.univ.filter (· ∈ s), ENNReal.ofReal (v i)
      else
        if (0 : Fin k) ∈ s then 1 else 0 := by
    ext v
    by_cases hv : v ∈ simplexSet k
    · change (if hv' : v ∈ simplexSet k then
          (mem_simplexSet_iff.mp hv').toPMF.toMeasure else Measure.dirac 0) s = _
      simp only [hv, ↓reduceDIte, ↓reduceIte, PMF.toMeasure_apply_fintype, Set.indicator_apply]
      rw [← Finset.sum_filter (p := fun i : Fin k ↦ i ∈ s)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        (mem_simplexSet_iff.mp hv).toReal_toPMF_apply i]
    · change (if hv' : v ∈ simplexSet k then
          (mem_simplexSet_iff.mp hv').toPMF.toMeasure else Measure.dirac 0) s = _
      simp only [hv, ↓reduceDIte, ↓reduceIte, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      split_ifs with h0 <;> simp [h0]
  rw [hsum]
  refine Measurable.ite (measurableSet_simplexSet k) ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ENNReal.measurable_ofReal.comp (EuclideanSpace.proj i).continuous.measurable

/-- Markov kernel `EuclideanSpace ℝ (Fin k) ⇝ Fin k` sending each simplex vector `v` to its
categorical probability measure. -/
noncomputable def simplexPredKernel {k : ℕ} [NeZero k] :
    Kernel (EuclideanSpace ℝ (Fin k)) (Fin k) :=
  ⟨simplexPredMeasure, measurable_simplexPredMeasure⟩

scoped instance instIsMarkovKernel_simplexPredKernel {k : ℕ} [NeZero k] :
    IsMarkovKernel (simplexPredKernel (k := k)) := by
  classical
  refine ⟨fun v ↦ ?_⟩
  change IsProbabilityMeasure (simplexPredMeasure v)
  by_cases hv : v ∈ simplexSet k
  · change IsProbabilityMeasure (if hv' : v ∈ simplexSet k then
      (mem_simplexSet_iff.mp hv').toPMF.toMeasure else Measure.dirac 0)
    simp only [hv, ↓reduceDIte]
    exact PMF.toMeasure.isProbabilityMeasure _
  · change IsProbabilityMeasure (if hv' : v ∈ simplexSet k then
      (mem_simplexSet_iff.mp hv').toPMF.toMeasure else Measure.dirac 0)
    simp only [hv, ↓reduceDIte]
    infer_instance

lemma simplexPredKernel_apply_singleton {k : ℕ} [NeZero k]
    {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ simplexSet k) (i : Fin k) :
    simplexPredKernel v {i} = ENNReal.ofReal (v i) := by
  classical
  change (if hv' : v ∈ simplexSet k then
    (mem_simplexSet_iff.mp hv').toPMF.toMeasure else Measure.dirac 0) {i} = ENNReal.ofReal (v i)
  simp only [hv, ↓reduceDIte]
  let P := (mem_simplexSet_iff.mp hv).toPMF
  rw [PMF.toMeasure_apply_singleton P i (measurableSet_singleton i),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top P i),
    (mem_simplexSet_iff.mp hv).toReal_toPMF_apply i]

private lemma measurable_condDistrib_singleton
    {k : ℕ} (κ : Kernel (EuclideanSpace ℝ (Fin k)) (Fin k))
    (c : EuclideanSpace ℝ (Fin k) → Fin k) (hc : Measurable c) :
    Measurable (fun v : EuclideanSpace ℝ (Fin k) ↦ κ v {c v}) := by
  have heq : (fun v ↦ κ v {c v}) =
      fun v ↦ ∑ i : Fin k, if c v = i then κ v {i} else 0 := by
    ext v
    rw [Finset.sum_eq_single (c v)]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_eq_fun hc measurable_const
  · exact Kernel.measurable_coe κ (measurableSet_singleton i)

/-- Boundary-free extended-nonnegative (`ℝ≥0∞`) **Corollary `klbound`**: via Markov kernel data
processing (`klDiv_map_le`) and conditional chain rule (`TauCeti.klDiv_compProd_right`), the
conditional binary KL between conditional accuracy and predicted confidence `h(g(X))` is bounded
almost surely by the conditional expectation given `h(g(X))` of the full KL divergence from
`P(Y | g(X))` to `g(X)`—without interior positivity or integrability restrictions. -/
theorem klbound_ennreal (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k) :
    ∀ᵐ p ∂(μ.map fun ω ↦ h (g (X ω))),
      ∃ (hp : p ∈ Set.Icc (0 : ℝ) 1),
        binaryKL
            ⟨(condDistrib (fun ω ↦ decide (Y ω = c (g (X ω))))
              (fun ω ↦ h (g (X ω))) μ p).real {true}, by simp⟩
            ⟨p, hp⟩ ≤
          ∫⁻ v, klDiv (condDistrib Y (fun ω ↦ g (X ω)) μ v) (simplexPredKernel v)
            ∂(condDistrib (fun ω ↦ g (X ω)) (fun ω ↦ h (g (X ω))) μ p) := by
  let V : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ g (X ω)
  let H : Ω → ℝ := fun ω ↦ h (g (X ω))
  let B : Ω → Bool := fun ω ↦ decide (Y ω = c (V ω))
  have hV : Measurable V := hg.comp hX
  have hH : Measurable H := hh.comp hV
  have hB : Measurable B := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · convert (measurableSet_eq_fun hY (hc.comp hV)).compl using 1
      ext ω; simp [B]
    · convert measurableSet_eq_fun hY (hc.comp hV) using 1
      ext ω; simp [B]
  let κ_true : Kernel (EuclideanSpace ℝ (Fin k)) (Fin k) := condDistrib Y V μ
  let μ_VH : Kernel ℝ (EuclideanSpace ℝ (Fin k)) := condDistrib V H μ
  have hV_mem_ae : ∀ᵐ p ∂(μ.map H), ∀ᵐ v ∂(μ_VH p), v ∈ simplexSet k := by
    have hprod : ∀ᵐ q ∂(μ.map (fun ω ↦ (H ω, V ω))), q.2 ∈ simplexSet k :=
      (ae_map_iff (hH.prodMk hV).aemeasurable
        ((measurableSet_simplexSet k).preimage measurable_snd)).mpr hg_mem
    have hcp := compProd_map_condDistrib (μ := μ) hH.aemeasurable hV.aemeasurable
    rw [← hcp] at hprod
    exact Measure.ae_ae_of_ae_compProd hprod
  have hVH_eq_ae : ∀ᵐ p ∂(μ.map H), ∀ᵐ v ∂(μ_VH p), h v = p := by
    have hset : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin k) | h q.2 = q.1} :=
      measurableSet_eq_fun (hh.comp measurable_snd) measurable_fst
    have hprod : ∀ᵐ q ∂(μ.map (fun ω ↦ (H ω, V ω))), h q.2 = q.1 :=
      (ae_map_iff (hH.prodMk hV).aemeasurable hset).mpr (ae_of_all _ fun _ ↦ rfl)
    have hcp := compProd_map_condDistrib (μ := μ) hH.aemeasurable hV.aemeasurable
    rw [← hcp] at hprod
    exact Measure.ae_ae_of_ae_compProd hprod
  have hp_mem_ae : ∀ᵐ p ∂(μ.map H), p ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hH.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hg_mem] with ω hω
    rw [show H ω = (V ω) (c (V ω)) from hh_eq _ hω]
    exact (mem_simplexSet_iff.mp hω).mem_Icc (c (V ω))
  let Φ : EuclideanSpace ℝ (Fin k) × Fin k → Bool := fun q ↦ decide (q.2 = c q.1)
  have hΦ : Measurable Φ := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · convert (measurableSet_eq_fun measurable_snd (hc.comp measurable_fst)).compl using 1
      ext q; simp [Φ]
    · convert measurableSet_eq_fun measurable_snd (hc.comp measurable_fst) using 1
      ext q; simp [Φ]
  have hf1_meas : Measurable (fun p : ℝ ↦ (condDistrib B H μ p) {true}) :=
    Kernel.measurable_coe _ (measurableSet_singleton true)
  have hf2_meas : Measurable (fun p : ℝ ↦ ∫⁻ v, κ_true v {c v} ∂(μ_VH p)) :=
    (measurable_condDistrib_singleton κ_true c hc).lintegral_kernel
  have hacc_eq : (fun p : ℝ ↦ (condDistrib B H μ p) {true}) =ᵐ[μ.map H]
      fun p ↦ ∫⁻ v, κ_true v {c v} ∂(μ_VH p) := by
    have : IsProbabilityMeasure (μ.map H) :=
      (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance
    have hV_prob : IsProbabilityMeasure (μ.map V) :=
      (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1_meas hf2_meas fun A hA _ ↦ ?_
    have hLHS : ∫⁻ p in A, (condDistrib B H μ p) {true} ∂(μ.map H) =
        μ {ω | H ω ∈ A ∧ B ω = true} := by
      rw [← Measure.compProd_apply_prod hA (measurableSet_singleton true),
        compProd_map_condDistrib (μ := μ) hH.aemeasurable hB.aemeasurable,
        Measure.map_apply (hH.prodMk hB) (hA.prod (measurableSet_singleton true))]
      rfl
    have hRHS : ∫⁻ p in A, (∫⁻ v, κ_true v {c v} ∂(μ_VH p)) ∂(μ.map H) =
        μ {ω | H ω ∈ A ∧ B ω = true} := by
      classical
      let F : ℝ × EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
        fun q ↦ if q.1 ∈ A then κ_true q.2 {c q.2} else 0
      have hF_meas : Measurable F := by
        refine Measurable.ite (measurable_fst hA) ?_ measurable_const
        exact (measurable_condDistrib_singleton κ_true c hc).comp measurable_snd
      have h_ind : ∀ p : ℝ, A.indicator (fun p' ↦ ∫⁻ v, κ_true v {c v} ∂(μ_VH p')) p =
          ∫⁻ v, F (p, v) ∂(μ_VH p) := fun p ↦ by
        by_cases hp : p ∈ A <;> simp [F, hp]
      rw [← lintegral_indicator hA]
      simp_rw [h_ind]
      rw [← Measure.lintegral_compProd hF_meas,
        compProd_map_condDistrib (μ := μ) hH.aemeasurable hV.aemeasurable,
        lintegral_map hF_meas (hH.prodMk hV)]
      have hF_comp : (fun ω ↦ F (H ω, V ω)) =
          fun ω ↦ (fun v ↦ if h v ∈ A then κ_true v {c v} else 0) (V ω) := rfl
      have h_ind_meas : Measurable (fun v ↦ if h v ∈ A then κ_true v {c v} else 0) :=
        Measurable.ite (hh hA) (measurable_condDistrib_singleton κ_true c hc) measurable_const
      rw [hF_comp, ← lintegral_map h_ind_meas hV]
      let S : Set (EuclideanSpace ℝ (Fin k) × Fin k) := {q | h q.1 ∈ A ∧ q.2 = c q.1}
      have hS_meas : MeasurableSet S :=
        (hh hA).preimage measurable_fst |>.inter
          (measurableSet_eq_fun measurable_snd (hc.comp measurable_fst))
      have hsect : ∀ v : EuclideanSpace ℝ (Fin k),
          κ_true v (Prod.mk v ⁻¹' S) = if h v ∈ A then κ_true v {c v} else 0 := fun v ↦ by
        by_cases hv : h v ∈ A
        · simp only [hv, ↓reduceIte]
          congr 1
          ext y
          simp [S, hv]
        · simp only [hv, ↓reduceIte]
          have hpre : Prod.mk v ⁻¹' S = ∅ := by
            ext y
            simp [S, hv]
          rw [hpre, measure_empty]
      simp_rw [← hsect]
      rw [← Measure.compProd_apply hS_meas,
        compProd_map_condDistrib (μ := μ) hV.aemeasurable hY.aemeasurable,
        Measure.map_apply (hV.prodMk hY) hS_meas]
      congr 1
      ext ω
      simp [S, H, B, V]
    exact hLHS.trans hRHS.symm
  filter_upwards [hp_mem_ae, hV_mem_ae, hVH_eq_ae, hacc_eq] with p hp hVp hVHp haccp
  refine ⟨hp, ?_⟩
  let P_joint : Measure (EuclideanSpace ℝ (Fin k) × Fin k) := μ_VH p ⊗ₘ κ_true
  let Q_joint : Measure (EuclideanSpace ℝ (Fin k) × Fin k) := μ_VH p ⊗ₘ simplexPredKernel
  have hP_prob : IsProbabilityMeasure P_joint := inferInstance
  have hQ_prob : IsProbabilityMeasure Q_joint := inferInstance
  have hP_map : P_joint.map Φ =
      bernoulliMeasure true false
        ⟨(condDistrib B H μ p).real {true}, by simp⟩ := by
    have hP_bool : IsProbabilityMeasure (P_joint.map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr hP_prob
    have htrue : (P_joint.map Φ) {true} =
        ENNReal.ofReal ((condDistrib B H μ p).real {true}) := by
      rw [Measure.map_apply hΦ (measurableSet_singleton true)]
      have hpre_meas : MeasurableSet (Φ ⁻¹' {true}) := hΦ (measurableSet_singleton true)
      rw [Measure.compProd_apply hpre_meas]
      have hsec : ∀ v, κ_true v (Prod.mk v ⁻¹' (Φ ⁻¹' {true})) = κ_true v {c v} := fun v ↦ by
        congr 1
        ext y
        simp [Φ]
      simp_rw [hsec, ← haccp, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hfalse : (P_joint.map Φ) {false} =
        ENNReal.ofReal (1 - (condDistrib B H μ p).real {true}) := by
      have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [hcompl, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
        measure_univ, htrue, ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one]
    ext s _
    have hs_sub : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · right; right; right; ext b; cases b <;> simp [ht, hf]
      · right; left; ext b; cases b <;> simp [ht, hf]
      · right; right; left; ext b; cases b <;> simp [ht, hf]
      · left; ext b; cases b <;> simp [ht, hf]
    rcases hs_sub with rfl | rfl | rfl | rfl
    · simp
    · rw [htrue, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        rfl (by simp)]
      simp only [ENNReal.ofReal]
      congr 1
      ext
      simp [measureReal_nonneg]
    · rw [hfalse, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by simp) rfl]
      simp only [ENNReal.ofReal]
      congr 1
      ext
      simp
    · rw [measure_univ, measure_univ]
  have hQ_map : Q_joint.map Φ = bernoulliMeasure true false ⟨p, hp⟩ := by
    have hQ_bool : IsProbabilityMeasure (Q_joint.map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr hQ_prob
    have htrue : (Q_joint.map Φ) {true} = ENNReal.ofReal p := by
      rw [Measure.map_apply hΦ (measurableSet_singleton true)]
      have hpre_meas : MeasurableSet (Φ ⁻¹' {true}) := hΦ (measurableSet_singleton true)
      rw [Measure.compProd_apply hpre_meas]
      have hsec : ∀ v, simplexPredKernel v (Prod.mk v ⁻¹' (Φ ⁻¹' {true})) =
          simplexPredKernel v {c v} := fun v ↦ by
        congr 1
        ext y
        simp [Φ]
      simp_rw [hsec]
      have hae_val : (fun v ↦ simplexPredKernel v {c v}) =ᵐ[μ_VH p]
          fun _ ↦ ENNReal.ofReal p := by
        filter_upwards [hVp, hVHp] with v hv hv_eq
        rw [simplexPredKernel_apply_singleton hv (c v), ← hh_eq v hv, hv_eq]
      rw [lintegral_congr_ae hae_val, lintegral_const, measure_univ, mul_one]
    have hfalse : (Q_joint.map Φ) {false} = ENNReal.ofReal (1 - p) := by
      have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [hcompl, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
        measure_univ, htrue, ENNReal.ofReal_sub _ hp.1, ENNReal.ofReal_one]
    ext s _
    have hs_sub : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · right; right; right; ext b; cases b <;> simp [ht, hf]
      · right; left; ext b; cases b <;> simp [ht, hf]
      · right; right; left; ext b; cases b <;> simp [ht, hf]
      · left; ext b; cases b <;> simp [ht, hf]
    rcases hs_sub with rfl | rfl | rfl | rfl
    · simp
    · rw [htrue, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        rfl (by simp)]
      simp only [ENNReal.ofReal]
      congr 1
      ext
      simp [hp.1]
    · rw [hfalse, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by simp) rfl]
      simp only [ENNReal.ofReal]
      congr 1
      ext
      simp [hp.2]
    · rw [measure_univ, measure_univ]
  calc binaryKL ⟨(condDistrib B H μ p).real {true}, by simp⟩ ⟨p, hp⟩
      = klDiv (P_joint.map Φ) (Q_joint.map Φ) := by
        rw [binaryKL_def, hP_map, hQ_map]
    _ ≤ klDiv P_joint Q_joint := klDiv_map_le P_joint Q_joint hΦ
    _ = ∫⁻ v, klDiv (κ_true v) (simplexPredKernel v) ∂(μ_VH p) :=
        TauCeti.klDiv_compProd_right

private lemma integrable_bregman_klPotential_condExp
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X) {k : ℕ} [NeZero k]
    (Y : Ω → Fin k) {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hg_pos : ∀ᵐ ω ∂μ, ∀ i, 0 < g (X ω) i)
    (hsum_log_int : Integrable (fun ω ↦ ∑ i : Fin k, |Real.log (g (X ω) i)|) μ) :
    Integrable (fun ω ↦
      bregmanDivergence klPotential (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω) (g (X ω))) μ := by
  let fG : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ g (X ω)
  have hfG : Measurable fG := hg.comp hX
  let PVec : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ condProbVec μ X Y (X ω)
  have hPVec_int : Integrable PVec μ := integrable_condProbVec μ X Y hX.aemeasurable
  have hPVec_mem : ∀ᵐ ω ∂μ, PVec ω ∈ simplexSet k :=
    ae_of_all _ fun ω ↦ condProbVec_mem_simplexSet μ X Y (X ω)
  have hEP_mem : ∀ᵐ ω ∂μ, μ[PVec | MeasurableSpace.comap fG inferInstance] ω ∈ simplexSet k :=
    (convex_simplexSet k).condExp_mem hfG.comap_le hPVec_int (isClosed_simplexSet k) hPVec_mem
  have hkl_meas : Measurable (klPotential (k := k)) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Real.continuous_mul_log.measurable.comp (EuclideanSpace.proj i).continuous.measurable
  have hbreg_sm : AEStronglyMeasurable
      (fun ω ↦ bregmanDivergence klPotential
        (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) (g (X ω))) μ := by
    have h1 : Measurable (fun ω ↦
        klPotential (μ[PVec | MeasurableSpace.comap fG inferInstance] ω)) :=
      hkl_meas.comp (stronglyMeasurable_condExp.mono hfG.comap_le).measurable
    have h2 : Measurable (fun ω ↦ klPotential (g (X ω))) :=
      hkl_meas.comp hfG
    have h3 : Measurable (fun ω ↦ fderiv ℝ (klPotential (k := k)) (g (X ω))
        (μ[PVec | MeasurableSpace.comap fG inferInstance] ω - g (X ω))) := by
      have hf : Measurable (fun ω ↦ fderiv ℝ (klPotential (k := k)) (g (X ω))) :=
        (measurable_fderiv ℝ (klPotential (k := k))).comp hfG
      have hd : Measurable (fun ω ↦
          μ[PVec | MeasurableSpace.comap fG inferInstance] ω - g (X ω)) :=
        (stronglyMeasurable_condExp.mono hfG.comap_le).measurable.sub hfG
      exact isBoundedBilinearMap_apply.continuous.measurable.comp (hf.prodMk hd)
    have heq : (fun ω ↦ bregmanDivergence klPotential
        (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) (g (X ω))) =
        fun ω ↦ klPotential (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) -
          klPotential (g (X ω)) -
          fderiv ℝ klPotential (g (X ω))
            (μ[PVec | MeasurableSpace.comap fG inferInstance] ω - g (X ω)) := by
      ext ω
      rw [bregmanDivergence_def]
    rw [heq]
    exact ((h1.sub h2).sub h3).aestronglyMeasurable
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hbound_int : Integrable (fun ω ↦ (k : ℝ) * C₀ + ∑ i : Fin k, |Real.log (g (X ω) i)|) μ :=
    (integrable_const _).add hsum_log_int
  refine hbound_int.mono hbreg_sm ?_
  filter_upwards [hEP_mem, hg_mem, hg_pos] with ω hEP hω_s hω_pos
  rw [bregmanDivergence_klPotential_eq hEP hω_s hω_pos]
  have hterm_le : ∀ i : Fin k,
      |μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
          Real.log (μ[PVec | MeasurableSpace.comap fG inferInstance] ω i / g (X ω) i)| ≤
        C₀ + |Real.log (g (X ω) i)| := fun i ↦ by
    have hxi : μ[PVec | MeasurableSpace.comap fG inferInstance] ω i ∈ Set.Icc (0 : ℝ) 1 :=
      (mem_simplexSet_iff.mp hEP).mem_Icc i
    rcases eq_or_lt_of_le hxi.1 with hxi0 | hxi_pos
    · rw [← hxi0, zero_mul, abs_zero]
      have hC0_nn : 0 ≤ C₀ := by
        have := hC₀ 0 ⟨le_rfl, zero_le_one⟩
        simpa using this
      linarith [abs_nonneg (Real.log (g (X ω) i))]
    · rw [Real.log_div hxi_pos.ne' (hω_pos i).ne', mul_sub]
      have h1 : |μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
          Real.log (μ[PVec | MeasurableSpace.comap fG inferInstance] ω i)| ≤ C₀ := hC₀ _ hxi
      have h2 : |μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
          Real.log (g (X ω) i)| ≤ |Real.log (g (X ω) i)| := by
        rw [abs_mul, abs_of_nonneg hxi.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hxi.2
      calc |μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
              Real.log (μ[PVec | MeasurableSpace.comap fG inferInstance] ω i) -
              μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
                Real.log (g (X ω) i)|
          ≤ |μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
              Real.log (μ[PVec | MeasurableSpace.comap fG inferInstance] ω i)| +
              |μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
                Real.log (g (X ω) i)| := abs_sub _ _
        _ ≤ C₀ + |Real.log (g (X ω) i)| := add_le_add h1 h2
  have hsum_abs : |∑ i : Fin k, μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
      Real.log (μ[PVec | MeasurableSpace.comap fG inferInstance] ω i / g (X ω) i)| ≤
      (k : ℝ) * C₀ + ∑ i : Fin k, |Real.log (g (X ω) i)| := by
    calc |∑ i : Fin k, μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
            Real.log (μ[PVec | MeasurableSpace.comap fG inferInstance] ω i / g (X ω) i)|
        ≤ ∑ i : Fin k, |μ[PVec | MeasurableSpace.comap fG inferInstance] ω i *
            Real.log (μ[PVec | MeasurableSpace.comap fG inferInstance] ω i / g (X ω) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, (C₀ + |Real.log (g (X ω) i)|) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (k : ℝ) * C₀ + ∑ i : Fin k, |Real.log (g (X ω) i)| := by
          simp [Finset.sum_add_distrib]
  have hnn_rhs : 0 ≤ (k : ℝ) * C₀ + ∑ i : Fin k, |Real.log (g (X ω) i)| := by
    have hC0_nn : 0 ≤ C₀ := by
      have := hC₀ 0 ⟨le_rfl, zero_le_one⟩
      simpa using this
    positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn_rhs]
  exact hsum_abs

/-- Interior `C¹` Bregman divergence form of **Corollary `klbound`**: when `2 ≤ k`,
`∀ᵐ ω, ∀ i, 0 < g (X ω) i`, and `Real.log (g (X ω) i)` are integrable (e.g. when `g(X)` stays
bounded away from the simplex boundary), the exact `bregmanDivergence` inequality `\eqref{conflb}`
holds for `klPotential` and `binaryEntropyPotential`. -/
theorem klbound_interior (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} (hk : 2 ≤ k) {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hg_pos : ∀ᵐ ω ∂μ, ∀ i, 0 < g (X ω) i)
    (hlog_int : ∀ i : Fin k, Integrable (fun ω ↦ Real.log (g (X ω) i)) μ) :
    have : NeZero k := ⟨by omega⟩
    (fun ω ↦ bregmanDivergence binaryEntropyPotential
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω)
        (h (g (X ω)))) ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence klPotential
        (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
          MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
        (g (X ω)) |
        MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] := by
  have : NeZero k := ⟨by omega⟩
  let sY : Set (EuclideanSpace ℝ (Fin k)) := {z | z ∈ simplexSet k ∧ ∀ i, 0 < z i}
  have hsY : sY ⊆ simplexSet k := fun _ hz ↦ hz.1
  have hg_sY : ∀ᵐ ω ∂μ, g (X ω) ∈ sY := hg_mem.and hg_pos
  have hdom : ∀ x ∈ simplexSet k, ∀ y ∈ sY,
      bregmanDivergence binaryEntropyPotential (x (c y)) (y (c y)) ≤
        bregmanDivergence klPotential x y := fun x hx y hy ↦
    bregmanDivergence_binaryEntropyPotential_le_klPotential hk hx hy.1 hy.2 (c y)
  have hsum_log_int : Integrable (fun ω ↦ ∑ i : Fin k, |Real.log (g (X ω) i)|) μ := by
    have hsum : ∀ s : Finset (Fin k),
        Integrable (fun ω ↦ ∑ i ∈ s, |Real.log (g (X ω) i)|) μ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hlog_int i).abs.add ih
    exact hsum Finset.univ
  have hderiv_int : Integrable (fun ω ↦ deriv binaryEntropyPotential (h (g (X ω)))) μ := by
    have hsm : AEStronglyMeasurable (fun ω ↦ deriv binaryEntropyPotential (h (g (X ω)))) μ :=
      ((measurable_deriv binaryEntropyPotential).comp ((hh.comp hg).comp hX)).aestronglyMeasurable
    refine (hsum_log_int.const_mul 2).mono' hsm ?_
    filter_upwards [hg_sY] with ω ⟨hω_s, hω_pos⟩
    have hW_pos : 0 < h (g (X ω)) := by
      rw [hh_eq _ hω_s]
      exact hω_pos (c (g (X ω)))
    have hW_lt : h (g (X ω)) < 1 := by
      rw [hh_eq _ hω_s]
      exact simplex_coord_lt_one hk hω_s hω_pos (c (g (X ω)))
    rw [(hasDerivAt_binaryEntropyPotential hW_pos hW_lt).deriv, hh_eq _ hω_s]
    have h1_neg : ∃ j : Fin k, j ≠ c (g (X ω)) ∧ g (X ω) j ≤ 1 - g (X ω) (c (g (X ω))) := by
      obtain ⟨j, hjne⟩ : ∃ j : Fin k, j ≠ c (g (X ω)) := by
        rcases ne_or_eq (c (g (X ω))) ⟨0, by omega⟩ with hne | heq
        · exact ⟨⟨0, by omega⟩, hne.symm⟩
        · refine ⟨⟨1, by omega⟩, fun h0 ↦ ?_⟩
          have := congrArg Fin.val (h0.trans heq)
          simp at this
      refine ⟨j, hjne, ?_⟩
      have hle := Finset.add_sum_erase Finset.univ (fun m ↦ g (X ω) m)
        (Finset.mem_univ (c (g (X ω))))
      rw [(mem_simplexSet_iff.mp hω_s).sum_eq_one] at hle
      have hj_le : g (X ω) j ≤ ∑ m ∈ Finset.univ.erase (c (g (X ω))), g (X ω) m :=
        Finset.single_le_sum (fun m _ ↦ (hω_pos m).le)
          (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩)
      linarith
    obtain ⟨j, _, hj_le⟩ := h1_neg
    have h1_nn : 0 ≤ 1 - g (X ω) (c (g (X ω))) :=
      sub_nonneg.mpr ((mem_simplexSet_iff.mp hω_s).le_one _)
    have h1_lt : 1 - g (X ω) (c (g (X ω))) < 1 := by
      have := hω_pos (c (g (X ω)))
      linarith
    have hlog1_le : |Real.log (1 - g (X ω) (c (g (X ω))))| ≤ |Real.log (g (X ω) j)| := by
      have ha : Real.log (g (X ω) j) ≤ Real.log (1 - g (X ω) (c (g (X ω)))) :=
        Real.log_le_log (hω_pos j) hj_le
      have hb : Real.log (1 - g (X ω) (c (g (X ω)))) ≤ 0 := Real.log_nonpos h1_nn h1_lt.le
      rw [abs_of_nonpos hb, abs_of_nonpos (ha.trans hb)]
      linarith
    have hic_le : |Real.log (g (X ω) (c (g (X ω))))| ≤
        ∑ i : Fin k, |Real.log (g (X ω) i)| :=
      Finset.single_le_sum (f := fun i ↦ |Real.log (g (X ω) i)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    have hj_sum_le : |Real.log (g (X ω) j)| ≤ ∑ i : Fin k, |Real.log (g (X ω) i)| :=
      Finset.single_le_sum (f := fun i ↦ |Real.log (g (X ω) i)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    calc ‖Real.log (g (X ω) (c (g (X ω)))) - Real.log (1 - g (X ω) (c (g (X ω))))‖
        ≤ |Real.log (g (X ω) (c (g (X ω))))| + |Real.log (1 - g (X ω) (c (g (X ω))))| :=
          norm_sub_le _ _
      _ ≤ 2 * ∑ i : Fin k, |Real.log (g (X ω) i)| := by linarith
  have hbreg_int := integrable_bregman_klPotential_condExp μ hX Y hg hg_mem hg_pos hsum_log_int
  exact confbreglb μ hX hY hg hc hh hh_eq convexOn_binaryEntropyPotential
    continuousOn_binaryEntropyPotential hsY hg_sY hdom hderiv_int hbreg_int

/-- Bounded-interior specialization of **Corollary `klbound`**: if `g(X)` stays bounded away from
the simplex boundary (`∀ᵐ ω, ∀ i, δ ≤ g (X ω) i` for some `δ > 0`), log-integrability holds
automatically and `\eqref{conflb}` holds for `klPotential` and `binaryEntropyPotential`. -/
theorem klbound_bounded_interior (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α}
    (hX : Measurable X) {k : ℕ} (hk : 2 ≤ k) {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    {δ : ℝ} (hδ : 0 < δ)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hg_lb : ∀ᵐ ω ∂μ, ∀ i, δ ≤ g (X ω) i) :
    have : NeZero k := ⟨by omega⟩
    (fun ω ↦ bregmanDivergence binaryEntropyPotential
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω)
        (h (g (X ω)))) ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence klPotential
        (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
          MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
        (g (X ω)) |
        MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] := by
  have : NeZero k := ⟨by omega⟩
  have hg_pos : ∀ᵐ ω ∂μ, ∀ i, 0 < g (X ω) i := by
    filter_upwards [hg_lb] with ω hω i
    exact hδ.trans_le (hω i)
  have hlog_int : ∀ i : Fin k, Integrable (fun ω ↦ Real.log (g (X ω) i)) μ := fun i ↦ by
    have hsm : AEStronglyMeasurable (fun ω ↦ Real.log (g (X ω) i)) μ :=
      (Real.measurable_log.comp ((EuclideanSpace.proj i).continuous.measurable.comp
        (hg.comp hX))).aestronglyMeasurable
    refine Integrable.of_bound hsm |Real.log δ| ?_
    filter_upwards [hg_mem, hg_lb] with ω hωs hωlb
    have hle1 : g (X ω) i ≤ 1 := (mem_simplexSet_iff.mp hωs).le_one i
    have ha : Real.log δ ≤ Real.log (g (X ω) i) := Real.log_le_log hδ (hωlb i)
    have hb : Real.log (g (X ω) i) ≤ 0 := Real.log_nonpos (hδ.trans_le (hωlb i)).le hle1
    rw [Real.norm_eq_abs, abs_of_nonpos hb]
    have hδ1 : Real.log δ ≤ 0 := ha.trans hb
    rw [abs_of_nonpos hδ1]
    linarith
  exact klbound_interior μ hX hk hY hg hc hh hh_eq hg_mem hg_pos hlog_int

end KLBound

end Papers.arxiv_2406_04068
