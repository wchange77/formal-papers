module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte Weedage, Clara Stegehuis, Suzan
   Bayhan, "Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless
   Networks", arXiv:2104.09823 (v1), https://arxiv.org/abs/2104.09823, DOI:
   https://doi.org/10.1109/TVT.2023.3242358. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2104_09823.SnrDistribution

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Failure-Weighted Capacity, Conditional Bernoulli Kernels, and Random/Overload Link Failures

This module formalizes Section V (opening model, Section V-A, and Section V-B) of Weedage,
Stegehuis, and Bayhan, *Impact of Multi-connectivity on Channel Capacity and Outage Probability in
Wireless Networks* (`arXiv:2104.09823v1`), providing the failure-weighted sum capacity carrier,
conditional independent Bernoulli failure Markov kernels, and expected capacity and outage
probability derivations for random and overload link failures without bandwidth re-allocation.

## Main declarations

* `failureWeightedSumCapacity`, `integral_failureWeightedSumCapacity`: general failure-weighted
  sum capacity across `k` links and linearity of expectation.
* `bernoulliVecMeasure`, `bernoulliFailKernel`, `isMarkovKernel_bernoulliFailKernel`,
  `integral_failureWeightedSumCapacity_compProd`, `compProd_bernoulliFailKernel_all_true`:
  conditional independent Bernoulli link-failure law and Markov kernel via `Measure.compProd`.
* `randomFailure_outage_prob`, `bernoulliFailLaw`, `isProbabilityMeasure_bernoulliFailLaw`,
  `bernoulliFailLaw_all_true`, `strictAntiOn_randomFailure_outage`,
  `randomFailure_expected_capacity`: Section V-A random link failures.
* `overloadFailProb`, `overloadFailProb_mem_Icc`, `overloadDegreeFailKernel`, `overloadFailKernel`,
  `overloadDegreeMoment`, `summable_overloadDegreeMoment_term`,
  `integral_rpow_neg_beta_sub_one_natSizeBias`, `integral_overloadFailProb_natSizeBias`,
  `overloadFailure_expected_capacity`, `overloadFailure_outage_prob`,
  `overloadDegreeMoment_strictMono`, `overloadFailure_outage_lt_paper`,
  `overloadFailure_outage_ne_paper`: Section V-B degree-based overload failures and size-biased
  negative-binomial moment identities.

## Source correspondence

* `4.link_failures.tex`: `\label{eq:channel_capacity_with_failure}`, `\label{eq:random_channel}`,
  `\label{eq:random_outage}`, `\label{eq:overload_failure}`, `\label{eq:overload_channel}`,
  `\label{eq:overload_outage}` (lines 1-87).
* `tikz-failure-models.tex`: `\label{tikz:failure_models}`, `\label{tikz:random_failure}`,
  `\label{tikz:overload_failure}`.

## Formalization Notes

* Statement discrepancy in `\label{eq:overload_outage}` (`4.link_failures.tex`, lines 83-85):
  under the size-biased degree law `D_{BS}^*` (`\P(D_{BS}^* = n) = (n / (k * λ)) * \P(D_{BS} = n)`
  for `n ≥ 1`), `\E[1 - (D_{BS}^*) ^ (-β)]` equals
  `1 - (1 / (k * λ)) * ∑_{n=1}^∞ \P(D_{BS} = n) * n ^ (1 - β)` because multiplying `n ^ (-β)` by
  the size-bias factor `n` shifts the exponent to `1 - β` (unlike `\E[(D_{BS}^*) ^ (-β - 1)]` in
  lines 71-73, where `n * n ^ (-β - 1) = n ^ (-β)`). Line 84 prints `n ^ (-β)` instead of
  `n ^ (1 - β)`, formalized in `overloadFailure_outage_prob`, `overloadFailure_outage_lt_paper`,
  and `overloadFailure_outage_ne_paper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### General Failure-Weighted Sum Capacity and Conditional Bernoulli Kernels -/

/-- Sum of `k` per-link capacities weighted by survival factors `1 - failInd j`
(`\label{eq:channel_capacity_with_failure}`). -/
def failureWeightedSumCapacity (k : ℕ) (failInd cap : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, (1 - failInd j) * cap j

lemma failureWeightedSumCapacity_def :
    failureWeightedSumCapacity = fun (k : ℕ) failInd cap ↦
      ∑ j : Fin k, (1 - failInd j) * cap j := by rfl

@[simp, grind =]
lemma failureWeightedSumCapacity_apply (k : ℕ) (failInd cap : Fin k → ℝ) :
    failureWeightedSumCapacity k failInd cap = ∑ j : Fin k, (1 - failInd j) * cap j := by rfl

/-- Linearity of expectation for the failure-weighted multi-connectivity sum capacity across `k`
links (`\label{eq:channel_capacity_with_failure}`). -/
theorem integral_failureWeightedSumCapacity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) (failInd cap : Fin k → Ω → ℝ)
    (hInt : ∀ j : Fin k, Integrable (fun ω ↦ (1 - failInd j ω) * cap j ω) P) :
    (∫ ω, failureWeightedSumCapacity k (fun j ↦ failInd j ω) (fun j ↦ cap j ω) ∂P) =
      ∑ j : Fin k, ∫ ω, (1 - failInd j ω) * cap j ω ∂P := by
  simp only [failureWeightedSumCapacity_apply]
  exact integral_finsetSum Finset.univ fun j _ ↦ hInt j

/-- Single-link Bernoulli failure measure on `Bool` (`true` = failed with weight `q`,
`false` = survived with weight `1 - q`). -/
def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

private lemma isFiniteMeasure_bernoulliBoolMeasure (q : ℝ) :
    IsFiniteMeasure (bernoulliBoolMeasure q) := by
  refine ⟨?_⟩
  simp only [bernoulliBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

private lemma isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := by
  refine ⟨?_⟩
  simp only [bernoulliBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Product measure of `k` independent Bernoulli link-failure indicators (`true` denotes failure)
with coordinate failure probabilities `p : Fin k → ℝ`. -/
def bernoulliVecMeasure (k : ℕ) (p : Fin k → ℝ) : Measure (Fin k → Bool) :=
  Measure.pi fun j : Fin k ↦ bernoulliBoolMeasure (p j)

lemma bernoulliVecMeasure_def :
    bernoulliVecMeasure = fun (k : ℕ) p ↦
      Measure.pi fun j : Fin k ↦ bernoulliBoolMeasure (p j) := by rfl

lemma bernoulliVecMeasure_apply (k : ℕ) (p : Fin k → ℝ) :
    bernoulliVecMeasure k p = Measure.pi fun j : Fin k ↦ bernoulliBoolMeasure (p j) := by rfl

/-- When `p j ∈ [0, 1]` for all `j : Fin k`, `bernoulliVecMeasure k p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliVecMeasure (k : ℕ) {p : Fin k → ℝ}
    (hp : ∀ j : Fin k, p j ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliVecMeasure k p) := by
  let _ (j : Fin k) : IsProbabilityMeasure (bernoulliBoolMeasure (p j)) :=
    isProbabilityMeasure_bernoulliBoolMeasure (hp j)
  rw [bernoulliVecMeasure_apply]
  infer_instance

private lemma bernoulliVecMeasure_singleton (k : ℕ) (p : Fin k → ℝ) (b : Fin k → Bool) :
    bernoulliVecMeasure k p {b} =
      ∏ j : Fin k, if b j then ENNReal.ofReal (p j) else ENNReal.ofReal (1 - p j) := by
  let _ (j : Fin k) : IsFiniteMeasure (bernoulliBoolMeasure (p j)) :=
    isFiniteMeasure_bernoulliBoolMeasure (p j)
  have hpi : ({b} : Set (Fin k → Bool)) = Set.univ.pi (fun j : Fin k ↦ ({b j} : Set Bool)) := by
    ext f
    simp [funext_iff]
  rw [bernoulliVecMeasure_apply, hpi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hb : b j <;> simp [bernoulliBoolMeasure]

private lemma bernoulliVecMeasure_all_true (k : ℕ) (p : Fin k → ℝ) :
    bernoulliVecMeasure k p {b : Fin k → Bool | ∀ j : Fin k, b j = true} =
      ∏ j : Fin k, ENNReal.ofReal (p j) := by
  let _ (j : Fin k) : IsFiniteMeasure (bernoulliBoolMeasure (p j)) :=
    isFiniteMeasure_bernoulliBoolMeasure (p j)
  have hpi : {b : Fin k → Bool | ∀ j : Fin k, b j = true} =
      Set.univ.pi (fun _ : Fin k ↦ ({true} : Set Bool)) := by
    ext b; simp
  rw [bernoulliVecMeasure_apply, hpi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [bernoulliBoolMeasure]

private lemma integral_bernoulliVecMeasure_survive {k : ℕ} {p : Fin k → ℝ}
    (hp : ∀ j : Fin k, p j ∈ Set.Icc (0 : ℝ) 1) (j : Fin k) :
    (∫ b : Fin k → Bool, (if b j then (0 : ℝ) else 1) ∂bernoulliVecMeasure k p) = 1 - p j := by
  let _ (i : Fin k) : IsProbabilityMeasure (bernoulliBoolMeasure (p i)) :=
    isProbabilityMeasure_bernoulliBoolMeasure (hp i)
  have hmp : MeasurePreserving (Function.eval j) (bernoulliVecMeasure k p)
      (bernoulliBoolMeasure (p j)) := by
    rw [bernoulliVecMeasure_apply]
    exact measurePreserving_eval (μ := fun i : Fin k ↦ bernoulliBoolMeasure (p i)) j
  have heval : (∫ b : Fin k → Bool, (if b j then (0 : ℝ) else 1) ∂bernoulliVecMeasure k p) =
      ∫ x : Bool, (if x then (0 : ℝ) else 1) ∂bernoulliBoolMeasure (p j) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [heval]
  have hint : Integrable (fun x : Bool ↦ if x then (0 : ℝ) else 1) (bernoulliBoolMeasure (p j)) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by cases x <;> simp)
  rw [integral_fintype hint]
  have hfalse : (bernoulliBoolMeasure (p j)).real {false} = 1 - p j := by
    simp [bernoulliBoolMeasure, measureReal_def,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hp j).2)]
  simp [hfalse]

/-- Conditional independent Bernoulli link-failure Markov kernel on `Fin k → Bool` driven by a
measurable probability vector `p : α → Fin k → ℝ`. -/
def bernoulliFailKernel {α : Type*} [MeasurableSpace α] (k : ℕ) (p : α → Fin k → ℝ)
    (hp : ∀ j : Fin k, Measurable fun a ↦ p a j) : Kernel α (Fin k → Bool) where
  toFun a := bernoulliVecMeasure k (p a)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    let S : Finset (Fin k → Bool) := Finset.univ.filter (· ∈ s)
    have hs : s = ⋃ b ∈ S, ({b} : Set (Fin k → Bool)) := by
      ext b; simp [S]
    have hsum : (fun a : α ↦ bernoulliVecMeasure k (p a) s) =
        fun a : α ↦ ∑ b ∈ S,
          ∏ j : Fin k, if b j then ENNReal.ofReal (p a j) else ENNReal.ofReal (1 - p a j) := by
      ext a
      conv_lhs => rw [hs]
      rw [measure_biUnion_finset (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun b _ ↦ MeasurableSet.of_discrete)]
      refine Finset.sum_congr rfl fun b _ ↦ bernoulliVecMeasure_singleton k (p a) b
    rw [hsum]
    refine Finset.measurable_sum _ fun b _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_
    cases hb : b j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (measurable_const.sub (hp j)).ennreal_ofReal
    · simp only [↓reduceIte]
      exact (hp j).ennreal_ofReal

lemma bernoulliFailKernel_apply {α : Type*} [MeasurableSpace α] (k : ℕ) (p : α → Fin k → ℝ)
    (hp : ∀ j : Fin k, Measurable fun a ↦ p a j) (a : α) :
    bernoulliFailKernel k p hp a = bernoulliVecMeasure k (p a) := by rfl

/-- When `p a j ∈ [0, 1]` everywhere, `bernoulliFailKernel k p hp` is a Markov kernel. -/
theorem isMarkovKernel_bernoulliFailKernel {α : Type*} [MeasurableSpace α] {k : ℕ}
    {p : α → Fin k → ℝ} {hp : ∀ j : Fin k, Measurable fun a ↦ p a j}
    (hp01 : ∀ a (j : Fin k), p a j ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (bernoulliFailKernel k p hp) :=
  ⟨fun a ↦ by
    rw [bernoulliFailKernel_apply]
    exact isProbabilityMeasure_bernoulliVecMeasure k (hp01 a)⟩

/-- Expected failure-weighted sum capacity on the conditional Bernoulli composition-product
`μ ⊗ₘ bernoulliFailKernel k p hp` (`\label{eq:channel_capacity_with_failure}`). -/
theorem integral_failureWeightedSumCapacity_compProd {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) (p : α → Fin k → ℝ)
    (hp : ∀ j : Fin k, Measurable fun a ↦ p a j)
    (hp01 : ∀ a (j : Fin k), p a j ∈ Set.Icc (0 : ℝ) 1)
    (cap : Fin k → α → ℝ) (hcap : ∀ j : Fin k, Integrable (cap j) μ) :
    (∫ z : α × (Fin k → Bool),
        failureWeightedSumCapacity k (fun j ↦ if z.2 j then (1 : ℝ) else 0) (fun j ↦ cap j z.1)
      ∂(μ ⊗ₘ bernoulliFailKernel k p hp)) =
      ∑ j : Fin k, ∫ a : α, (1 - p a j) * cap j a ∂μ := by
  let κ := bernoulliFailKernel k p hp
  let _ : IsMarkovKernel κ := isMarkovKernel_bernoulliFailKernel hp01
  let ν : Measure (α × (Fin k → Bool)) := μ ⊗ₘ κ
  have hqmp : QuasiMeasurePreserving Prod.fst ν μ :=
    ⟨measurable_fst.aemeasurable,
      (Measure.fst_compProd μ κ).symm ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hf_int (j : Fin k) :
      Integrable (fun z : α × (Fin k → Bool) ↦
        (1 - if z.2 j then (1 : ℝ) else 0) * cap j z.1) ν := by
    have haes_cap : AEStronglyMeasurable (fun z : α × (Fin k → Bool) ↦ cap j z.1) ν :=
      (hcap j).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    have haes_ind : AEStronglyMeasurable
        (fun z : α × (Fin k → Bool) ↦ 1 - if z.2 j then (1 : ℝ) else 0) ν :=
      ((Measurable.of_discrete (f := fun b : Fin k → Bool ↦
        1 - if b j then (1 : ℝ) else 0)).comp measurable_snd).aestronglyMeasurable
    have haes_f : AEStronglyMeasurable
        (fun z : α × (Fin k → Bool) ↦ (1 - if z.2 j then (1 : ℝ) else 0) * cap j z.1) ν :=
      haes_ind.mul haes_cap
    rw [Measure.integrable_compProd_iff haes_f]
    refine ⟨ae_of_all _ fun a ↦ ?_, ?_⟩
    · refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable |cap j a|
        (ae_of_all _ fun b ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      by_cases hbj : b j = true <;> simp [hbj]
    · have heq_norm : (fun a : α ↦ ∫ b : Fin k → Bool,
          ‖(1 - if b j then (1 : ℝ) else 0) * cap j a‖ ∂κ a) =
          fun a : α ↦ (1 - p a j) * ‖cap j a‖ := by
        ext a
        have hind : (fun b : Fin k → Bool ↦
            ‖(1 - if b j then (1 : ℝ) else 0) * cap j a‖) =
            fun b : Fin k → Bool ↦ (if b j then (0 : ℝ) else 1) * ‖cap j a‖ := by
          ext b; by_cases hbj : b j = true <;> simp [hbj]
        rw [hind, integral_mul_const, bernoulliFailKernel_apply,
          integral_bernoulliVecMeasure_survive (hp01 a) j]
      rw [heq_norm]
      refine (hcap j).norm.mono'
        ((measurable_const.sub (hp j)).aestronglyMeasurable.mul
          (hcap j).norm.aestronglyMeasurable)
        (ae_of_all _ fun a ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hp01 a j).2),
        Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hp01 a j).1])
  rw [integral_failureWeightedSumCapacity k _ _ hf_int]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.integral_compProd (hf_int j)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  have hind : (fun b : Fin k → Bool ↦ (1 - if b j then (1 : ℝ) else 0) * cap j a) =
      fun b : Fin k → Bool ↦ (if b j then (0 : ℝ) else 1) * cap j a := by
    ext b; cases b j <;> norm_num
  rw [hind, integral_mul_const, bernoulliFailKernel_apply,
    integral_bernoulliVecMeasure_survive (hp01 a) j]

/-- Joint probability that all `k` links fail under `μ ⊗ₘ bernoulliFailKernel k p hp`:
`(μ ⊗ₘ bernoulliFailKernel k p hp).real {z | ∀ j, z.2 j = true} = ∫ a, ∏ j, p a j ∂μ`. -/
theorem compProd_bernoulliFailKernel_all_true {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) (p : α → Fin k → ℝ)
    (hp : ∀ j : Fin k, Measurable fun a ↦ p a j)
    (hp01 : ∀ a (j : Fin k), p a j ∈ Set.Icc (0 : ℝ) 1) :
    (μ ⊗ₘ bernoulliFailKernel k p hp).real
        {z : α × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} =
      ∫ a : α, (∏ j : Fin k, p a j) ∂μ := by
  let κ := bernoulliFailKernel k p hp
  let _ : IsMarkovKernel κ := isMarkovKernel_bernoulliFailKernel hp01
  have hprod_set : {z : α × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} =
      Set.univ ×ˢ {b : Fin k → Bool | ∀ j : Fin k, b j = true} := by
    ext z; simp
  have hnonneg : ∀ a : α, 0 ≤ ∏ j : Fin k, p a j := fun a ↦
    Finset.prod_nonneg fun j _ ↦ (hp01 a j).1
  have hint_prod : Integrable (fun a : α ↦ ∏ j : Fin k, p a j) μ := by
    refine Integrable.of_bound (Finset.measurable_prod _ fun j _ ↦ hp j).aestronglyMeasurable 1
      (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (hnonneg a)]
    exact Finset.prod_le_one₀ (fun j _ ↦ (hp01 a j).1) (fun j _ ↦ (hp01 a j).2)
  rw [hprod_set, measureReal_def,
    Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.of_discrete, setLIntegral_univ]
  have hcongr : (∫⁻ a : α, κ a {b : Fin k → Bool | ∀ j : Fin k, b j = true} ∂μ) =
      ∫⁻ a : α, ENNReal.ofReal (∏ j : Fin k, p a j) ∂μ := by
    refine lintegral_congr fun a ↦ ?_
    rw [bernoulliFailKernel_apply, bernoulliVecMeasure_all_true,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (hp01 a j).1)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

/-! ### Section V-A: Random Link Failures -/

/-- Outage probability under `k ≥ 1` mutually independent link-failure events of common
probability `p` (`\label{eq:random_outage}`), also witnessing `p ∈ [0, 1]`. -/
theorem randomFailure_outage_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {F : Fin k → Set Ω} {p : ℝ}
    (hIndep : ProbabilityTheory.iIndepSet F P) (hMeas : ∀ j : Fin k, MeasurableSet (F j))
    (hProb : ∀ j : Fin k, P.real (F j) = p) :
    P.real (⋂ j : Fin k, F j) = p ^ k ∧ p ∈ Set.Icc (0 : ℝ) 1 := by
  have hpow : P.real (⋂ j : Fin k, F j) = p ^ k := by
    have hiInter : (⋂ j : Fin k, F j) = ⋂ j ∈ (Finset.univ : Finset (Fin k)), F j := by simp
    have hP := (ProbabilityTheory.iIndepSet_iff_meas_biInter hMeas).mp hIndep Finset.univ
    rw [hiInter, measureReal_def, hP, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hProb]
    simp
  have j0 : Fin k := ⟨0, hk⟩
  have hp_nonneg : 0 ≤ p := by rw [← hProb j0]; exact measureReal_nonneg
  have hp_le_one : p ≤ 1 := by
    rw [← hProb j0, ← probReal_univ (μ := P)]
    exact measureReal_mono (Set.subset_univ _)
  exact ⟨hpow, ⟨hp_nonneg, hp_le_one⟩⟩

/-- Canonical product law of `k` independent Bernoulli(`p`) link-failure indicators on
`Fin k → Bool`, where `true` denotes link failure and `false` denotes link survival. -/
def bernoulliFailLaw (k : ℕ) (p : ℝ) : Measure (Fin k → Bool) :=
  bernoulliVecMeasure k (fun _ ↦ p)

lemma bernoulliFailLaw_def :
    bernoulliFailLaw = fun (k : ℕ) p ↦ bernoulliVecMeasure k (fun _ ↦ p) := by rfl

@[simp, grind =]
lemma bernoulliFailLaw_apply (k : ℕ) (p : ℝ) :
    bernoulliFailLaw k p = bernoulliVecMeasure k (fun _ ↦ p) := by rfl

/-- For `0 ≤ p ≤ 1`, `bernoulliFailLaw k p` is a probability measure on `Fin k → Bool`. -/
theorem isProbabilityMeasure_bernoulliFailLaw (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliFailLaw k p) := by
  rw [bernoulliFailLaw_apply]
  exact isProbabilityMeasure_bernoulliVecMeasure k fun _ ↦ ⟨hp0, hp1⟩

/-- Under `bernoulliFailLaw k p` (`1 ≤ k`, `0 ≤ p ≤ 1`), the event that all `k` links fail has
probability `p ^ k ≤ p` (`\label{eq:random_outage}`). -/
theorem bernoulliFailLaw_all_true (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliFailLaw k p).real {b : Fin k → Bool | ∀ j : Fin k, b j = true} = p ^ k ∧
      (bernoulliFailLaw k p).real {b : Fin k → Bool | ∀ j : Fin k, b j = true} ≤ p := by
  have heq : (bernoulliFailLaw k p).real {b : Fin k → Bool | ∀ j : Fin k, b j = true} = p ^ k := by
    rw [measureReal_def, bernoulliFailLaw_apply, bernoulliVecMeasure_all_true]
    simp [ENNReal.toReal_ofReal hp0]
  exact ⟨heq, heq.symm ▸ pow_le_of_le_one hp0 hp1 (by omega)⟩

/-- For `0 < p < 1`, the random-failure outage probability `k ↦ p ^ k` is strictly decreasing on
`k ≥ 1` (`\label{eq:random_outage}`). -/
theorem strictAntiOn_randomFailure_outage {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fun k : ℕ ↦ p ^ k) (Set.Ici 1) :=
  (pow_right_strictAnti₀ hp0 hp1).strictAntiOn (Set.Ici 1)

private lemma measurable_logb_two : Measurable (Real.logb 2) := by
  unfold Real.logb
  fun_prop

private lemma integrable_logb_one_add_linkSNR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hN : Measurable N) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (j : ℕ) :
    Integrable (fun ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j))) P := by
  have hmeas : Measurable fun ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) :=
    measurable_logb_two.comp (measurable_const.add ((measurable_linkSNR c α).comp
      ((measurable_kthNearestDist u₀ j).comp hN)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.logb 2 (1 + c))
    (ae_of_all _ fun ω ↦ ?_)
  have hpos : 0 < linkSNR c α (kthNearestDist (N ω) u₀ j) := linkSNR_pos hc α _
  have hle : linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ c := linkSNR_le_self hc.le hα _
  have hnonneg : 0 ≤ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) :=
    Real.logb_nonneg one_lt_two (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

private lemma sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    (∑ j : Fin k, f (j.1 + 1)) = ∑ m ∈ Finset.Icc 1 k, f m := by
  refine Finset.sum_bij (fun (j : Fin k) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

/-- Expected multi-connectivity channel capacity `failureWeightedSumCapacity` of
`userChannelCapacity` under i.i.d. zero-atom size-biased BS degrees (`natSizeBias μ`) and
independent Bernoulli(`p`) link failures without bandwidth re-allocation
(`\label{eq:random_channel}`). -/
theorem randomFailure_expected_capacity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} (hk : 1 ≤ k) {lu : ℝ} (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / (rate : ℝ))) (h0 : μ {0} = 0)
    (wTotBar : ℝ) {p c α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) (hα : 0 ≤ α) :
    (∫ z : ((Fin k → ℕ) × Ω) × (Fin k → Bool),
        failureWeightedSumCapacity k (fun j ↦ if z.2 j then (1 : ℝ) else 0)
          (fun j ↦ userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
            (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1))))
        ∂(((Measure.pi fun _ : Fin k ↦ ProbabilityTheory.natSizeBias μ).prod P).prod
          (bernoulliFailLaw k p))) =
      wTotBar / ((k : ℝ) * lu) * (1 - p) *
        ∑ j ∈ Finset.Icc 1 k,
          ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂μ := by rw [hMean]; positivity
  have hlint_eq : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂μ) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    simp_rw [ENNReal.ofReal_natCast] at h1
    exact h1.symm
  let ν : Measure ℕ := ProbabilityTheory.natSizeBias μ
  let _ : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_natSizeBias
      (by rw [hlint_eq]; exact ENNReal.ofReal_pos.mpr hMean_pos)
      (by rw [hlint_eq]; exact ENNReal.ofReal_ne_top)
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  let _ : IsProbabilityMeasure (bernoulliFailLaw k p) :=
    isProbabilityMeasure_bernoulliFailLaw k hp0 hp1
  have hint1 : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ))) ν :=
    integrable_inv_natSizeBias hInt hMean_pos wTotBar (rate : ℝ)
  have hint_cap (j : Fin k) :
      Integrable (fun z : (Fin k → ℕ) × Ω ↦
          userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
            (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1))))
        ((Measure.pi fun _ : Fin k ↦ ν).prod P) := by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have h1j : Integrable (fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (Measure.pi fun _ : Fin k ↦ ν) := by
      have h1_map : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
          (Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
        rw [hmp.map_eq]; exact hint1
      exact (integrable_map_measure (g := fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
        Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp h1_map
    have h2j := integrable_logb_one_add_linkSNR P hPPP.measurable u₀ hc hα (j.1 + 1)
    simpa only [userChannelCapacity_apply] using h1j.mul_prod h2j
  have hint_joint (j : Fin k) :
      Integrable (fun z : ((Fin k → ℕ) × Ω) × (Fin k → Bool) ↦
          (1 - if z.2 j then (1 : ℝ) else 0) *
            userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
              (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1))))
        (((Measure.pi fun _ : Fin k ↦ ν).prod P).prod (bernoulliFailLaw k p)) := by
    have hb : Integrable (fun b : Fin k → Bool ↦ 1 - if b j then (1 : ℝ) else 0)
        (bernoulliFailLaw k p) :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun b ↦ by cases b j <;> simp)
    simpa only [mul_comm] using (hint_cap j).mul_prod hb
  rw [integral_failureWeightedSumCapacity k _ _ hint_joint]
  have hterm (j : Fin k) :
      (∫ z : ((Fin k → ℕ) × Ω) × (Fin k → Bool),
          (1 - if z.2 j then (1 : ℝ) else 0) *
            userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
              (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1)))
        ∂(((Measure.pi fun _ : Fin k ↦ ν).prod P).prod (bernoulliFailLaw k p))) =
        wTotBar / ((k : ℝ) * lu) * (1 - p) *
          ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1))) ∂P := by
    have hind_fun : (fun b : Fin k → Bool ↦ 1 - if b j then (1 : ℝ) else 0) =
        fun b : Fin k → Bool ↦ if b j then (0 : ℝ) else 1 := by
      ext b; cases b j <;> norm_num
    have hcomm :
        (∫ z : ((Fin k → ℕ) × Ω) × (Fin k → Bool),
            (1 - if z.2 j then (1 : ℝ) else 0) *
              userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
                (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1)))
          ∂(((Measure.pi fun _ : Fin k ↦ ν).prod P).prod (bernoulliFailLaw k p))) =
          (∫ z₁ : (Fin k → ℕ) × Ω,
              userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
                (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1)))
            ∂((Measure.pi fun _ : Fin k ↦ ν).prod P)) *
            ∫ b : Fin k → Bool, (if b j then (0 : ℝ) else 1) ∂bernoulliFailLaw k p := by
      have hswap :
          (fun z : ((Fin k → ℕ) × Ω) × (Fin k → Bool) ↦
            (1 - if z.2 j then (1 : ℝ) else 0) *
              userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
                (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1)))) =
            fun z ↦
              userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
                (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1))) *
                (1 - if z.2 j then (1 : ℝ) else 0) := by
        ext z; exact mul_comm _ _
      rw [hswap, MeasureTheory.integral_prod_mul (f := fun z₁ : (Fin k → ℕ) × Ω ↦
          userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
            (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1))))
        (g := fun b : Fin k → Bool ↦ 1 - if b j then (1 : ℝ) else 0), hind_fun]
    have hcap_eq :
        (∫ z₁ : (Fin k → ℕ) × Ω,
            userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
              (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1)))
          ∂((Measure.pi fun _ : Fin k ↦ ν).prod P)) =
          wTotBar / ((k : ℝ) * lu) *
            ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1))) ∂P := by
      simp only [userChannelCapacity_apply]
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
      have heval_int :
          (∫ x : Fin k → ℕ, wTotBar / ((rate : ℝ) * (x j : ℝ))
            ∂Measure.pi fun _ : Fin k ↦ ν) =
            ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by
        calc
          (∫ x : Fin k → ℕ, wTotBar / ((rate : ℝ) * (x j : ℝ))
              ∂Measure.pi fun _ : Fin k ↦ ν)
            = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ))
                ∂(Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
              rw [integral_map (measurable_pi_apply j).aemeasurable
                Measurable.of_discrete.aestronglyMeasurable]
          _ = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by rw [hmp.map_eq]
      rw [MeasureTheory.integral_prod_mul
          (f := fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
          (g := fun ω : Ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1)))),
        heval_int,
        integral_inv_natSizeBias_of_measure_zero hInt hk hrate_pos hlu hMean h0 wTotBar]
    rw [hcomm, hcap_eq, bernoulliFailLaw_apply,
      integral_bernoulliVecMeasure_survive (fun _ ↦ ⟨hp0, hp1⟩) j]
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    sum_fin_succ_eq_sum_Icc k
      (fun m ↦ ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ m)) ∂P)]

/-! ### Section V-B: Overload Link Failures -/

/-- Degree-dependent base-station overload failure probability: `0` at degree `0` and
`1 - d ^ (-β)` for positive degree `d > 0` (`4.link_failures.tex`, lines 53-56). -/
def overloadFailProb (β : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else 1 - (d : ℝ) ^ (-β)

lemma overloadFailProb_def :
    overloadFailProb = fun β (d : ℕ) ↦ if d = 0 then 0 else 1 - (d : ℝ) ^ (-β) := by rfl

lemma overloadFailProb_apply (β : ℝ) (d : ℕ) :
    overloadFailProb β d = if d = 0 then 0 else 1 - (d : ℝ) ^ (-β) := by rfl

@[simp, grind =]
lemma overloadFailProb_zero (β : ℝ) : overloadFailProb β 0 = 0 := by
  rw [overloadFailProb_apply, ite_eq_left rfl]

@[simp, grind =]
lemma overloadFailProb_of_pos (β : ℝ) {d : ℕ} (hd : 0 < d) :
    overloadFailProb β d = 1 - (d : ℝ) ^ (-β) := by
  rw [overloadFailProb_apply, ite_eq_right hd.ne']

/-- For `0 ≤ β`, `overloadFailProb β d` lies in `[0, 1]` for every base-station degree `d : ℕ`. -/
theorem overloadFailProb_mem_Icc {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) :
    overloadFailProb β d ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [overloadFailProb_of_pos β hd]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpos : 0 < (d : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by linarith) (-β)
    have hle1 : (d : ℝ) ^ (-β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hd1 (neg_nonpos.mpr hβ)
    exact ⟨by linarith, by linarith⟩

/-- Conditional independent Bernoulli overload failure kernel given the vector of `k` connected
base-station degrees `d : Fin k → ℕ`. -/
def overloadDegreeFailKernel (k : ℕ) (β : ℝ) : Kernel (Fin k → ℕ) (Fin k → Bool) :=
  bernoulliFailKernel k (fun d j ↦ overloadFailProb β (d j)) (fun _ ↦ Measurable.of_discrete)

/-- For `0 ≤ β`, `overloadDegreeFailKernel k β` is a Markov kernel. -/
theorem isMarkovKernel_overloadDegreeFailKernel (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsMarkovKernel (overloadDegreeFailKernel k β) :=
  isMarkovKernel_bernoulliFailKernel fun d j ↦ overloadFailProb_mem_Icc hβ (d j)

/-- Conditional independent Bernoulli overload failure kernel on `((Fin k → ℕ) × Ω)` given
`(d, ω)`, where link `j` fails independently with probability `overloadFailProb β (d j)`. -/
def overloadFailKernel (Ω : Type*) [MeasurableSpace Ω] (k : ℕ) (β : ℝ) :
    Kernel ((Fin k → ℕ) × Ω) (Fin k → Bool) :=
  bernoulliFailKernel k (fun z j ↦ overloadFailProb β (z.1 j))
    (fun j ↦ (Measurable.of_discrete (f := fun d : Fin k → ℕ ↦ overloadFailProb β (d j))).comp
      measurable_fst)

/-- For `0 ≤ β`, `overloadFailKernel Ω k β` is a Markov kernel. -/
theorem isMarkovKernel_overloadFailKernel {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) :
    IsMarkovKernel (overloadFailKernel Ω k β) := by
  unfold overloadFailKernel
  exact isMarkovKernel_bernoulliFailKernel fun z j ↦ overloadFailProb_mem_Icc hβ (z.1 j)

/-- Positive-degree negative-binomial moment series
`∑_{n=1}^∞ (Γ(n + a) / (Γ(n + 1) Γ(a))) * a ^ a * (k * lam) ^ n / (k * lam + a) ^ (n + a) * n ^ s`,
indexed by `m = n - 1` (`n = m + 1`) so `0 ^ s` is never evaluated
(`\label{eq:overload_channel}`, `\label{eq:overload_outage}`). -/
def overloadDegreeMoment (a : ℝ) (k : ℕ) (lam s : ℝ) : ℝ :=
  ∑' m : ℕ,
    Real.Gamma (((m + 1 : ℕ) : ℝ) + a) / (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) * Real.Gamma a) *
      a ^ a * ((k : ℝ) * lam) ^ (m + 1) / ((k : ℝ) * lam + a) ^ (((m + 1 : ℕ) : ℝ) + a) *
      ((m + 1 : ℕ) : ℝ) ^ s

lemma overloadDegreeMoment_def :
    overloadDegreeMoment = fun a (k : ℕ) lam s ↦
      ∑' m : ℕ,
        Real.Gamma (((m + 1 : ℕ) : ℝ) + a) /
            (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) * Real.Gamma a) *
          a ^ a * ((k : ℝ) * lam) ^ (m + 1) / ((k : ℝ) * lam + a) ^ (((m + 1 : ℕ) : ℝ) + a) *
          ((m + 1 : ℕ) : ℝ) ^ s := by rfl

@[simp, grind =]
lemma overloadDegreeMoment_apply (a : ℝ) (k : ℕ) (lam s : ℝ) :
    overloadDegreeMoment a k lam s =
      ∑' m : ℕ,
        Real.Gamma (((m + 1 : ℕ) : ℝ) + a) /
            (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) * Real.Gamma a) *
          a ^ a * ((k : ℝ) * lam) ^ (m + 1) / ((k : ℝ) * lam + a) ^ (((m + 1 : ℕ) : ℝ) + a) *
          ((m + 1 : ℕ) : ℝ) ^ s := by rfl

private lemma overloadDegreeMoment_term_eq {a lam : ℝ} {k : ℕ} (ha : 0 < a) (hlam : 0 ≤ lam)
    (s : ℝ) (m : ℕ) :
    Real.Gamma (((m + 1 : ℕ) : ℝ) + a) /
        (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) * Real.Gamma a) *
      a ^ a * ((k : ℝ) * lam) ^ (m + 1) / ((k : ℝ) * lam + a) ^ (((m + 1 : ℕ) : ℝ) + a) *
      ((m + 1 : ℕ) : ℝ) ^ s =
      (bsDegreeMeasure a k lam).real {m + 1} * ((m + 1 : ℕ) : ℝ) ^ s := by
  rw [bsDegreeMeasure_real_singleton ha hlam (m + 1), add_comm a (((m + 1 : ℕ) : ℝ))]

private lemma integrable_pow_bsDegreeMeasure {a lam : ℝ} {k : ℕ} (ha : 0 < a) (hlam : 0 ≤ lam)
    (q : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ q) (bsDegreeMeasure a k lam) := by
  let _ : IsProbabilityMeasure (bsDegreeMeasure a k lam) :=
    isProbabilityMeasure_bsDegreeMeasure ha hlam
  let _ : IsProbabilityMeasure ((bsDegreeMeasure a k lam).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hmem : MemLp id (q : ℝ≥0) ((bsDegreeMeasure a k lam).map (Nat.cast : ℕ → ℝ)) := by
    rw [bsDegreeMeasure_apply]
    exact TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure (q : ℝ≥0)
  have hint_map := hmem.integrable_norm_rpow'
  have hint_nat := (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.mp hint_map
  refine hint_nat.congr (ae_of_all _ fun n ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n), ENNReal.coe_toReal, NNReal.coe_natCast,
    Real.rpow_natCast]

/-- The negative-binomial degree-moment series defining `overloadDegreeMoment a k lam s` is
summable for all real exponents `s : ℝ` whenever `0 < a` and `0 ≤ lam`. -/
theorem summable_overloadDegreeMoment_term {a lam : ℝ} {k : ℕ} (ha : 0 < a) (hlam : 0 ≤ lam)
    (s : ℝ) :
    Summable fun m : ℕ ↦
      Real.Gamma (((m + 1 : ℕ) : ℝ) + a) /
          (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) * Real.Gamma a) *
        a ^ a * ((k : ℝ) * lam) ^ (m + 1) / ((k : ℝ) * lam + a) ^ (((m + 1 : ℕ) : ℝ) + a) *
        ((m + 1 : ℕ) : ℝ) ^ s := by
  let _ : IsProbabilityMeasure (bsDegreeMeasure a k lam) :=
    isProbabilityMeasure_bsDegreeMeasure ha hlam
  let q : ℕ := ⌈max s 0⌉₊
  have hsq : s ≤ (q : ℝ) := le_trans (le_max_left s 0) (Nat.le_ceil _)
  have hint_q : Integrable (fun n : ℕ ↦ (n : ℝ) ^ q)
      (Measure.sum fun n : ℕ ↦ (bsDegreeMeasure a k lam) {n} • Measure.dirac (id n)) := by
    dsimp only [id_eq]
    rw [Measure.sum_smul_dirac]
    exact integrable_pow_bsDegreeMeasure ha hlam q
  have hsum_all : Summable fun n : ℕ ↦ (bsDegreeMeasure a k lam).real {n} * ‖(n : ℝ) ^ q‖ :=
    Integrable.summable_of_dirac (x := id) (f := fun n : ℕ ↦ (n : ℝ) ^ q) hint_q
  have hsum_shift : Summable fun m : ℕ ↦
      (bsDegreeMeasure a k lam).real {m + 1} * ‖((m + 1 : ℕ) : ℝ) ^ q‖ :=
    hsum_all.comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hsum_shift
  · rw [overloadDegreeMoment_term_eq ha hlam s m]
    exact mul_nonneg measureReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s)
  · rw [overloadDegreeMoment_term_eq ha hlam s m,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) q), ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) hsq) measureReal_nonneg

private lemma isProbabilityMeasure_natSizeBias_bsDegreeMeasure {a lam : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlam : 0 < lam) :
    IsProbabilityMeasure (ProbabilityTheory.natSizeBias (bsDegreeMeasure a k lam)) := by
  have hInt := integrable_bsDegreeMeasure (k := k) ha hlam.le
  have hMean := integral_bsDegreeMeasure (k := k) ha hlam.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂bsDegreeMeasure a k lam := by
    rw [hMean]; exact mul_pos hk_pos hlam
  have hlint : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂bsDegreeMeasure a k lam) =
      ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂bsDegreeMeasure a k lam) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    simp_rw [ENNReal.ofReal_natCast] at h1
    exact h1.symm
  exact ProbabilityTheory.isProbabilityMeasure_natSizeBias
    (by rw [hlint]; exact ENNReal.ofReal_pos.mpr hMean_pos)
    (by rw [hlint]; exact ENNReal.ofReal_ne_top)

/-- Size-biased moment
`E[(D_{BS}^*) ^ (-β - 1)] = (1 / (k * lam)) * overloadDegreeMoment a k lam (-β)`
under `bsDegreeMeasure a k lam`, formalizing `4.link_failures.tex` lines 71-73. -/
theorem integral_rpow_neg_beta_sub_one_natSizeBias {a lam β : ℝ} {k : ℕ}
    (ha : 0 < a) (hlam : 0 < lam) (hβ : 0 ≤ β) :
    (∫ d : ℕ, (d : ℝ) ^ (-β - 1) ∂ProbabilityTheory.natSizeBias (bsDegreeMeasure a k lam)) =
      1 / ((k : ℝ) * lam) * overloadDegreeMoment a k lam (-β) := by
  let _ : IsProbabilityMeasure (bsDegreeMeasure a k lam) :=
    isProbabilityMeasure_bsDegreeMeasure ha hlam.le
  have hInt := integrable_bsDegreeMeasure (k := k) ha hlam.le
  rw [ProbabilityTheory.integral_natSizeBias_of_integrable hInt,
    integral_bsDegreeMeasure ha hlam.le]
  have hrpow_mul {x : ℝ} (hx : 0 < x) : x * x ^ (-β - 1) = x ^ (-β) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx 1 (-β - 1)]
    congr 1; ring
  have hint_g : Integrable (fun d : ℕ ↦ (d : ℝ) * (d : ℝ) ^ (-β - 1))
      (bsDegreeMeasure a k lam) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun d ↦ ?_)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [hrpow_mul hd0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) (-β))]
      exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (neg_nonpos.mpr hβ)
  rw [MeasureTheory.integral_countable hint_g]
  have hshift : Summable fun m : ℕ ↦
      (bsDegreeMeasure a k lam).real {m + 1} •
        (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-β - 1)) := by
    refine (summable_overloadDegreeMoment_term (k := k) ha hlam.le (-β)).congr fun m ↦ ?_
    rw [overloadDegreeMoment_term_eq ha hlam.le (-β) m, smul_eq_mul,
      hrpow_mul (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
  rw [tsum_eq_zero_add' hshift]
  simp only [Nat.cast_zero, zero_mul, smul_zero, zero_add, one_div]
  congr 1
  rw [overloadDegreeMoment_apply]
  refine tsum_congr fun m ↦ ?_
  rw [overloadDegreeMoment_term_eq ha hlam.le (-β) m, smul_eq_mul,
    hrpow_mul (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]

/-- Size-biased single-link overload failure probability
`E[overloadFailProb β D_{BS}^*] = 1 - (1 / (k * lam)) * overloadDegreeMoment a k lam (1 - β)`
under `bsDegreeMeasure a k lam`, repairing the exponent in `\label{eq:overload_outage}`. -/
theorem integral_overloadFailProb_natSizeBias {a lam β : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlam : 0 < lam) (hβ : 0 ≤ β) :
    (∫ d : ℕ, overloadFailProb β d ∂ProbabilityTheory.natSizeBias (bsDegreeMeasure a k lam)) =
      1 - 1 / ((k : ℝ) * lam) * overloadDegreeMoment a k lam (1 - β) := by
  let _ : IsProbabilityMeasure (bsDegreeMeasure a k lam) :=
    isProbabilityMeasure_bsDegreeMeasure ha hlam.le
  have hInt := integrable_bsDegreeMeasure (k := k) ha hlam.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkl_ne : (k : ℝ) * lam ≠ 0 := (mul_pos hk_pos hlam).ne'
  rw [ProbabilityTheory.integral_natSizeBias_of_integrable hInt,
    integral_bsDegreeMeasure ha hlam.le]
  let h : ℕ → ℝ := fun d ↦ if d = 0 then 0 else (d : ℝ) ^ (1 - β)
  have hpoint : (fun d : ℕ ↦ (d : ℝ) * overloadFailProb β d) = fun d : ℕ ↦ (d : ℝ) - h d := by
    ext d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [h]
    · simp only [overloadFailProb_of_pos β hd, h, ite_eq_right hd.ne']
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hrpow : (d : ℝ) * (d : ℝ) ^ (-β) = (d : ℝ) ^ (1 - β) := by
        nth_rw 1 [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd0 1 (-β)]
        congr 1
      linarith
  have hint_h : Integrable h (bsDegreeMeasure a k lam) := by
    refine hInt.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [h]
    · simp only [h, ite_eq_right hd.ne']
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) (1 - β))]
      simpa using Real.rpow_le_rpow_of_exponent_le hd1 (by linarith : 1 - β ≤ 1)
  have hint_h_eq : ∫ d : ℕ, h d ∂bsDegreeMeasure a k lam =
      overloadDegreeMoment a k lam (1 - β) := by
    rw [MeasureTheory.integral_countable hint_h]
    have hshift : Summable fun m : ℕ ↦ (bsDegreeMeasure a k lam).real {m + 1} • h (m + 1) := by
      refine (summable_overloadDegreeMoment_term (k := k) ha hlam.le (1 - β)).congr fun m ↦ ?_
      rw [overloadDegreeMoment_term_eq ha hlam.le (1 - β) m, smul_eq_mul]
      simp [h]
    rw [tsum_eq_zero_add' hshift]
    simp only [h, ↓reduceIte, smul_zero, zero_add, Nat.succ_ne_zero, overloadDegreeMoment_apply]
    refine tsum_congr fun m ↦ ?_
    rw [overloadDegreeMoment_term_eq ha hlam.le (1 - β) m, smul_eq_mul]
  rw [hpoint, integral_sub hInt hint_h, integral_bsDegreeMeasure ha hlam.le, hint_h_eq]
  field_simp [hkl_ne]

/-- Expected multi-connectivity channel capacity `failureWeightedSumCapacity` of
`userChannelCapacity` under the joint law of i.i.d. size-biased negative-binomial BS degrees,
planar PPP `(P, N)` at rate `rate`, and the conditional Bernoulli overload failure kernel
`overloadFailKernel Ω k β` (`\label{eq:overload_failure}`, `\label{eq:overload_channel}`). -/
theorem overloadFailure_expected_capacity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) (wTotBar : ℝ) {a lu β : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlu : 0 < lu) (hβ : 0 ≤ β) {c α : ℝ} (hc : 0 < c)
    (hα : 0 ≤ α) :
    (∫ z : ((Fin k → ℕ) × Ω) × (Fin k → Bool),
        failureWeightedSumCapacity k (fun j ↦ if z.2 j then (1 : ℝ) else 0)
          (fun j ↦ userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
            (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1))))
        ∂(((Measure.pi fun _ : Fin k ↦
            ProbabilityTheory.natSizeBias (bsDegreeMeasure a k (lu / (rate : ℝ)))).prod P) ⊗ₘ
              overloadFailKernel Ω k β)) =
      wTotBar / ((k : ℝ) * lu) * overloadDegreeMoment a k (lu / (rate : ℝ)) (-β) *
        ∑ j ∈ Finset.Icc 1 k,
          ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hlam : 0 < lu / (rate : ℝ) := div_pos hlu hrate_pos
  let ν : Measure ℕ := ProbabilityTheory.natSizeBias (bsDegreeMeasure a k (lu / (rate : ℝ)))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_natSizeBias_bsDegreeMeasure ha hk hlam
  have hint_inv : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ))) ν := by
    have hInt_d := integrable_bsDegreeMeasure (k := k) ha hlam.le
    have hMean_d := integral_bsDegreeMeasure (k := k) ha hlam.le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂bsDegreeMeasure a k (lu / (rate : ℝ)) := by
      rw [hMean_d]; exact mul_pos hk_pos hlam
    exact integrable_inv_natSizeBias hInt_d hMean_pos wTotBar (rate : ℝ)
  have hint_cap (j : Fin k) :
      Integrable (fun z₁ : (Fin k → ℕ) × Ω ↦
          userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
            (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1))))
        ((Measure.pi fun _ : Fin k ↦ ν).prod P) := by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have h1j : Integrable (fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (Measure.pi fun _ : Fin k ↦ ν) := by
      have h1_map : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
          (Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
        rw [hmp.map_eq]; exact hint_inv
      exact (integrable_map_measure (g := fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
        Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp h1_map
    have h2j := integrable_logb_one_add_linkSNR P hPPP.measurable u₀ hc hα (j.1 + 1)
    simpa only [userChannelCapacity_apply] using h1j.mul_prod h2j
  unfold overloadFailKernel
  rw [integral_failureWeightedSumCapacity_compProd _ k _ _
      (fun z j ↦ overloadFailProb_mem_Icc hβ (z.1 j)) _ hint_cap]
  have hfactor (d : ℕ) (snr : ℝ) :
      (1 - overloadFailProb β d) * userChannelCapacity wTotBar (rate : ℝ) d snr =
        (wTotBar / (rate : ℝ) * (d : ℝ) ^ (-β - 1)) * Real.logb 2 (1 + snr) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [userChannelCapacity_apply, overloadFailProb_zero, Nat.cast_zero, mul_zero, div_zero,
        Real.zero_rpow (by linarith : -β - 1 ≠ 0)]
      ring
    · rw [userChannelCapacity_apply, overloadFailProb_of_pos β hd]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      rw [Real.rpow_sub_one hd_ne (-β)]
      ring
  have hterm (j : Fin k) :
      (∫ z₁ : (Fin k → ℕ) × Ω,
          (1 - overloadFailProb β (z₁.1 j)) *
            userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
              (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1)))
        ∂((Measure.pi fun _ : Fin k ↦ ν).prod P)) =
        (wTotBar / ((k : ℝ) * lu) * overloadDegreeMoment a k (lu / (rate : ℝ)) (-β)) *
          ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1))) ∂P := by
    simp_rw [hfactor]
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have heval_int :
        (∫ d : Fin k → ℕ, wTotBar / (rate : ℝ) * (d j : ℝ) ^ (-β - 1)
          ∂Measure.pi fun _ : Fin k ↦ ν) =
          ∫ d : ℕ, wTotBar / (rate : ℝ) * (d : ℝ) ^ (-β - 1) ∂ν := by
      calc
        (∫ d : Fin k → ℕ, wTotBar / (rate : ℝ) * (d j : ℝ) ^ (-β - 1)
            ∂Measure.pi fun _ : Fin k ↦ ν)
          = ∫ d : ℕ, wTotBar / (rate : ℝ) * (d : ℝ) ^ (-β - 1)
              ∂(Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
            rw [integral_map (measurable_pi_apply j).aemeasurable
              Measurable.of_discrete.aestronglyMeasurable]
        _ = ∫ d : ℕ, wTotBar / (rate : ℝ) * (d : ℝ) ^ (-β - 1) ∂ν := by rw [hmp.map_eq]
    rw [MeasureTheory.integral_prod_mul
        (f := fun d : Fin k → ℕ ↦ wTotBar / (rate : ℝ) * (d j : ℝ) ^ (-β - 1))
        (g := fun ω : Ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1)))),
      heval_int, integral_const_mul,
      show ν = ProbabilityTheory.natSizeBias (bsDegreeMeasure a k (lu / (rate : ℝ))) from rfl,
      integral_rpow_neg_beta_sub_one_natSizeBias ha hlam hβ]
    congr 1
    field_simp [hrate_pos.ne']
  simp_rw [hterm, ← Finset.mul_sum,
    sum_fin_succ_eq_sum_Icc k
      (fun m ↦ ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ m)) ∂P)]

/-- Repaired outage probability `{z | ∀ j, z.2 j = true}` under `k` independent size-biased
base-station degrees composed with `overloadDegreeFailKernel k β`, carrying the true exponent
`1 - β` inside `overloadDegreeMoment` (`\label{eq:overload_outage}`). -/
theorem overloadFailure_outage_prob {a lam β : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlam : 0 < lam) (hβ : 0 ≤ β) :
    ((Measure.pi fun _ : Fin k ↦ ProbabilityTheory.natSizeBias (bsDegreeMeasure a k lam)) ⊗ₘ
        overloadDegreeFailKernel k β).real
        {z : (Fin k → ℕ) × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} =
      (1 - 1 / ((k : ℝ) * lam) * overloadDegreeMoment a k lam (1 - β)) ^ k := by
  let ν : Measure ℕ := ProbabilityTheory.natSizeBias (bsDegreeMeasure a k lam)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_natSizeBias_bsDegreeMeasure ha hk hlam
  unfold overloadDegreeFailKernel
  rw [compProd_bernoulliFailKernel_all_true
      (Measure.pi fun _ : Fin k ↦ ν) k (fun d j ↦ overloadFailProb β (d j))
      (fun _ ↦ Measurable.of_discrete) (fun d j ↦ overloadFailProb_mem_Icc hβ (d j)),
    MeasureTheory.integral_fintype_prod_eq_pow (f := overloadFailProb β),
    Fintype.card_fin, integral_overloadFailProb_natSizeBias ha hk hlam hβ]

/-- Strict monotonicity of `overloadDegreeMoment a k lam s` in the exponent `s` for all `0 < a`,
`1 ≤ k`, and `0 < lam`. -/
theorem overloadDegreeMoment_strictMono {a lam : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlam : 0 < lam) :
    StrictMono (overloadDegreeMoment a k lam) := by
  intro s₁ s₂ hs
  rw [overloadDegreeMoment_apply, overloadDegreeMoment_apply]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 1) (fun m ↦ ?_) (fun m ↦ ?_) ?_
    (summable_overloadDegreeMoment_term ha hlam.le s₂)
  · rw [overloadDegreeMoment_term_eq ha hlam.le s₁ m]
    exact mul_nonneg measureReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s₁)
  · rw [overloadDegreeMoment_term_eq ha hlam.le s₁ m, overloadDegreeMoment_term_eq ha hlam.le s₂ m]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) hs.le) measureReal_nonneg
  · rw [overloadDegreeMoment_term_eq ha hlam.le s₁ 1, overloadDegreeMoment_term_eq ha hlam.le s₂ 1]
    have hmass_pos : 0 < (bsDegreeMeasure a k lam).real {2} := by
      rw [bsDegreeMeasure_real_singleton ha hlam.le 2]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkl_pos : 0 < (k : ℝ) * lam := mul_pos hk_pos hlam
      have hden_pos : 0 < (k : ℝ) * lam + a := by linarith
      have hg1 : 0 < Real.Gamma (((2 : ℕ) : ℝ) + a) := Real.Gamma_pos_of_pos (by positivity)
      have hg2 : 0 < Real.Gamma (((2 : ℕ) : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hg3 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have haa : 0 < a ^ a := Real.rpow_pos_of_pos ha a
      have hden_rpow : 0 < ((k : ℝ) * lam + a) ^ (a + ((2 : ℕ) : ℝ)) :=
        Real.rpow_pos_of_pos hden_pos _
      positivity
    have hrpow_lt : (((1 + 1 : ℕ) : ℝ) ^ s₁) < (((1 + 1 : ℕ) : ℝ) ^ s₂) := by
      push_cast; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
    exact mul_lt_mul_of_pos_left hrpow_lt hmass_pos

/-- For all `0 < a`, `1 ≤ k`, `0 < lam`, and `0 ≤ β`, the true overload outage probability under
`k` independent size-biased BS degrees is strictly smaller than the formula with `n ^ (-β)` printed
in `\label{eq:overload_outage}`. -/
theorem overloadFailure_outage_lt_paper {a lam β : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlam : 0 < lam) (hβ : 0 ≤ β) :
    ((Measure.pi fun _ : Fin k ↦ ProbabilityTheory.natSizeBias (bsDegreeMeasure a k lam)) ⊗ₘ
        overloadDegreeFailKernel k β).real
        {z : (Fin k → ℕ) × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} <
      (1 - 1 / ((k : ℝ) * lam) * overloadDegreeMoment a k lam (-β)) ^ k := by
  let ν : Measure ℕ := ProbabilityTheory.natSizeBias (bsDegreeMeasure a k lam)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_natSizeBias_bsDegreeMeasure ha hk hlam
  rw [overloadFailure_outage_prob ha hk hlam hβ]
  have hnonneg : 0 ≤ 1 - 1 / ((k : ℝ) * lam) * overloadDegreeMoment a k lam (1 - β) := by
    rw [← integral_overloadFailProb_natSizeBias ha hk hlam hβ]
    exact integral_nonneg fun d ↦ (overloadFailProb_mem_Icc hβ d).1
  have hmom_lt : overloadDegreeMoment a k lam (-β) < overloadDegreeMoment a k lam (1 - β) :=
    overloadDegreeMoment_strictMono ha hk hlam (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hinv_pos : 0 < 1 / ((k : ℝ) * lam) := one_div_pos.mpr (mul_pos hk_pos hlam)
  have hbase_lt :
      1 - 1 / ((k : ℝ) * lam) * overloadDegreeMoment a k lam (1 - β) <
        1 - 1 / ((k : ℝ) * lam) * overloadDegreeMoment a k lam (-β) := by
    linarith [mul_lt_mul_of_pos_left hmom_lt hinv_pos]
  exact pow_lt_pow_left₀ hbase_lt hnonneg (by omega)

/-- Concrete standing-parameter counterexample (`k = 1`, `a = bsDegreeShape 0 = 3.5`, `lam = 10`,
`β = 1`) witnessing that the true overload outage probability strictly differs from the `n ^ (-β)`
expression printed in `\label{eq:overload_outage}`. -/
theorem overloadFailure_outage_ne_paper :
    ((Measure.pi fun _ : Fin 1 ↦
        ProbabilityTheory.natSizeBias (bsDegreeMeasure (bsDegreeShape 0) 1 10)) ⊗ₘ
          overloadDegreeFailKernel 1 1).real
        {z : (Fin 1 → ℕ) × (Fin 1 → Bool) | ∀ j : Fin 1, z.2 j = true} ≠
      (1 - 1 / (((1 : ℕ) : ℝ) * 10) * overloadDegreeMoment (bsDegreeShape 0) 1 10 (-1)) ^ 1 :=
  (overloadFailure_outage_lt_paper (bsDegreeShape_pos 0) (le_refl 1) (by norm_num) zero_le_one).ne

end Papers.arxiv_2104_09823

end
