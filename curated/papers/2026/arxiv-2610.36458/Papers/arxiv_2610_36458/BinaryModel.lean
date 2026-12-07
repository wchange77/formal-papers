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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2610_36458.Basic
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Distributions.ConjugateDisintegration
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binary Beta--Bernoulli and Uniform--Bernoulli Models (`arXiv:2610.36458v1`)

This module formalizes the binary mean-estimation model, Beta--Bernoulli posterior factorization,
and coordinatewise independence and Beta--Binomial marginal laws from Section
`\label{sec:binary}` of Gaucher, Linder, Smith, Ullman, and Zakynthinou (`arXiv:2610.36458v1`),
under standard Lean axioms.

## Main declarations

- **Setup**: `betaPriorMeasure`, `betaMeasure_one_one_eq_uniformMeasure`, `bernoulliVecMeasure`,
  `binarySampleKernel`, `binaryJointMeasure`, `binaryMeanMarginal`, `binaryAccuracy`,
  `binaryOutExpectation`, `binaryInExpectation`, `norm_sq_le_of_coord_abs_le`,
  `abs_sub_le_one_of_mem_Icc`.
- **Posterior**: `binaryCoordCount`, `binaryPosteriorMean`, `binaryPosteriorKernel`,
  `abs_sampleMean_boolVec_sub_binaryPosteriorMean_coord_le`,
  `map_swap_betaPrior_compProd_binarySampleKernel`, `iIndepFun_binaryPriorSample_coords`,
  `hasLaw_binaryCoordCount`, `iIndepFun_binaryCoordCount`, `integral_binaryJoint_eq_posterior`,
  `ae_mem_Icc_binaryJointMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Beta--Bernoulli and Uniform--Bernoulli setups (`def:binary-setup`) -/

section Setup

/-- Product $\mathrm{Beta}(\kappa, \kappa)^{\otimes d}$ prior on $\mathbb{R}^d$. -/
@[expose] noncomputable def betaPriorMeasure (d : ℕ) (κ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ betaMeasure κ κ).map (WithLp.toLp 2)
/-- Unfolding formula for `betaPriorMeasure`. -/
lemma betaPriorMeasure_def (d : ℕ) (κ : ℝ) : betaPriorMeasure d κ =
    (Measure.pi fun _ : Fin d ↦ betaMeasure κ κ).map (WithLp.toLp 2) := rfl
/-- At shape $\kappa = 1$, `betaMeasure 1 1` coincides with the uniform law on $[0, 1]$. -/
theorem betaMeasure_one_one_eq_uniformMeasure :
    betaMeasure 1 1 = TauCeti.Probability.uniformMeasure 0 1 :=
  TauCeti.Probability.betaMeasure_one_one
/-- For $\kappa = 1$, `betaPriorMeasure d 1` equals the product uniform law on $[0, 1]^d$. -/
theorem betaPriorMeasure_one_eq_uniform (d : ℕ) : betaPriorMeasure d 1 =
    (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map (WithLp.toLp 2) := by
  simp only [betaPriorMeasure_def, betaMeasure_one_one_eq_uniformMeasure]
/-- For $\kappa > 0$, `betaPriorMeasure d κ` is a probability measure. -/
lemma isProbabilityMeasure_betaPriorMeasure (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    IsProbabilityMeasure (betaPriorMeasure d κ) := by
  let _ := isProbabilityMeasureBeta hκ hκ; rw [betaPriorMeasure_def]; infer_instance
/-- Under `betaPriorMeasure d κ` ($\kappa > 0$), coordinates lie in $(0, 1)$ almost surely. -/
lemma ae_mem_Ioo_betaPriorMeasure (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ p ∂betaPriorMeasure d κ, ∀ j : Fin d, p j ∈ Set.Ioo (0 : ℝ) 1 := by
  let _ := isProbabilityMeasureBeta hκ hκ
  have hs : {p : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, p j ∈ Set.Ioo (0 : ℝ) 1} =
      ⋂ j : Fin d, (fun p : EuclideanSpace ℝ (Fin d) ↦ p j) ⁻¹' Set.Ioo (0 : ℝ) 1 := by ext; simp
  rw [betaPriorMeasure_def, ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable (hs ▸
    MeasurableSet.iInter fun j ↦ measurableSet_Ioo.preimage
      (PiLp.continuous_apply 2 _ j).measurable), ae_all_iff]
  exact fun j ↦ (measurePreserving_eval (fun _ ↦ betaMeasure κ κ) j).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_mem_Ioo_betaMeasure κ κ)
/-- Under `betaPriorMeasure d κ` ($\kappa > 0$), coordinates lie in $[0, 1]$ almost surely. -/
lemma ae_mem_Icc_betaPriorMeasure (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ p ∂betaPriorMeasure d κ, ∀ j : Fin d, p j ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_mem_Ioo_betaPriorMeasure d hκ] with p hp j
  exact ⟨(hp j).1.le, (hp j).2.le⟩

/-- Product Bernoulli distribution $\mathrm{Bern}(p)$ on $\{0, 1\}^d$ (clamped to $[0, 1]$). -/
@[expose] noncomputable def bernoulliVecMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin d → Bool) :=
  Measure.pi fun j : Fin d ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (p j))
/-- Unfolding formula for `bernoulliVecMeasure`. -/
lemma bernoulliVecMeasure_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : bernoulliVecMeasure p =
    Measure.pi fun j : Fin d ↦
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (p j)) := rfl
/-- `bernoulliVecMeasure p` is always a probability measure. -/
instance isProbabilityMeasure_bernoulliVecMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (bernoulliVecMeasure p) := by rw [bernoulliVecMeasure_def]; infer_instance
/-- Measurability of `p ↦ bernoulliVecMeasure p`. -/
lemma measurable_bernoulliVecMeasure {d : ℕ} : Measurable (bernoulliVecMeasure (d := d)) := by
  let ν : EuclideanSpace ℝ (Fin d) → Fin d → ProbabilityMeasure Bool := fun p j ↦
    ⟨bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (p j)), inferInstance⟩
  rw [show (bernoulliVecMeasure (d := d)) = fun p ↦ (ProbabilityMeasure.pi (ν p)).toMeasure from
    funext fun p ↦ by ext s; rw [bernoulliVecMeasure_def, ProbabilityMeasure.toMeasure_pi]; rfl]
  exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure (fun j p ↦ ν p j) fun j ↦
    (Measurable.bernoulliMeasure measurable_const measurable_const
      (continuous_projIcc.measurable.comp (PiLp.continuous_apply 2 _ j).measurable)).subtype_mk

/-- i.i.d. sample kernel $p \mapsto \mathrm{Bern}(p)^{\otimes n}$. -/
@[expose] noncomputable def binarySampleKernel (n d : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (Fin n → (Fin d → Bool)) where
  toFun p := Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p
  measurable' := by
    let ν : EuclideanSpace ℝ (Fin d) → ProbabilityMeasure (Fin d → Bool) :=
      fun p ↦ ⟨bernoulliVecMeasure p, inferInstance⟩
    rw [show (fun p : EuclideanSpace ℝ (Fin d) ↦ Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p)
      = fun p ↦ (ProbabilityMeasure.pi fun _ : Fin n ↦ ν p).toMeasure from
      funext fun p ↦ by ext s; rw [ProbabilityMeasure.toMeasure_pi]; rfl]
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure ν
      measurable_bernoulliVecMeasure.subtype_mk
/-- Unfolding formula for `binarySampleKernel`. -/
lemma binarySampleKernel_def (n d : ℕ) : binarySampleKernel n d =
    ⟨fun p ↦ Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p,
      (binarySampleKernel n d).measurable'⟩ := rfl
/-- Pointwise evaluation of `binarySampleKernel`. -/
@[simp, grind =] lemma binarySampleKernel_apply (n d : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    binarySampleKernel n d p = Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p := rfl
/-- `binarySampleKernel n d` is a Markov kernel. -/
instance isMarkovKernel_binarySampleKernel (n d : ℕ) : IsMarkovKernel (binarySampleKernel n d) :=
  ⟨fun p ↦ by rw [binarySampleKernel_apply]; infer_instance⟩

/-- Full 3-stage Markov joint law of $(P, X, A)$ in the Beta--Bernoulli setup. -/
@[expose] noncomputable def binaryJointMeasure (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) :
    Measure ((EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)) :=
  (betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d) ⊗ₘ (A.comap Prod.snd measurable_snd)
/-- Unfolding formula for `binaryJointMeasure`. -/
lemma binaryJointMeasure_def (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) :
    binaryJointMeasure n d κ A =
      (betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d) ⊗ₘ (A.comap Prod.snd measurable_snd) := rfl
/-- For $\kappa > 0$, `binaryJointMeasure n d κ A` is a probability measure. -/
lemma isProbabilityMeasure_binaryJointMeasure (n d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    IsProbabilityMeasure (binaryJointMeasure n d κ A) := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ; rw [binaryJointMeasure_def]
  exact isProbabilityMeasure_markovJoint (betaPriorMeasure d κ) (binarySampleKernel n d) A
/-- Marginal law of the dataset $X$ under the Beta--Bernoulli prior. -/
@[expose] noncomputable def binaryMeanMarginal (n d : ℕ) (κ : ℝ) :
    Measure (Fin n → (Fin d → Bool)) := (betaPriorMeasure d κ).bind (binarySampleKernel n d)
/-- Unfolding formula for `binaryMeanMarginal`. -/
lemma binaryMeanMarginal_def (n d : ℕ) (κ : ℝ) :
    binaryMeanMarginal n d κ = (betaPriorMeasure d κ).bind (binarySampleKernel n d) := rfl
/-- For $\kappa > 0$, `binaryMeanMarginal n d κ` is a probability measure. -/
lemma isProbabilityMeasure_binaryMeanMarginal (n d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    IsProbabilityMeasure (binaryMeanMarginal n d κ) := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ; rw [binaryMeanMarginal_def]; infer_instance
/-- Accuracy hypothesis $\Pr(\|A - P\| \le \alpha\sqrt{d}) \ge 2 / 3$ (`def:binary-setup`). -/
@[expose] def binaryAccuracy (n d : ℕ) (α κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) : Prop :=
  (2 / 3 : ℝ) ≤ (binaryJointMeasure n d κ A).real {q | ‖q.2 - q.1.1‖ ≤ α * √d}
/-- Unfolding formula for `binaryAccuracy`. -/
lemma binaryAccuracy_def (n d : ℕ) (α κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) :
    binaryAccuracy n d α κ A ↔
      (2 / 3 : ℝ) ≤ (binaryJointMeasure n d κ A).real {q | ‖q.2 - q.1.1‖ ≤ α * √d} := Iff.rfl
/-- Characterization of `binaryAccuracy`. -/
@[simp, grind =] lemma binaryAccuracy_iff (n d : ℕ) (α κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) :
    binaryAccuracy n d α κ A ↔
      (2 / 3 : ℝ) ≤ (binaryJointMeasure n d κ A).real {q | ‖q.2 - q.1.1‖ ≤ α * √d} := Iff.rfl

/-- Expected test functional under the binary $\mathrm{OUT}$ experiment. -/
@[expose] noncomputable def binaryOutExpectation (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p, ∫ x, ∫ z, ∫ a, F p z a ∂(A x) ∂(bernoulliVecMeasure p) ∂(binarySampleKernel n d p)
    ∂(betaPriorMeasure d κ)
/-- Unfolding formula for `binaryOutExpectation`. -/
lemma binaryOutExpectation_def (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → ℝ) :
    binaryOutExpectation n d κ A F = ∫ p, ∫ x, ∫ z, ∫ a, F p z a ∂(A x)
      ∂(bernoulliVecMeasure p) ∂(binarySampleKernel n d p) ∂(betaPriorMeasure d κ) := rfl
/-- `binaryOutExpectation` expressed directly in the iterated form of `replaceOne_integral_le`. -/
theorem binaryOutExpectation_eq_iterated (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → ℝ) :
    binaryOutExpectation n d κ A F = ∫ p, ∫ x, ∫ z, ∫ a, F p z a ∂(A x) ∂(bernoulliVecMeasure p)
      ∂(Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p) ∂(betaPriorMeasure d κ) := rfl
/-- Expected test functional under the binary $\mathrm{IN}$ experiment. -/
@[expose] noncomputable def binaryInExpectation (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p, ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F p (x i) a ∂(A x))
    ∂(binarySampleKernel n d p) ∂(betaPriorMeasure d κ)
/-- Unfolding formula for `binaryInExpectation`. -/
lemma binaryInExpectation_def (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → ℝ) :
    binaryInExpectation n d κ A F = ∫ p, ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F p (x i) a ∂(A x))
      ∂(binarySampleKernel n d p) ∂(betaPriorMeasure d κ) := rfl
/-- `binaryInExpectation` expressed directly in the iterated form of `replaceOne_integral_le`. -/
theorem binaryInExpectation_eq_iterated (n d : ℕ) (κ : ℝ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → ℝ) :
    binaryInExpectation n d κ A F = ∫ p, ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F p (x i) a ∂(A x))
      ∂(Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p) ∂(betaPriorMeasure d κ) := rfl
/-- For bounded measurable $F$, `binaryInExpectation` equals the average integral over
`binaryJointMeasure`. -/
theorem binaryInExpectation_eq_integral_binaryJointMeasure {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    {F : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hF_meas : ∀ p z, Measurable fun a ↦ F p z a) (hF_bdd : ∀ p z a, |F p z a| ≤ L)
    (hAvg_int : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
        EuclideanSpace ℝ (Fin d) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F q.1.1 (q.1.2 i) q.2)
      (binaryJointMeasure n d κ A)) :
    binaryInExpectation n d κ A F =
      ∫ q, ((n : ℝ)⁻¹ * ∑ i : Fin n, F q.1.1 (q.1.2 i) q.2) ∂(binaryJointMeasure n d κ A) := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  rw [binaryInExpectation_def, binaryJointMeasure_def,
    integral_markovJoint (betaPriorMeasure d κ) (binarySampleKernel n d) A hAvg_int]
  refine integral_congr_ae (ae_of_all _ fun p ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  have hInt (i : Fin n) : Integrable (fun a ↦ F p (x i) a) (A x) := Integrable.of_bound
    (hF_meas p (x i)).aestronglyMeasurable L (ae_of_all _ fun a ↦ by simpa using hF_bdd p (x i) a)
  dsimp only; rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hInt i]

/-- Bound on squared Euclidean norm from a uniform coordinatewise absolute-value bound. -/
lemma norm_sq_le_of_coord_abs_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hu : ∀ j, |u j| ≤ c) : ‖u‖ ^ 2 ≤ d * c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun j _ ↦ show ‖u j‖ ^ 2 ≤ c ^ 2 by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu j) 2).trans_eq (by simp)

/-- Distance between two points in $[0, 1]$ is at most $1$. -/
lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

end Setup

/-! ### Binary Beta posterior and coordinatewise factorization (`clm:binary-posterior`) -/

section Posterior

private def colCount {n : ℕ} (c : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ c i = true).card
private lemma prod_singleton_pi {ι α : Type*} (y : ι → α) :
    ({y} : Set (ι → α)) = Set.univ.pi fun i ↦ {y i} := by ext z; simp [funext_iff]
private lemma measurable_coord_pair {n d : ℕ} (j : Fin d) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) ↦
      (q.1 j, fun i ↦ q.2 i j)) :=
  ((PiLp.continuous_apply 2 _ j).measurable.comp measurable_fst).prodMk
    ((Measurable.of_discrete (f := fun x : Fin n → (Fin d → Bool) ↦ fun i ↦ x i j)).comp
      measurable_snd)

/-- Number of `true` entries in coordinate $j$ of dataset $x \in (\{0, 1\}^d)^n$. -/
@[expose] def binaryCoordCount {n d : ℕ} (x : Fin n → (Fin d → Bool)) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i j = true).card
/-- Unfolding formula for `binaryCoordCount`. -/
lemma binaryCoordCount_def {n d : ℕ} (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    binaryCoordCount x j = (Finset.univ.filter fun i : Fin n ↦ x i j = true).card := rfl
/-- Coordinate count never exceeds the sample size $n$. -/
lemma binaryCoordCount_le {n d : ℕ} (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    binaryCoordCount x j ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
/-- Relation between `sampleMean` of `boolVec` and `binaryCoordCount`. -/
lemma sampleMean_boolVec_apply {n d : ℕ} (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    (sampleMean fun i ↦ boolVec (x i)) j = (n : ℝ)⁻¹ * (binaryCoordCount x j : ℝ) := by
  rw [sampleMean_apply]; congr 1; simp_rw [boolVec_apply, Finset.sum_boole, binaryCoordCount_def]
/-- Posterior mean $\bar{p}_\kappa(x)_j = \frac{\kappa + n\bar{x}_j}{2\kappa + n}$. -/
@[expose] noncomputable def binaryPosteriorMean {n d : ℕ} (κ : ℝ)
    (x : Fin n → (Fin d → Bool)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (κ + (binaryCoordCount x j : ℝ)) / (2 * κ + n)
/-- Unfolding formula for `binaryPosteriorMean`. -/
lemma binaryPosteriorMean_def {n d : ℕ} (κ : ℝ) (x : Fin n → (Fin d → Bool)) :
    binaryPosteriorMean κ x =
      WithLp.toLp 2 fun j ↦ (κ + (binaryCoordCount x j : ℝ)) / (2 * κ + n) := rfl
/-- Coordinate evaluation of `binaryPosteriorMean`. -/
@[simp, grind =] lemma binaryPosteriorMean_apply {n d : ℕ} (κ : ℝ)
    (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    (binaryPosteriorMean κ x) j = (κ + (binaryCoordCount x j : ℝ)) / (2 * κ + n) := rfl
/-- For $\kappa > 0$, every coordinate of `binaryPosteriorMean κ x` lies strictly in $(0, 1)$. -/
lemma binaryPosteriorMean_mem_Ioo {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    (binaryPosteriorMean κ x) j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk_le : (binaryCoordCount x j : ℝ) ≤ n := Nat.cast_le.mpr (binaryCoordCount_le x j)
  have hden : 0 < 2 * κ + n := by positivity
  rw [binaryPosteriorMean_apply]
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩
/-- For $\kappa > 0$, every coordinate of `binaryPosteriorMean κ x` lies in $[0, 1]$. -/
lemma binaryPosteriorMean_mem_Icc {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    (binaryPosteriorMean κ x) j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(binaryPosteriorMean_mem_Ioo hκ x j).1.le, (binaryPosteriorMean_mem_Ioo hκ x j).2.le⟩
/-- Measurability of `binaryPosteriorMean κ`. -/
lemma measurable_binaryPosteriorMean {n d : ℕ} (κ : ℝ) :
    Measurable (binaryPosteriorMean (n := n) (d := d) κ) := Measurable.of_discrete

/-- Coordinate formula for $\bar{x} - \bar{p}_\kappa(x)$ ($\kappa \ge 0$, $n > 0$). -/
lemma sampleMean_boolVec_sub_binaryPosteriorMean_apply {n d : ℕ} (hn : 0 < n) {κ : ℝ}
    (hκ : 0 ≤ κ) (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    (sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x) j =
      κ * (2 * (binaryCoordCount x j : ℝ) - n) / (n * (2 * κ + n)) := by
  rw [PiLp.sub_apply, sampleMean_boolVec_apply, binaryPosteriorMean_apply]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : 2 * κ + n ≠ 0 := by positivity
  field_simp [hn_ne, hden]; ring

/-- Coordinatewise bound on $\bar{x} - \bar{p}_\kappa(x)$ for $n > 0$ and $\kappa \ge 0$. -/
lemma abs_sampleMean_boolVec_sub_binaryPosteriorMean_coord_le {n d : ℕ} (hn : 0 < n)
    {κ : ℝ} (hκ : 0 ≤ κ) (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    |(sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x) j| ≤ κ / (2 * κ + n) := by
  have hk_le : (binaryCoordCount x j : ℝ) ≤ n := Nat.cast_le.mpr (binaryCoordCount_le x j)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hden : 0 < 2 * κ + n := by positivity
  have habs : |2 * (binaryCoordCount x j : ℝ) - n| ≤ n :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (binaryCoordCount x j)], by linarith⟩
  rw [sampleMean_boolVec_sub_binaryPosteriorMean_apply hn hκ, abs_div, abs_mul, abs_of_nonneg hκ,
    abs_of_pos (mul_pos hn_pos hden)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs hκ) (by positivity)).trans_eq
    (by field_simp [hn_pos.ne'])
/-- Deterministic bound $\|\bar{x} - \bar{p}_\kappa(x)\| \le \frac{\kappa\sqrt{d}}{2\kappa+n}$. -/
lemma norm_sampleMean_boolVec_sub_binaryPosteriorMean_le {n d : ℕ} (hn : 0 < n)
    {κ : ℝ} (hκ : 0 ≤ κ) (x : Fin n → (Fin d → Bool)) :
    ‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ≤ κ * √d / (2 * κ + n) := by
  have hden : 0 < 2 * κ + n := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ((norm_sq_le_of_coord_abs_le
    (abs_sampleMean_boolVec_sub_binaryPosteriorMean_coord_le hn hκ x)).trans_eq ?_)
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
/-- Corollary $\|\bar{x} - \bar{p}_\kappa(x)\| \le \kappa\sqrt{d}/n$ for $n > 0, \kappa \ge 0$. -/
lemma norm_sampleMean_boolVec_sub_binaryPosteriorMean_le_div_n {n d : ℕ} (hn : 0 < n)
    {κ : ℝ} (hκ : 0 ≤ κ) (x : Fin n → (Fin d → Bool)) :
    ‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ≤ κ * √d / n :=
  (norm_sampleMean_boolVec_sub_binaryPosteriorMean_le hn hκ x).trans <| by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; gcongr; linarith

/-- Product Beta posterior kernel
$x \mapsto \bigotimes_{j=1}^d \mathrm{Beta}(\kappa + k_j, \kappa + n - k_j)$. -/
@[expose] noncomputable def binaryPosteriorKernel (n d : ℕ) (κ : ℝ) :
    Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := (Measure.pi fun j : Fin d ↦ betaMeasure (κ + binaryCoordCount x j)
    (κ + ((n - binaryCoordCount x j : ℕ) : ℝ))).map (WithLp.toLp 2)
  measurable' := Measurable.of_discrete
/-- Unfolding formula for `binaryPosteriorKernel`. -/
lemma binaryPosteriorKernel_def (n d : ℕ) (κ : ℝ) : binaryPosteriorKernel n d κ =
    ⟨fun x ↦ (Measure.pi fun j : Fin d ↦ betaMeasure (κ + binaryCoordCount x j)
      (κ + ((n - binaryCoordCount x j : ℕ) : ℝ))).map (WithLp.toLp 2),
      Measurable.of_discrete⟩ := rfl
/-- Pointwise evaluation of `binaryPosteriorKernel`. -/
@[simp, grind =] lemma binaryPosteriorKernel_apply (n d : ℕ) (κ : ℝ)
    (x : Fin n → (Fin d → Bool)) : binaryPosteriorKernel n d κ x =
    (Measure.pi fun j : Fin d ↦ betaMeasure (κ + binaryCoordCount x j)
      (κ + ((n - binaryCoordCount x j : ℕ) : ℝ))).map (WithLp.toLp 2) := rfl
/-- For $\kappa > 0$, `binaryPosteriorKernel n d κ` is a Markov kernel. -/
lemma isMarkovKernel_binaryPosteriorKernel (n d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    IsMarkovKernel (binaryPosteriorKernel n d κ) :=
  ⟨fun x ↦ by
    let _ (j : Fin d) : IsProbabilityMeasure (betaMeasure (κ + binaryCoordCount x j)
        (κ + ((n - binaryCoordCount x j : ℕ) : ℝ))) := isProbabilityMeasureBeta
      (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
    rw [binaryPosteriorKernel_apply]; infer_instance⟩

private lemma prod_bernoulli_singleton_eq_clampedBinomial (n : ℕ) (t : ℝ) (c : Fin n → Bool) :
    (∏ i : Fin n, bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one t) {c i}) =
      ((n.choose (colCount c) : ℝ≥0∞))⁻¹ * clampedBinomialKernel n t {colCount c} := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ c i = true
  let k := S.card; let u : ℝ := (Set.projIcc 0 1 zero_le_one t : ℝ)
  have hu0 : 0 ≤ u := (Set.projIcc 0 1 zero_le_one t).2.1
  have hu1 : u ≤ 1 := (Set.projIcc 0 1 zero_le_one t).2.2
  have hk_le : k ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have hc : Sᶜ.card = n - k := by
    have h := Finset.card_add_card_compl S; rw [Fintype.card_fin] at h; omega
  have hfac (i : Fin n) : bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one t) {c i} =
      ENNReal.ofReal (if c i = true then u else 1 - u) := by
    rw [← ofReal_measureReal]; cases c i <;> simp [u]
  have hbin : clampedBinomialKernel n t {k} =
      ENNReal.ofReal ((n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k)) := by
    rw [clampedBinomialKernel_apply, ← ofReal_measureReal, binomial_real_singleton]
  have hch : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_le
  change _ = ((n.choose k : ℝ≥0∞))⁻¹ * clampedBinomialKernel n t {k}
  simp_rw [hfac]
  rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl (fun i hi ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h]), Finset.prod_const,
    Finset.prod_congr rfl (fun i hi ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [S] using hi)]), Finset.prod_const, hc,
    ← ENNReal.ofReal_pow hu0, ← ENNReal.ofReal_pow (sub_nonneg.mpr hu1),
    ← ENNReal.ofReal_mul (pow_nonneg hu0 k), hbin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hch, ← ENNReal.ofReal_mul (inv_nonneg.mpr hch.le)]
  congr 1; field_simp [hch.ne']

/-- Exact Beta--Bernoulli Bayesian posterior disintegration (`clm:binary-posterior`): for
$\kappa > 0$, reversing the prior-data joint law yields the marginal dataset law composed with
`binaryPosteriorKernel n d κ`. -/
theorem map_swap_betaPrior_compProd_binarySampleKernel (n d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d).map Prod.swap =
      binaryMeanMarginal n d κ ⊗ₘ binaryPosteriorKernel n d κ := by
  let _ := isProbabilityMeasureBeta hκ hκ; let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  let _ := isMarkovKernel_binaryPosteriorKernel n d hκ
  let _ := TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure hκ hκ n
  let _ := isMarkovKernel_betaBinomialPosteriorKernel n hκ hκ
  rw [map_swap_compProd_eq_compProd_iff]; intro x A₀ hA₀
  let w : Fin d → ℝ≥0∞ := fun j ↦ ((n.choose (binaryCoordCount x j) : ℝ≥0∞))⁻¹
  let f : Fin d → ℝ → ℝ≥0∞ := fun j t ↦ w j * clampedBinomialKernel n t {binaryCoordCount x j}
  have hf_meas (j : Fin d) : Measurable (f j) :=
    measurable_const.mul ((clampedBinomialKernel n).measurable_coe (measurableSet_singleton _))
  have hsing (q : Fin d → ℝ) :
      binarySampleKernel n d (WithLp.toLp 2 q) {x} = ∏ j : Fin d, f j (q j) := by
    rw [binarySampleKernel_apply, prod_singleton_pi, Measure.pi_pi]
    have hrow (i : Fin n) : bernoulliVecMeasure (WithLp.toLp 2 q) {x i} = ∏ j : Fin d,
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q j)) {x i j} := by
      rw [bernoulliVecMeasure_def, prod_singleton_pi, Measure.pi_pi]
    simp_rw [hrow]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ ↦
      prod_bernoulli_singleton_eq_clampedBinomial n (q j) (fun i ↦ x i j)
  let c : Fin d → ℝ≥0∞ :=
    fun j ↦ w j * TauCeti.Probability.betaBinomialMeasure n κ κ {binaryCoordCount x j}
  let νp : Fin d → Measure ℝ := fun j ↦
    betaMeasure (κ + binaryCoordCount x j) (κ + ((n - binaryCoordCount x j : ℕ) : ℝ))
  have hfactor (S : Set (Fin d → ℝ)) (hS : MeasurableSet S) :
      (∫⁻ q in S, ∏ j : Fin d, f j (q j) ∂Measure.pi fun _ : Fin d ↦ betaMeasure κ κ) =
        (∏ j : Fin d, c j) * (Measure.pi νp) S := by
    have hc_top (j : Fin d) : c j ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (binaryCoordCount_le x j)).ne')) (measure_ne_top _ _)
    have hfac_eq (j : Fin d) : (betaMeasure κ κ).withDensity (f j) = c j • νp j := by
      ext B hB
      have hconj := (map_swap_compProd_eq_compProd_iff.mp
        (map_swap_compProd_betaMeasure_clampedBinomialKernel n hκ hκ)) (binaryCoordCount x j) hB
      rw [betaBinomialPosteriorKernel_apply_of_le κ κ (binaryCoordCount_le x j)] at hconj
      rw [withDensity_apply _ hB, smul_apply, smul_eq_mul]
      change (∫⁻ t in B, w j * clampedBinomialKernel n t {binaryCoordCount x j}
        ∂betaMeasure κ κ) = c j * νp j B
      rw [lintegral_const_mul _ ((clampedBinomialKernel n).measurable_coe
        (measurableSet_singleton _)), hconj]; dsimp only [c, νp]; ring
    have _ (j : Fin d) : IsProbabilityMeasure (νp j) := isProbabilityMeasureBeta
      (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
    have _ (j : Fin d) : IsFiniteMeasure (c j • νp j) :=
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact (hc_top j).lt_top⟩
    have _ (j : Fin d) : SigmaFinite ((betaMeasure κ κ).withDensity (f j)) := by
      rw [hfac_eq j]; infer_instance
    rw [← withDensity_apply _ hS, ← TauCeti.pi_withDensity _ hf_meas]; simp_rw [hfac_eq]
    rw [show Measure.pi (fun j ↦ c j • νp j) = (∏ j : Fin d, c j) • Measure.pi νp from
        Measure.pi_eq fun T _ ↦ by simp [Measure.pi_pi, Finset.prod_mul_distrib],
      smul_apply, smul_eq_mul]
  have hLHS (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A) :
      (∫⁻ p in A, binarySampleKernel n d p {x} ∂betaPriorMeasure d κ) =
        (∏ j : Fin d, c j) * binaryPosteriorKernel n d κ x A := by
    let A' : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' A
    have hA' : MeasurableSet A' := (WithLp.measurable_toLp 2 _) hA
    rw [betaPriorMeasure_def, ← lintegral_indicator hA, lintegral_map
      (((binarySampleKernel n d).measurable_coe (measurableSet_singleton x)).indicator hA)
      (WithLp.measurable_toLp 2 _)]
    have hInd (q : Fin d → ℝ) : A.indicator (fun p ↦ binarySampleKernel n d p {x})
        (WithLp.toLp 2 q) = A'.indicator (fun q ↦ ∏ j : Fin d, f j (q j)) q := by
      by_cases hq : WithLp.toLp 2 q ∈ A
      · simp only [A', Set.mem_preimage, hq, Set.indicator_of_mem]; exact hsing q
      · simp only [A', Set.mem_preimage, hq, not_false_eq_true, Set.indicator_of_notMem]
    rw [lintegral_congr hInd, lintegral_indicator hA', hfactor A' hA', binaryPosteriorKernel_apply,
      Measure.map_apply (WithLp.measurable_toLp 2 _) hA]
  have hMarg : binaryMeanMarginal n d κ {x} = ∏ j : Fin d, c j := by
    rw [binaryMeanMarginal_def, Measure.bind_apply (measurableSet_singleton x)
      (binarySampleKernel n d).aemeasurable, ← setLIntegral_univ]
    have hU := hLHS Set.univ MeasurableSet.univ
    rwa [measure_univ (μ := binaryPosteriorKernel n d κ x), mul_one] at hU
  rw [hLHS A₀ hA₀, hMarg]

private def coordSplitEquiv (n d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ≃ᵐ (Fin d → ℝ × (Fin n → Bool)) where
  toFun q j := (q.1 j, fun i ↦ q.2 i j)
  invFun w := (WithLp.toLp 2 fun j ↦ (w j).1, fun i j ↦ (w j).2 i)
  left_inv q := by ext <;> rfl
  right_inv w := by ext <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_coord_pair j
  measurable_invFun := ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
    measurable_fst.comp (measurable_pi_apply j))).prodMk (measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_pi_apply j)))

private noncomputable def boolColKernel (n : ℕ) : Kernel ℝ (Fin n → Bool) where
  toFun t := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one t)
  measurable' := by
    let ν : ℝ → ProbabilityMeasure Bool :=
      fun t ↦ ⟨bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one t), inferInstance⟩
    rw [show (fun t : ℝ ↦ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false
        (Set.projIcc 0 1 zero_le_one t)) =
      fun t ↦ (ProbabilityMeasure.pi fun _ : Fin n ↦ ν t).toMeasure
      from funext fun t ↦ by ext s; rw [ProbabilityMeasure.toMeasure_pi]; rfl]
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure ν
      ((Measurable.bernoulliMeasure measurable_const measurable_const
        continuous_projIcc.measurable).subtype_mk)
private lemma isMarkovKernel_boolColKernel (n : ℕ) : IsMarkovKernel (boolColKernel n) :=
  ⟨fun t ↦ by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

private lemma map_binarySampleKernel_transpose (n d : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    (binarySampleKernel n d p).map (fun x : Fin n → (Fin d → Bool) ↦ fun j i ↦ x i j) =
      Measure.pi fun j : Fin d ↦ boolColKernel n (p j) := by
  let _ := isMarkovKernel_boolColKernel n; refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    show (fun x : Fin n → (Fin d → Bool) ↦ fun j i ↦ x i j) ⁻¹' {y} = {fun i j ↦ y j i} by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]; exact forall_comm,
    binarySampleKernel_apply, prod_singleton_pi, Measure.pi_pi, prod_singleton_pi, Measure.pi_pi]
  have hrow (i : Fin n) : bernoulliVecMeasure p {fun j ↦ y j i} = ∏ j : Fin d,
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (p j)) {y j i} := by
    rw [bernoulliVecMeasure_def, prod_singleton_pi, Measure.pi_pi]
  simp_rw [hrow]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦ by
    change _ = (Measure.pi _) {y j}; rw [prod_singleton_pi, Measure.pi_pi]

private lemma map_coordSplitEquiv_betaPrior_compProd_binarySampleKernel (n d : ℕ) {κ : ℝ}
    (hκ : 0 < κ) :
    (betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d).map (coordSplitEquiv n d) =
      Measure.pi fun _ : Fin d ↦ (betaMeasure κ κ ⊗ₘ boolColKernel n) := by
  let _ := isProbabilityMeasureBeta hκ hκ; let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isMarkovKernel_boolColKernel n; symm; refine Measure.pi_eq fun S hS ↦ ?_; symm
  rw [Measure.map_apply (coordSplitEquiv n d).measurable (MeasurableSet.univ_pi hS),
    Measure.compProd_apply ((coordSplitEquiv n d).measurable (MeasurableSet.univ_pi hS)),
    betaPriorMeasure_def, lintegral_map (Kernel.measurable_kernel_prodMk_left
      ((coordSplitEquiv n d).measurable (MeasurableSet.univ_pi hS))) (WithLp.measurable_toLp 2 _)]
  have hinner (q : Fin d → ℝ) :
      binarySampleKernel n d (WithLp.toLp 2 q)
          (Prod.mk (WithLp.toLp 2 q) ⁻¹' (coordSplitEquiv n d ⁻¹' Set.univ.pi S)) =
        ∏ j : Fin d, boolColKernel n (q j) (Prod.mk (q j) ⁻¹' S j) := by
    have hpre : Prod.mk (WithLp.toLp 2 q) ⁻¹' (coordSplitEquiv n d ⁻¹' Set.univ.pi S) =
        (fun x : Fin n → (Fin d → Bool) ↦ fun j i ↦ x i j) ⁻¹'
          Set.univ.pi fun j ↦ Prod.mk (q j) ⁻¹' S j := by ext x; simp [coordSplitEquiv, Set.mem_pi]
    rw [hpre, ← Measure.map_apply Measurable.of_discrete
        (MeasurableSet.univ_pi fun j ↦ measurable_prodMk_left (hS j)),
      map_binarySampleKernel_transpose, Measure.pi_pi]
  simp_rw [hinner]; rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun j ↦
    (boolColKernel n).measurable_kernel_prodMk_left (hS j)]
  exact Finset.prod_congr rfl fun j _ ↦ Measure.compProd_apply (hS j)

/-- Joint coordinate tuples `(p j, fun i ↦ x i j)` (and functions thereof) are mutually
independent across `j : Fin d` under `betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d`. -/
theorem iIndepFun_binaryPriorSample_coords {n d : ℕ} {κ : ℝ} (hκ : 0 < κ) {β : Type*}
    [MeasurableSpace β] (f : Fin d → ℝ × (Fin n → Bool) → β) (hf : ∀ j, Measurable (f j)) :
    iIndepFun (fun j (q : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ↦
        f j (q.1 j, fun i ↦ q.2 i j)) (betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d) := by
  let _ := isProbabilityMeasureBeta hκ hκ; let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isMarkovKernel_boolColKernel n
  let μJoint := betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d
  let ν := Measure.pi fun _ : Fin d ↦ (betaMeasure κ κ ⊗ₘ boolColKernel n)
  have hsplit := map_coordSplitEquiv_betaPrior_compProd_binarySampleKernel n d hκ
  have hg_all : Measurable (fun (w : Fin d → ℝ × (Fin n → Bool)) j ↦ f j (w j)) :=
    measurable_pi_iff.mpr fun j ↦ (hf j).comp (measurable_pi_apply j)
  have hg_j (j : Fin d) : Measurable (fun w : Fin d → ℝ × (Fin n → Bool) ↦ f j (w j)) :=
    (hf j).comp (measurable_pi_apply j)
  rw [show (fun j (q : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ↦
        f j (q.1 j, fun i ↦ q.2 i j)) =
      fun j ↦ (fun w : Fin d → ℝ × (Fin n → Bool) ↦ f j (w j)) ∘ coordSplitEquiv n d from rfl,
    iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      ((hg_j j).comp (coordSplitEquiv n d).measurable).aemeasurable]
  have hpi_map : ν.map (fun w j ↦ f j (w j)) = Measure.pi fun j ↦ ν.map (fun w ↦ f j (w j)) := by
    simpa [Function.comp_def] using (iIndepFun_pi (μ := fun _ : Fin d ↦ (betaMeasure κ κ ⊗ₘ
      boolColKernel n)) fun j ↦ (hf j).aemeasurable).map_fun_eq_pi_map fun j ↦ (hg_j j).aemeasurable
  change Measure.map (fun q j ↦ f j (q.1 j, fun i ↦ q.2 i j)) μJoint =
    Measure.pi fun j ↦ Measure.map (fun q ↦ f j (q.1 j, fun i ↦ q.2 i j)) μJoint
  rw [show μJoint.map (fun q j ↦ f j (q.1 j, fun i ↦ q.2 i j)) = ν.map (fun w j ↦ f j (w j)) by
    dsimp only [μJoint, ν]; rw [← hsplit, Measure.map_map hg_all (coordSplitEquiv n d).measurable]
    rfl, hpi_map]
  exact congr_arg Measure.pi (funext fun j ↦ by
    dsimp only [μJoint, ν]; rw [← hsplit, Measure.map_map (hg_j j) (coordSplitEquiv n d).measurable]
    rfl)

private lemma map_boolColKernel_count (n : ℕ) (t : ℝ) :
    (boolColKernel n t).map (colCount (n := n)) = clampedBinomialKernel n t := by
  let pI : unitInterval := Set.projIcc 0 1 zero_le_one t
  let ind : Bool → ℕ := fun b ↦ if b = true then 1 else 0
  have hindep : iIndepFun (fun (i : Fin n) (c : Fin n → Bool) ↦ ind (c i)) (boolColKernel n t) :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ bernoulliMeasure true false pI)
      fun _ ↦ aemeasurable_id).comp (fun _ ↦ ind) (fun _ ↦ Measurable.of_discrete)
  have hlaw (i : Fin n) : HasLaw (fun c : Fin n → Bool ↦ ind (c i))
      (bernoulliMeasure (1 : ℕ) 0 pI) (boolColKernel n t) := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
    rw [show (fun c : Fin n → Bool ↦ ind (c i)) = ind ∘ (fun c ↦ c i) from rfl,
      ← Measure.map_map (Measurable.of_discrete (f := ind)) (measurable_pi_apply i),
      show boolColKernel n t = Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false pI) from rfl,
      (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false pI) i).map_eq,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
    rcases k with _ | _ | k <;> simp [ind]
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw
  rw [Fintype.card_fin] at hsum
  rw [show (colCount (n := n)) = fun c ↦ ∑ i : Fin n, ind (c i) from by
      ext c; rw [colCount, Finset.card_filter], hsum.map_eq, clampedBinomialKernel_apply]

/-- Under `binaryMeanMarginal n d κ` ($\kappa > 0$), each coordinate count `binaryCoordCount · j`
has law `TauCeti.Probability.betaBinomialMeasure n κ κ`. -/
theorem hasLaw_binaryCoordCount {n d : ℕ} {κ : ℝ} (hκ : 0 < κ) (j : Fin d) :
    HasLaw (fun x : Fin n → (Fin d → Bool) ↦ binaryCoordCount x j)
      (TauCeti.Probability.betaBinomialMeasure n κ κ) (binaryMeanMarginal n d κ) := by
  let _ := isProbabilityMeasureBeta hκ hκ; let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isMarkovKernel_boolColKernel n; refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  let μJoint := betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d
  have hm_w : Measurable (fun w : ℝ × (Fin n → Bool) ↦ colCount w.2) :=
    (Measurable.of_discrete (f := colCount)).comp measurable_snd
  rw [show binaryMeanMarginal n d κ = μJoint.snd by
      rw [Measure.snd_compProd, binaryMeanMarginal_def],
    Measure.snd, Measure.map_map Measurable.of_discrete measurable_snd,
    show (fun x ↦ binaryCoordCount x j) ∘ Prod.snd =
      ((fun w : ℝ × (Fin n → Bool) ↦ colCount w.2) ∘ Function.eval j) ∘ coordSplitEquiv n d
      from rfl,
    ← Measure.map_map (hm_w.comp (measurable_pi_apply j)) (coordSplitEquiv n d).measurable,
    map_coordSplitEquiv_betaPrior_compProd_binarySampleKernel n d hκ,
    ← Measure.map_map hm_w (measurable_pi_apply j),
    (measurePreserving_eval (fun _ : Fin d ↦ (betaMeasure κ κ ⊗ₘ boolColKernel n)) j).map_eq,
    show (fun w : ℝ × (Fin n → Bool) ↦ colCount w.2) = colCount ∘ Prod.snd from rfl,
    ← Measure.map_map Measurable.of_discrete measurable_snd, ← Measure.snd, Measure.snd_compProd,
    Measure.map_bind (boolColKernel n).aemeasurable Measurable.of_discrete.aemeasurable]
  simp_rw [map_boolColKernel_count]
  rw [← Measure.snd_compProd, snd_compProd_betaMeasure_clampedBinomialKernel n hκ hκ]

/-- Under `binaryMeanMarginal n d κ` ($\kappa > 0$), the coordinate counts
`j ↦ binaryCoordCount · j` are mutually independent. -/
theorem iIndepFun_binaryCoordCount {n d : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    iIndepFun (fun j (x : Fin n → (Fin d → Bool)) ↦ binaryCoordCount x j)
      (binaryMeanMarginal n d κ) := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let μJoint := betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d
  have hm : Measurable (fun w : ℝ × (Fin n → Bool) ↦ colCount w.2) :=
    (Measurable.of_discrete (f := colCount)).comp measurable_snd
  have hj := iIndepFun_binaryPriorSample_coords (n := n) (d := d) hκ (fun _ w ↦ colCount w.2)
    (fun _ ↦ hm)
  rw [show binaryMeanMarginal n d κ = μJoint.snd by
      rw [Measure.snd_compProd, binaryMeanMarginal_def],
    Measure.snd, iIndepFun_iff_map_fun_eq_pi_map fun j ↦ Measurable.of_discrete.aemeasurable]
  have hpi : μJoint.map (fun q j ↦ binaryCoordCount q.2 j) =
      Measure.pi fun j ↦ μJoint.map (fun q ↦ binaryCoordCount q.2 j) := by
    simpa [Function.comp_def, binaryCoordCount_def, colCount] using hj.map_fun_eq_pi_map fun j ↦
      (hm.comp (measurable_coord_pair j)).aemeasurable
  rw [show (μJoint.map Prod.snd).map (fun x j ↦ binaryCoordCount x j) =
      μJoint.map (fun q j ↦ binaryCoordCount q.2 j) from
    Measure.map_map Measurable.of_discrete measurable_snd, hpi]
  exact congr_arg Measure.pi (funext fun j ↦ (Measure.map_map (Measurable.of_discrete (f :=
    fun x : Fin n → (Fin d → Bool) ↦ binaryCoordCount x j)) measurable_snd).symm)

/-- First-stage marginal of `binaryJointMeasure n d κ A`. -/
lemma map_fst_binaryJointMeasure (n d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    (binaryJointMeasure n d κ A).fst = betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  rw [binaryJointMeasure_def, Measure.fst_compProd]
/-- Data marginal of `binaryJointMeasure n d κ A` is `binaryMeanMarginal n d κ`. -/
lemma map_fst_snd_binaryJointMeasure (n d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    (binaryJointMeasure n d κ A).map (fun q ↦ q.1.2) = binaryMeanMarginal n d κ := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  rw [show (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1.2) = Prod.snd ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst,
    map_fst_binaryJointMeasure n d hκ A, ← Measure.snd, Measure.snd_compProd,
    binaryMeanMarginal_def]

/-- Posterior disintegration for expectations of functions of $(P, X)$ under
`binaryJointMeasure`. -/
lemma integral_binaryJoint_eq_posterior {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    (f : EuclideanSpace ℝ (Fin d) → (Fin n → (Fin d → Bool)) → ℝ)
    (hf : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
        EuclideanSpace ℝ (Fin d) ↦ f q.1.1 q.1.2) (binaryJointMeasure n d κ A)) :
    ∫ q, f q.1.1 q.1.2 ∂binaryJointMeasure n d κ A =
      ∫ x, ∫ p, f p x ∂binaryPosteriorKernel n d κ x ∂binaryMeanMarginal n d κ := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  let _ := isMarkovKernel_binaryPosteriorKernel n d hκ
  rw [binaryJointMeasure_def, integral_markovJoint_eq_posterior (betaPriorMeasure d κ)
    (binarySampleKernel n d) A (binaryMeanMarginal n d κ) (binaryPosteriorKernel n d κ)
    (map_swap_betaPrior_compProd_binarySampleKernel n d hκ) hf]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Under `binaryJointMeasure n d κ A` ($\kappa > 0$), true-mean coordinates lie in $[0, 1]$
almost surely. -/
lemma ae_mem_Icc_binaryJointMeasure {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    ∀ᵐ q ∂binaryJointMeasure n d κ A, ∀ j : Fin d, q.1.1 j ∈ Set.Icc (0 : ℝ) 1 := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  have hmp : MeasurePreserving (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1.1) (binaryJointMeasure n d κ A) (betaPriorMeasure d κ) :=
    ⟨measurable_fst.fst, by
      change (binaryJointMeasure n d κ A).map (Prod.fst ∘ Prod.fst) = _
      rw [← Measure.map_map measurable_fst measurable_fst]
      change ((binaryJointMeasure n d κ A).fst).fst = betaPriorMeasure d κ
      rw [map_fst_binaryJointMeasure n d hκ A, Measure.fst_compProd]⟩
  exact hmp.quasiMeasurePreserving.ae (ae_mem_Icc_betaPriorMeasure d hκ)

end Posterior

end Papers.arxiv_2610_36458
