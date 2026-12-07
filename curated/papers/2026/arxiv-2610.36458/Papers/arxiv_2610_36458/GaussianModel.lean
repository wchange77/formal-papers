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

public import Papers.arxiv_2610_36458.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Mean Estimation Model and Null Distribution (`arXiv:2610.36458v1`)

Formalizes the Gaussian mean-estimation model setup (`def:gaussian-setup`), continuity and
measurability of the empirical statistics, iterated expectation formulas, and null-case (`OUT`)
score distribution, positive-part expectation bound, and upper-tail bounds (`lem:out-case-new`)
from Section 2 and Appendix A of Gaucher, Linder, Smith, Ullman, and Zakynthinou
(`arXiv:2610.36458v1`), under standard Lean axioms.

## Main declarations

- **Setup (`def:gaussian-setup`, `fact:replace-one-new`)**: `gaussianPriorMeasure`,
  `gaussianSampleKernel`, `gaussianJointMeasure`, `gaussianMeanMarginal`, `gaussianAccuracy`,
  `gaussianOutExpectation`, `gaussianInExpectation`, `gaussianInExpectation_eq_iterated`,
  `gaussianOutExpectation_eq_iterated`, `gaussian_replaceOne_le`.
- **Null distribution (`lem:out-case-new`)**: `hasLaw_inner_sub_multivariateGaussian_smul_one`,
  `gaussian_out_score_hasLaw`, `gaussian_out_posPart_integral_le`,
  `measureReal_gaussian_tail_of_hasLaw`, `gaussian_out_tail_le`, and coordinatewise counterparts
  `gaussian_out_coordScore_hasLaw`, `gaussian_out_coordScore_posPart_integral_le`,
  `gaussian_out_coordScore_tail_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal Topology Real

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev JointTuple (n d : ℕ) := (Vec d × (Fin n → Vec d)) × Vec d

/-! ### 1. Gaussian mean-estimation setup (`def:gaussian-setup`) -/

section GaussianSetup

private lemma integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} {L : ℝ} (hf : AEStronglyMeasurable f μ)
    (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ L) : Integrable f μ :=
  Integrable.of_bound hf L (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2)

private lemma continuous_sum_fin {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι)
    {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `sampleMean`. -/
lemma continuous_sampleMean (n d : ℕ) : Continuous (sampleMean (n := n) (d := d)) :=
  (continuous_const_smul (n : ℝ)⁻¹).comp
    (continuous_sum_fin Finset.univ fun i _ ↦ continuous_apply i)

/-- Measurability of `sampleMean`. -/
lemma measurable_sampleMean (n d : ℕ) : Measurable (sampleMean (n := n) (d := d)) :=
  (continuous_sampleMean n d).measurable

/-- Joint continuity of `empCov`. -/
lemma continuous_empCov (n d : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      empCov q.1 q.2) := by
  refine continuous_matrix fun j k ↦ ?_
  simp only [empCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine continuous_const.mul (continuous_sum_fin Finset.univ fun i _ ↦ ?_)
  have hc : ∀ r, Continuous (fun q : Vec d × (Fin n → Vec d) ↦ (q.2 i - q.1).ofLp r) := fun r ↦
    (PiLp.continuous_apply 2 _ r).comp
      (((continuous_apply i).comp continuous_snd).sub continuous_fst)
  exact (hc j).mul (hc k)

/-- Joint measurability of `(empCov μ x).toEuclideanLin.toContinuousLinearMap`. -/
lemma measurable_empCov_clm (n d : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      (empCov q.1 q.2).toEuclideanLin.toContinuousLinearMap) := by
  let φ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Vec d →L[ℝ] Vec d) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact (LinearMap.continuous_of_finiteDimensional φ).measurable.comp
    (continuous_empCov n d).measurable

/-- $\mathcal{N}(\mu, I_d)$ as the translation pushforward of `stdGaussian`. -/
lemma multivariateGaussian_one_eq_map_stdGaussian (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ + g) := by
  simpa [add_comm] using
    (TauCeti.Probability.map_affine_multivariateGaussian (0 : Vec d)
      Matrix.PosSemidef.one 1 μ).symm

/-- Gaussian prior $\mu \sim \mathcal{N}(0, \rho^2 I_d)$. -/
@[expose] noncomputable def gaussianPriorMeasure (d : ℕ) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 ((ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Unfolding formula for `gaussianPriorMeasure`. -/
lemma gaussianPriorMeasure_def (d : ℕ) (ρ : ℝ) :
    gaussianPriorMeasure d ρ =
      multivariateGaussian 0 ((ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- `gaussianPriorMeasure d ρ` is a probability measure. -/
instance isProbabilityMeasure_gaussianPriorMeasure (d : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (gaussianPriorMeasure d ρ) := by
  rw [gaussianPriorMeasure_def]; infer_instance

/-- Sampling kernel producing i.i.d. draws $X_1, \dots, X_n \sim \mathcal{N}(\mu, I_d)$
conditionally on $\mu$. -/
@[expose] noncomputable def gaussianSampleKernel (n d : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun μ := Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1
  measurable' := by
    let P : Measure (Fin n → Vec d) := Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d)
    have hgm : ∀ μ : Vec d, Measurable (fun g : Fin n → Vec d ↦ fun i ↦ μ + g i) :=
      fun μ ↦ measurable_pi_iff.mpr fun i ↦ (measurable_const_add μ).comp (measurable_pi_apply i)
    have hEq : (fun μ : Vec d ↦ Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1) =
        fun μ ↦ P.map (fun g i ↦ μ + g i) := by
      funext μ; rw [multivariateGaussian_one_eq_map_stdGaussian,
        Measure.pi_map_pi fun _ ↦ (measurable_const_add μ).aemeasurable]
    rw [hEq, Measure.measurable_measure]; intro s hs
    let S : Set (Vec d × (Fin n → Vec d)) := {p | (fun i ↦ p.1 + p.2 i) ∈ s}
    have hS : MeasurableSet S := hs.preimage (measurable_pi_iff.mpr fun i ↦
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))
    have hfun : (fun μ : Vec d ↦ (P.map (fun g i ↦ μ + g i)) s) =
        fun μ ↦ (Kernel.const _ P) μ (Prod.mk μ ⁻¹' S) := by
      funext μ; rw [Measure.map_apply (hgm μ) hs]; rfl
    rw [hfun]; exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ P) hS

/-- Evaluation formula for `gaussianSampleKernel`. -/
@[simp] lemma gaussianSampleKernel_apply (n d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) :
    gaussianSampleKernel n d μ = Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1 := rfl

/-- `gaussianSampleKernel n d` is a Markov kernel. -/
instance isMarkovKernel_gaussianSampleKernel (n d : ℕ) :
    IsMarkovKernel (gaussianSampleKernel n d) :=
  ⟨fun μ ↦ by rw [gaussianSampleKernel_apply]; infer_instance⟩

/-- Joint distribution of $((\mu, X), A)$ in the Gaussian mean-estimation model. -/
@[expose] noncomputable def gaussianJointMeasure (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    Measure ((EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) :=
  (gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d) ⊗ₘ (A.comap Prod.snd measurable_snd)

/-- Unfolding formula for `gaussianJointMeasure`. -/
lemma gaussianJointMeasure_def (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    gaussianJointMeasure n d ρ A =
      (gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d) ⊗ₘ
        (A.comap Prod.snd measurable_snd) := rfl

/-- `gaussianJointMeasure n d ρ A` is a probability measure. -/
instance isProbabilityMeasure_gaussianJointMeasure (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] :
    IsProbabilityMeasure (gaussianJointMeasure n d ρ A) := by
  rw [gaussianJointMeasure_def]; infer_instance

/-- Marginal law of the dataset $X = (X_1, \dots, X_n)$ under the Gaussian prior. -/
@[expose] noncomputable def gaussianMeanMarginal (n d : ℕ) (ρ : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (gaussianPriorMeasure d ρ).bind (gaussianSampleKernel n d)

/-- Unfolding formula for `gaussianMeanMarginal`. -/
lemma gaussianMeanMarginal_def (n d : ℕ) (ρ : ℝ) :
    gaussianMeanMarginal n d ρ = (gaussianPriorMeasure d ρ).bind (gaussianSampleKernel n d) := rfl

/-- `gaussianMeanMarginal n d ρ` is a probability measure. -/
instance isProbabilityMeasure_gaussianMeanMarginal (n d : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (gaussianMeanMarginal n d ρ) :=
  show IsProbabilityMeasure ((gaussianSampleKernel n d) ∘ₘ gaussianPriorMeasure d ρ) from
    inferInstance

/-- Accuracy condition $\Pr_{\mu, X, A}(\|A - \mu\| \le \alpha \sqrt{d}) \ge 2/3$. -/
@[expose] def gaussianAccuracy (n d : ℕ) (α ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) : Prop :=
  (2 / 3 : ℝ) ≤ (gaussianJointMeasure n d ρ A).real {p | ‖p.2 - p.1.1‖ ≤ α * √d}

/-- Unfolding formula for `gaussianAccuracy`. -/
lemma gaussianAccuracy_def (n d : ℕ) (α ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    gaussianAccuracy n d α ρ A ↔
      (2 / 3 : ℝ) ≤ (gaussianJointMeasure n d ρ A).real {p | ‖p.2 - p.1.1‖ ≤ α * √d} := Iff.rfl

/-- Expectation of $F(A, Z_{\mathrm{out}}, \mu)$ in the `OUT` experiment. -/
@[expose] noncomputable def gaussianOutExpectation (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ :=
  ∫ p, (∫ z, F p.2 z p.1.1 ∂multivariateGaussian p.1.1 1) ∂gaussianJointMeasure n d ρ A

/-- Unfolding formula for `gaussianOutExpectation`. -/
lemma gaussianOutExpectation_def (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussianOutExpectation n d ρ A F =
      ∫ p, (∫ z, F p.2 z p.1.1 ∂multivariateGaussian p.1.1 1) ∂gaussianJointMeasure n d ρ A := rfl

/-- Expectation of $F(A, Z_{\mathrm{in}}, \mu)$ in the `IN` experiment. -/
@[expose] noncomputable def gaussianInExpectation (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ :=
  ∫ p, ((n : ℝ)⁻¹ * ∑ i : Fin n, F p.2 (p.1.2 i) p.1.1) ∂gaussianJointMeasure n d ρ A

/-- Unfolding formula for `gaussianInExpectation`. -/
lemma gaussianInExpectation_def (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussianInExpectation n d ρ A F =
      ∫ p, ((n : ℝ)⁻¹ * ∑ i : Fin n, F p.2 (p.1.2 i) p.1.1) ∂gaussianJointMeasure n d ρ A := rfl

/-- Iterated integral form of `gaussianInExpectation` matching `replaceOne_integral_le`. -/
theorem gaussianInExpectation_eq_iterated (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hF_meas : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ F p.1.1 p.1.2 p.2)
    (hF_bdd : ∀ a z μ, 0 ≤ F a z μ ∧ F a z μ ≤ L) :
    gaussianInExpectation n d ρ A F =
      ∫ μ, ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) μ ∂A x)
          ∂(Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1) ∂gaussianPriorMeasure d ρ := by
  let f : JointTuple n d → ℝ := fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F p.2 (p.1.2 i) p.1.1
  have hf_meas : Measurable f := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    let g : JointTuple n d → (Vec d × Vec d) × Vec d := fun p ↦ ((p.2, p.1.2 i), p.1.1)
    have hg : Measurable g :=
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst.snd)).prodMk
        measurable_fst.fst
    exact hF_meas.comp hg
  have hf_bdd : ∀ p, 0 ≤ f p ∧ f p ≤ L := fun p ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ (hF_bdd _ _ _).1), ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, hL]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc f p ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, L :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hF_bdd _ _ _).2)
              (inv_nonneg.mpr hn_pos.le)
        _ = L := by simp [hn_pos.ne']
  rw [gaussianInExpectation_def, gaussianJointMeasure_def,
    integral_markovJoint (gaussianPriorMeasure d ρ) (gaussianSampleKernel n d) A
      (integrable_of_bounded _ hf_meas.aestronglyMeasurable hf_bdd)]
  refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_); dsimp only; rw [gaussianSampleKernel_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hi_int : ∀ i : Fin n, Integrable (fun a ↦ F a (x i) μ) (A x) := fun i ↦
    integrable_of_bounded (A x)
      (show Measurable (fun a ↦ F a (x i) μ) from
        hF_meas.comp ((measurable_id.prodMk measurable_const).prodMk
          measurable_const)).aestronglyMeasurable
      fun a ↦ hF_bdd a (x i) μ
  change (∫ a, (n : ℝ)⁻¹ * ∑ i : Fin n, F a (x i) μ ∂A x) = _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi_int i]

/-- Iterated integral form of `gaussianOutExpectation` matching `replaceOne_integral_le`. -/
theorem gaussianOutExpectation_eq_iterated (n d : ℕ) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ}
    (hF_meas : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ F p.1.1 p.1.2 p.2)
    (hF_bdd : ∀ a z μ, 0 ≤ F a z μ ∧ F a z μ ≤ L) :
    gaussianOutExpectation n d ρ A F =
      ∫ μ, ∫ x, ∫ z, ∫ a, F a z μ ∂A x ∂multivariateGaussian μ 1
        ∂(Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1) ∂gaussianPriorMeasure d ρ := by
  let g : JointTuple n d → ℝ := fun p ↦ ∫ z, F p.2 z p.1.1 ∂multivariateGaussian p.1.1 1
  have hg_sm : StronglyMeasurable g := by
    let κZ : Kernel (JointTuple n d) (Vec d) :=
      { toFun := fun p ↦ multivariateGaussian p.1.1 1
        measurable' := measurable_multivariateGaussian.comp
          (measurable_fst.fst.prodMk measurable_const) }
    have : IsMarkovKernel κZ := ⟨fun _ ↦
      inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ 1))⟩
    exact (show StronglyMeasurable (Function.uncurry fun (p : JointTuple n d) (z : Vec d) ↦
      F p.2 z p.1.1) from
      (hF_meas.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk
        measurable_fst.fst.fst)).stronglyMeasurable).integral_kernel_prod_right' (κ := κZ)
  have hg_bdd : ∀ p, 0 ≤ g p ∧ g p ≤ L := fun p ↦
    ⟨integral_nonneg fun z ↦ (hF_bdd p.2 z p.1.1).1, by
      have hint_z : Integrable (fun z ↦ F p.2 z p.1.1) (multivariateGaussian p.1.1 1) :=
        integrable_of_bounded (multivariateGaussian p.1.1 1)
          (show Measurable (fun z ↦ F p.2 z p.1.1) from
            hF_meas.comp ((measurable_const.prodMk measurable_id).prodMk
              measurable_const)).aestronglyMeasurable
          fun z ↦ hF_bdd p.2 z p.1.1
      calc g p ≤ ∫ _, L ∂multivariateGaussian p.1.1 1 :=
            integral_mono hint_z (integrable_const L) fun z ↦ (hF_bdd p.2 z p.1.1).2
        _ = L := by simp⟩
  rw [gaussianOutExpectation_def, gaussianJointMeasure_def,
    integral_markovJoint (gaussianPriorMeasure d ρ) (gaussianSampleKernel n d) A
      (integrable_of_bounded _ hg_sm.aestronglyMeasurable hg_bdd)]
  refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_); dsimp only; rw [gaussianSampleKernel_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hint_ax : Integrable (Function.uncurry fun a z ↦ F a z μ)
      ((A x).prod (multivariateGaussian μ 1)) :=
    integrable_of_bounded ((A x).prod (multivariateGaussian μ 1))
      (show Measurable (fun q : Vec d × Vec d ↦ F q.1 q.2 μ) from
        hF_meas.comp ((measurable_fst.prodMk measurable_snd).prodMk
          measurable_const)).aestronglyMeasurable
      fun q ↦ hF_bdd q.1 q.2 μ
  change (∫ a, ∫ z, F a z μ ∂multivariateGaussian μ 1 ∂A x) = _
  exact integral_integral_swap hint_ax

/-- **Replace-one comparison in the Gaussian mean experiment** (`fact:replace-one-new`): if a
Markov mechanism $A$ is $(\varepsilon, \delta)$-differentially private and
$F(a, z, \mu) \in [0, L]$ is jointly measurable, then
$\mathbb{E}[F(A, Z_{\mathrm{in}}, \mu)] \le e^\varepsilon \mathbb{E}[F(A, Z_{\mathrm{out}}, \mu)] +
\delta L$. -/
theorem gaussian_replaceOne_le {n d : ℕ} (hn : 0 < n) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] {ε δ L : ℝ} (hL : 0 ≤ L)
    (hDP : InformationTheory.IsDifferentiallyPrivate (fun x ↦ A x) ε δ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ F p.1.1 p.1.2 p.2)
    (hF_bdd : ∀ a z μ, 0 ≤ F a z μ ∧ F a z μ ≤ L) :
    gaussianInExpectation n d ρ A F ≤
      Real.exp ε * gaussianOutExpectation n d ρ A F + δ * L := by
  let κ₁ : Kernel (Vec d) (Vec d) :=
    { toFun := fun μ ↦ multivariateGaussian μ 1
      measurable' := measurable_multivariateGaussian.comp
        (measurable_id.prodMk (measurable_const (a := (1 : Matrix (Fin d) (Fin d) ℝ)))) }
  have : IsMarkovKernel κ₁ :=
    ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ 1))⟩
  rw [gaussianInExpectation_eq_iterated n d ρ A hL hF_meas hF_bdd,
    gaussianOutExpectation_eq_iterated n d ρ A hF_meas hF_bdd]
  exact replaceOne_integral_le hn (gaussianPriorMeasure d ρ) κ₁ A hL hDP hF_meas hF_bdd

end GaussianSetup

/-! ### 2. Null (`OUT`) distribution and tail bounds (`lem:out-case-new`) -/

section OutCase

/-- A linear functional $z \mapsto \langle v, z - m \rangle$ under
$\mathcal{N}(m, s I_d)$ ($s \ge 0$) has law $\mathcal{N}(0, s \|v\|^2)$. -/
lemma hasLaw_inner_sub_multivariateGaussian_smul_one {d : ℕ}
    (m v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    HasLaw (fun z ↦ ⟪v, z - m⟫_ℝ) (gaussianReal 0 (Real.toNNReal s * ‖v‖₊ ^ 2))
      (multivariateGaussian m (s • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let P := multivariateGaussian m (s • (1 : Matrix (Fin d) (Fin d) ℝ))
  let L : StrongDual ℝ (Vec d) := innerSL ℝ v
  have hS : (s • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hs
  have h_shift : P.map (fun z ↦ z - m) =
      multivariateGaussian 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa [sub_eq_add_neg] using TauCeti.Probability.map_affine_multivariateGaussian m hS 1 (-m)
  have hsub_meas : Measurable (fun z : Vec d ↦ z - m) := measurable_id.sub_const m
  refine ⟨(L.continuous.measurable.comp hsub_meas).aemeasurable, ?_⟩
  rw [show (fun z : Vec d ↦ ⟪v, z - m⟫_ℝ) = L ∘ (fun z ↦ z - m) from rfl,
    ← Measure.map_map L.continuous.measurable hsub_meas, h_shift]
  have hmap_L : (multivariateGaussian (0 : Vec d) (s • (1 : Matrix (Fin d) (Fin d) ℝ))).map L =
      gaussianReal (∫ x, L x ∂multivariateGaussian 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (Real.toNNReal Var[L; multivariateGaussian 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ))]) := by
    simpa [Function.comp_def] using ((IsGaussian.hasGaussianLaw_id
      (μ := multivariateGaussian (0 : Vec d) (s • (1 : Matrix (Fin d) (Fin d) ℝ)))).map
      L).map_eq_gaussianReal
  rw [hmap_L]
  congr 1
  · rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
      map_zero]
  · have h_var : Var[L; multivariateGaussian 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ))] =
        s * ‖v‖ ^ 2 := by
      rw [← covariance_self L.continuous.aemeasurable]
      change cov[fun z ↦ ⟪v, z⟫_ℝ, fun z ↦ ⟪v, z⟫_ℝ;
        multivariateGaussian 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ))] = _
      rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hS]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      rw [show v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]
    rw [h_var]; apply NNReal.eq; push_cast
    rw [Real.coe_toNNReal _ (mul_nonneg hs (sq_nonneg _)), Real.coe_toNNReal _ hs]

/-- Under $Z \sim \mathcal{N}(\mu, I_d)$,
$T_\mu(a, Z) \sim \mathcal{N}(0, \|[a - \mu]_{\alpha \sqrt{d}}\|^2)$. -/
theorem gaussian_out_score_hasLaw {d : ℕ} (μ a : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    HasLaw (fun z ↦ score α μ a z)
      (gaussianReal 0 (‖l2Clip (α * √d) (a - μ)‖₊ ^ 2)) (multivariateGaussian μ 1) := by
  simpa [score_def] using
    hasLaw_inner_sub_multivariateGaussian_smul_one μ (l2Clip (α * √d) (a - μ)) zero_le_one

/-- Under $Z \sim \mathcal{N}(\mu, I_d)$,
$T_\mu^{\mathrm{coord}}(a, Z) \sim \mathcal{N}(0, \|[a - \mu]_\alpha\|^2)$. -/
theorem gaussian_out_coordScore_hasLaw {d : ℕ} (μ a : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    HasLaw (fun z ↦ coordScore α μ a z)
      (gaussianReal 0 (‖vecCoordClip α (a - μ)‖₊ ^ 2)) (multivariateGaussian μ 1) := by
  simpa [coordScore_def] using
    hasLaw_inner_sub_multivariateGaussian_smul_one μ (vecCoordClip α (a - μ)) zero_le_one

private lemma integral_posPart_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, max x 0 ∂gaussianReal 0 v = √(v : ℝ) / √(2 * π) := by
  have h_abs : ∫ x, max x 0 ∂gaussianReal 0 v + ∫ x, max (-x) 0 ∂gaussianReal 0 v =
      ∫ x, |x| ∂gaussianReal 0 v := by
    have h_int : Integrable (fun x : ℝ ↦ max x 0) (gaussianReal 0 v) :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono'
        (continuous_id.max continuous_const).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (le_max_right x 0)]; exact max_le (le_abs_self x) (abs_nonneg x))
    have h_int_neg : Integrable (fun x : ℝ ↦ max (-x) 0) (gaussianReal 0 v) :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono'
        (continuous_neg.max continuous_const).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (le_max_right (-x) 0)]
          exact max_le (neg_le_abs x) (abs_nonneg x))
    rw [← integral_add h_int h_int_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  have h_symm : ∫ x, max (-x) 0 ∂gaussianReal 0 v = ∫ x, max x 0 ∂gaussianReal 0 v := by
    have hneg : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    conv_rhs =>
      rw [← hneg, integral_map (f := fun x : ℝ ↦ max x 0) measurable_neg.aemeasurable
        (continuous_id.max continuous_const).aestronglyMeasurable]
  rw [h_symm, ← two_mul, TauCeti.Probability.integral_abs_gaussianReal] at h_abs
  have h_eq : √(2 * (v : ℝ) / π) = 2 * (√(v : ℝ) / √(2 * π)) := by
    have hv : (0 : ℝ) ≤ v := v.coe_nonneg; have hpi : 0 < π := Real.pi_pos
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hv, Real.sq_sqrt (by positivity)]
    field_simp
  linarith

private lemma inner_sub_posPart_integral_le {d : ℕ} (μ v : Vec d)
    {α : ℝ} (hv : ‖v‖ ≤ α * √d) :
    ∫ z, max ⟪v, z - μ⟫_ℝ 0 ∂multivariateGaussian μ 1 ≤ α * √d / √(2 * π) := by
  have hlaw : HasLaw (fun z ↦ ⟪v, z - μ⟫_ℝ) (gaussianReal 0 (‖v‖₊ ^ 2))
      (multivariateGaussian μ 1) := by
    simpa using hasLaw_inner_sub_multivariateGaussian_smul_one μ v zero_le_one
  have hint_eq : ∫ z, max ⟪v, z - μ⟫_ℝ 0 ∂multivariateGaussian μ 1 =
      ∫ x, max x 0 ∂gaussianReal 0 (‖v‖₊ ^ 2) :=
    hlaw.integral_comp (f := fun x : ℝ ↦ max x 0)
      (continuous_id.max continuous_const).aestronglyMeasurable
  rw [hint_eq, integral_posPart_gaussianReal_zero]
  push_cast; rw [Real.sqrt_sq (norm_nonneg _)]
  exact div_le_div_of_nonneg_right hv (Real.sqrt_nonneg _)

/-- Null positive-part expectation bound
$\mathbb{E}_Z[(T_\mu(a, Z))_+] \le \frac{\alpha\sqrt{d}}{\sqrt{2\pi}}$ (`lem:out-case-new`). -/
theorem gaussian_out_posPart_integral_le {d : ℕ} (μ a : EuclideanSpace ℝ (Fin d)) {α : ℝ}
    (hα : 0 ≤ α) :
    ∫ z, max (score α μ a z) 0 ∂multivariateGaussian μ 1 ≤ α * √d / √(2 * π) :=
  inner_sub_posPart_integral_le μ (l2Clip (α * √d) (a - μ)) (norm_l2Clip_le (by positivity) _)

/-- Null positive-part expectation bound for coordinatewise clipping `coordScore`. -/
theorem gaussian_out_coordScore_posPart_integral_le {d : ℕ} (μ a : EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : 0 ≤ α) :
    ∫ z, max (coordScore α μ a z) 0 ∂multivariateGaussian μ 1 ≤ α * √d / √(2 * π) :=
  inner_sub_posPart_integral_le μ (vecCoordClip α (a - μ)) (norm_vecCoordClip_le hα _)

/-- Upper-tail bound for a centered real Gaussian random variable with variance at most $c$. -/
lemma measureReal_gaussian_tail_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v c : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (hvc : v ≤ c)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    P.real {ω | τ ≤ X ω} ≤ Real.exp (-τ ^ 2 / (2 * (c : ℝ))) := by
  have hsub : HasSubgaussianMGF X v P :=
    (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mp (hX.map_eq ▸
      ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
        fun t ↦ by simp [mgf_id_gaussianReal]⟩)
  exact (⟨hsub.integrable_exp_mul, fun t ↦ (hsub.mgf_le t).trans
    (Real.exp_le_exp.mpr (by gcongr))⟩ : HasSubgaussianMGF X c P).measure_ge_le hτ

private lemma measureReal_inner_sub_tail_le {d : ℕ} (μ v : Vec d)
    {α τ : ℝ} (hv : ‖v‖ ≤ α * √d) (hτ : 0 ≤ τ) :
    (multivariateGaussian μ 1).real {z | τ ≤ ⟪v, z - μ⟫_ℝ} ≤
      Real.exp (-τ ^ 2 / (2 * α ^ 2 * d)) := by
  let c : ℝ≥0 := ⟨α ^ 2 * d, by positivity⟩
  have hvc : ‖v‖₊ ^ 2 ≤ c := by
    rw [← NNReal.coe_le_coe]; push_cast
    calc ‖v‖ ^ 2 ≤ (α * √d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      _ = α ^ 2 * d := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hlaw : HasLaw (fun z ↦ ⟪v, z - μ⟫_ℝ) (gaussianReal 0 (‖v‖₊ ^ 2))
      (multivariateGaussian μ 1) := by
    simpa using hasLaw_inner_sub_multivariateGaussian_smul_one μ v zero_le_one
  have hc_eq : 2 * (c : ℝ) = 2 * α ^ 2 * d := by
    rw [show (c : ℝ) = α ^ 2 * d from rfl]; ring
  exact (measureReal_gaussian_tail_of_hasLaw hlaw hvc hτ).trans_eq (by rw [hc_eq])

/-- Null upper-tail bound $\Pr_Z(T_\mu(a, Z) \ge \tau) \le \exp(-\tau^2 / (2\alpha^2 d))$
(`lem:out-case-new`). -/
theorem gaussian_out_tail_le {d : ℕ} (μ a : EuclideanSpace ℝ (Fin d))
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) :
    (multivariateGaussian μ 1).real {z | τ ≤ score α μ a z} ≤
      Real.exp (-τ ^ 2 / (2 * α ^ 2 * d)) :=
  measureReal_inner_sub_tail_le μ (l2Clip (α * √d) (a - μ)) (norm_l2Clip_le (by positivity) _) hτ

/-- Null upper-tail bound for coordinatewise clipping `coordScore`. -/
theorem gaussian_out_coordScore_tail_le {d : ℕ} (μ a : EuclideanSpace ℝ (Fin d))
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) :
    (multivariateGaussian μ 1).real {z | τ ≤ coordScore α μ a z} ≤
      Real.exp (-τ ^ 2 / (2 * α ^ 2 * d)) :=
  measureReal_inner_sub_tail_le μ (vecCoordClip α (a - μ)) (norm_vecCoordClip_le hα.le _) hτ

end OutCase

end Papers.arxiv_2610_36458
