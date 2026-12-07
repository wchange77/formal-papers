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

public import Papers.arxiv_2610_36458.GaussianModel
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Conjugate Gaussian Posterior, Sample Mean, and Empirical Covariance (`arXiv:2610.36458v1`)

Formalizes the conjugate Gaussian posterior (`clm:posterior-gauss`), marginal law of the sample
mean, and empirical-covariance spectral norm tail bound (`fact:covariance-new`) from Section 2 of
Gaucher, Linder, Smith, Ullman, and Zakynthinou (`arXiv:2610.36458v1`), under standard Lean
axioms.

## Main declarations

- **Posterior (`clm:posterior-gauss`) and sample mean**: `gaussianPosteriorPrecision`,
  `gaussianPosteriorMean`, `gaussianPosteriorKernel`,
  `map_swap_gaussianPrior_compProd_sampleKernel`, `gaussian_posterior_condDistrib_ae`,
  `gaussianPosteriorKernel_map_sub_eq`, `multivariateGaussian_smul_one_eq_map_pi`,
  `gaussianSampleMean_hasLaw`.
- **Empirical covariance (`fact:covariance-new`)**: `opNorm_one_le`,
  `gaussian_empCov_opNorm_tail_le`, `gaussianJoint_empCov_opNorm_tail_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal Topology Real

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def stdProd (n d : ℕ) : Measure (Vec d × (Fin n → Vec d)) :=
  (stdGaussian (Vec d)).prod (Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d))

private lemma stdProd_def (n d : ℕ) : stdProd n d =
    (stdGaussian (Vec d)).prod (Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d)) := rfl

private instance isProbabilityMeasure_stdProd (n d : ℕ) : IsProbabilityMeasure (stdProd n d) := by
  rw [stdProd_def]; infer_instance

/-! ### 3. Conjugate Gaussian posterior (`clm:posterior-gauss`) and sample-mean law -/

section GaussianPosterior

/-- Posterior precision $n' = n + \rho^{-2}$ (`clm:posterior-gauss`). -/
@[expose] noncomputable def gaussianPosteriorPrecision (n : ℕ) (ρ : ℝ) : ℝ := n + ρ⁻¹ ^ 2

/-- Unfolding formula for `gaussianPosteriorPrecision`. -/
lemma gaussianPosteriorPrecision_def (n : ℕ) (ρ : ℝ) :
    gaussianPosteriorPrecision n ρ = n + ρ⁻¹ ^ 2 := rfl

/-- Positivity of `gaussianPosteriorPrecision` for $\rho > 0$. -/
lemma gaussianPosteriorPrecision_pos (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < gaussianPosteriorPrecision n ρ := by rw [gaussianPosteriorPrecision_def]; positivity

/-- Posterior mean $\bar{\mu}(x) = \frac{n}{n'} \bar{x}$ (`clm:posterior-gauss`). -/
@[expose] noncomputable def gaussianPosteriorMean {n d : ℕ} (ρ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ) / gaussianPosteriorPrecision n ρ) • sampleMean x

/-- Unfolding formula for `gaussianPosteriorMean`. -/
lemma gaussianPosteriorMean_def {n d : ℕ} (ρ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianPosteriorMean ρ x = ((n : ℝ) / gaussianPosteriorPrecision n ρ) • sampleMean x := rfl

/-- Coordinate evaluation of `gaussianPosteriorMean`. -/
@[simp] lemma gaussianPosteriorMean_apply {n d : ℕ} (ρ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (gaussianPosteriorMean ρ x) j =
      ((n : ℝ) / gaussianPosteriorPrecision n ρ) * (sampleMean x) j := rfl

/-- Measurability of `gaussianPosteriorMean ρ`. -/
lemma measurable_gaussianPosteriorMean (n d : ℕ) (ρ : ℝ) :
    Measurable (gaussianPosteriorMean (n := n) (d := d) ρ) :=
  ((continuous_const_smul ((n : ℝ) / gaussianPosteriorPrecision n ρ)).comp
    (continuous_sampleMean n d)).measurable

/-- Conjugate posterior Markov kernel $x \mapsto \mathcal{N}(\bar{\mu}(x), \frac{1}{n'} I_d)$. -/
@[expose] noncomputable def gaussianPosteriorKernel (n d : ℕ) (ρ : ℝ) :
    Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := multivariateGaussian (gaussianPosteriorMean ρ x)
    ((gaussianPosteriorPrecision n ρ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' :=
    measurable_multivariateGaussian.comp
      ((measurable_gaussianPosteriorMean n d ρ).prodMk measurable_const)

/-- Evaluation formula for `gaussianPosteriorKernel`. -/
@[simp] lemma gaussianPosteriorKernel_apply (n d : ℕ) (ρ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianPosteriorKernel n d ρ x = multivariateGaussian (gaussianPosteriorMean ρ x)
      ((gaussianPosteriorPrecision n ρ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- `gaussianPosteriorKernel n d ρ` is a Markov kernel. -/
instance isMarkovKernel_gaussianPosteriorKernel (n d : ℕ) (ρ : ℝ) :
    IsMarkovKernel (gaussianPosteriorKernel n d ρ) :=
  ⟨fun x ↦ by rw [gaussianPosteriorKernel_apply]; infer_instance⟩

private noncomputable def piEuclEquiv (n d : ℕ) :
    (Fin n → Vec d) ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun q : Fin n × Fin d ↦ (x q.1).ofLp q.2
      invFun := fun y i ↦ WithLp.toLp 2 fun j : Fin d ↦ y.ofLp (i, j)
      left_inv := fun x ↦ by funext i; ext j; rfl
      right_inv := fun y ↦ by ext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; rfl
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; rfl }

private lemma cov_inner_stdGaussian {d : ℕ} (a b : Vec d) :
    cov[fun g ↦ ⟪a, g⟫_ℝ, fun g ↦ ⟪b, g⟫_ℝ; stdGaussian (Vec d)] = ⟪a, b⟫_ℝ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]

private lemma memLp_inner_fst_stdProd {n d : ℕ} (a : Vec d) :
    MemLp (fun p : Vec d × (Fin n → Vec d) ↦ ⟪a, p.1⟫_ℝ) 2 (stdProd n d) :=
  ((IsGaussian.hasGaussianLaw_id (μ := stdGaussian (Vec d))).map
    (innerSL ℝ a)).memLp_two.comp_measurePreserving
    (by rw [stdProd_def]; exact measurePreserving_fst)

private lemma memLp_inner_snd_stdProd {n d : ℕ} (i : Fin n) (a : Vec d) :
    MemLp (fun p : Vec d × (Fin n → Vec d) ↦ ⟪a, p.2 i⟫_ℝ) 2 (stdProd n d) :=
  ((IsGaussian.hasGaussianLaw_id (μ := stdGaussian (Vec d))).map
    (innerSL ℝ a)).memLp_two.comp_measurePreserving (by
      rw [stdProd_def]
      exact (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian (Vec d)) i).comp
        measurePreserving_snd)

private lemma cov_linear_stdGaussianProd (n d : ℕ) (c₀ d₀ : Vec d) (c d' : Fin n → Vec d) :
    cov[fun p ↦ ⟪c₀, p.1⟫_ℝ + ∑ i : Fin n, ⟪c i, p.2 i⟫_ℝ,
        fun p ↦ ⟪d₀, p.1⟫_ℝ + ∑ i : Fin n, ⟪d' i, p.2 i⟫_ℝ; stdProd n d] =
      ⟪c₀, d₀⟫_ℝ + ∑ i : Fin n, ⟪c i, d' i⟫_ℝ := by
  let ν := stdGaussian (Vec d); let νn := Measure.pi fun _ : Fin n ↦ ν
  have hprod : stdProd n d = ν.prod νn := rfl
  have hmemsum : ∀ f : Fin n → Vec d,
      MemLp (fun p : Vec d × (Fin n → Vec d) ↦ ∑ i : Fin n, ⟪f i, p.2 i⟫_ℝ) 2 (stdProd n d) :=
    fun f ↦ memLp_finsetSum Finset.univ fun i _ ↦ memLp_inner_snd_stdProd i (f i)
  have hind0i : ∀ i a b, cov[fun p ↦ ⟪a, p.1⟫_ℝ, fun p ↦ ⟪b, p.2 i⟫_ℝ; stdProd n d] = 0 :=
    fun i a b ↦ by
      rw [hprod]
      exact (indepFun_prod (innerSL ℝ a).continuous.measurable ((innerSL ℝ b).continuous.measurable
        |>.comp (measurable_pi_apply i))).covariance_eq_zero (memLp_inner_fst_stdProd a)
        (memLp_inner_snd_stdProd i b)
  have hindij : ∀ i j a b, i ≠ j →
      cov[fun p ↦ ⟪a, p.2 i⟫_ℝ, fun p ↦ ⟪b, p.2 j⟫_ℝ; stdProd n d] = 0 := by
    intro i j a b hij
    have h_ind := ((ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id).indepFun hij).comp (innerSL ℝ a).continuous.measurable
      (innerSL ℝ b).continuous.measurable
    have hcov_eq : cov[fun p : Vec d × (Fin n → Vec d) ↦ ⟪a, p.2 i⟫_ℝ,
        fun p : Vec d × (Fin n → Vec d) ↦ ⟪b, p.2 j⟫_ℝ; ν.prod νn] =
        cov[fun x : Fin n → Vec d ↦ ⟪a, x i⟫_ℝ, fun x ↦ ⟪b, x j⟫_ℝ; νn] := by
      have hmp := measurePreserving_snd (μ := ν) (ν := νn); conv_rhs => rw [← hmp.map_eq]
      exact (covariance_map_fun
        ((innerSL ℝ a).continuous.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
        ((innerSL ℝ b).continuous.measurable.comp (measurable_pi_apply j)).aestronglyMeasurable
        hmp.measurable.aemeasurable).symm
    rw [hprod, hcov_eq]
    exact h_ind.covariance_eq_zero
      (((IsGaussian.hasGaussianLaw_id (μ := ν)).map (innerSL ℝ a)).memLp_two.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ ν) i))
      (((IsGaussian.hasGaussianLaw_id (μ := ν)).map (innerSL ℝ b)).memLp_two.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ ν) j))
  have hcov_mp : ∀ (g : Vec d × (Fin n → Vec d) → Vec d),
      MeasurePreserving g (stdProd n d) (stdGaussian (Vec d)) → ∀ a b : Vec d,
      cov[fun p ↦ ⟪a, g p⟫_ℝ, fun p ↦ ⟪b, g p⟫_ℝ; stdProd n d] = ⟪a, b⟫_ℝ := fun g hmp a b ↦ by
    rw [← cov_inner_stdGaussian a b]; conv_rhs => rw [← hmp.map_eq]
    exact (covariance_map_fun (innerSL ℝ a).continuous.measurable.aestronglyMeasurable
      (innerSL ℝ b).continuous.measurable.aestronglyMeasurable hmp.measurable.aemeasurable).symm
  have hcov00 := hcov_mp Prod.fst (by rw [hprod]; exact measurePreserving_fst) c₀ d₀
  have hcovii := fun i ↦ hcov_mp (fun p ↦ p.2 i) (by
    rw [hprod]
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).comp measurePreserving_snd) (c i) (d' i)
  change cov[(fun p ↦ ⟪c₀, p.1⟫_ℝ) + (fun p ↦ ∑ i : Fin n, ⟪c i, p.2 i⟫_ℝ),
      (fun p ↦ ⟪d₀, p.1⟫_ℝ) + (fun p ↦ ∑ i : Fin n, ⟪d' i, p.2 i⟫_ℝ); stdProd n d] = _
  rw [covariance_add_left (memLp_inner_fst_stdProd c₀) (hmemsum c)
      ((memLp_inner_fst_stdProd d₀).add (hmemsum d')),
    covariance_add_right (memLp_inner_fst_stdProd c₀) (memLp_inner_fst_stdProd d₀) (hmemsum d'),
    covariance_add_right (hmemsum c) (memLp_inner_fst_stdProd d₀) (hmemsum d'), hcov00,
    covariance_fun_sum_right (fun i ↦ memLp_inner_snd_stdProd i (d' i))
      (memLp_inner_fst_stdProd c₀),
    covariance_fun_sum_left (fun i ↦ memLp_inner_snd_stdProd i (c i))
      (memLp_inner_fst_stdProd d₀),
    covariance_fun_sum_fun_sum (fun i ↦ memLp_inner_snd_stdProd i (c i))
      (fun i ↦ memLp_inner_snd_stdProd i (d' i)),
    Finset.sum_eq_zero fun i _ ↦ hind0i i c₀ (d' i),
    Finset.sum_eq_zero fun i _ ↦ by rw [covariance_comm, hind0i],
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji ↦ hindij i j (c i) (d' j) hji.symm), hcovii i]]
  ring

private lemma map_stdGaussianProd_eq_prior_compProd_sample (n d : ℕ) (ρ : ℝ) :
    (stdProd n d).map (fun p ↦ (ρ • p.1, fun i ↦ ρ • p.1 + p.2 i)) =
      gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d := by
  let ν := stdGaussian (Vec d); let νn := Measure.pi fun _ : Fin n ↦ ν
  have h_prior : ν.map (fun g₀ ↦ ρ • g₀) = gaussianPriorMeasure d ρ := by
    simpa [ν, gaussianPriorMeasure_def] using
      TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Vec d) Matrix.PosSemidef.one 0 ρ
  have h_prod : (stdProd n d).map (fun p : Vec d × (Fin n → Vec d) ↦ (ρ • p.1, p.2)) =
      (gaussianPriorMeasure d ρ).prod νn := by
    rw [stdProd_def, ← h_prior, show (fun p : Vec d × (Fin n → Vec d) ↦ (ρ • p.1, p.2)) =
        Prod.map (fun x : Vec d ↦ ρ • x) id from rfl,
      ← Measure.map_prod_map ν νn (continuous_const_smul ρ).measurable measurable_id,
      Measure.map_id]
  have h_m1 : Measurable (fun q : Vec d × (Fin n → Vec d) ↦ (q.1, fun i ↦ q.1 + q.2 i)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))
  have h_m2 : Measurable (fun p : Vec d × (Fin n → Vec d) ↦ (ρ • p.1, p.2)) :=
    ((continuous_const_smul ρ).measurable.comp measurable_fst).prodMk measurable_snd
  rw [show (fun p : Vec d × (Fin n → Vec d) ↦ (ρ • p.1, fun i ↦ ρ • p.1 + p.2 i)) =
      (fun q : Vec d × (Fin n → Vec d) ↦ (q.1, fun i ↦ q.1 + q.2 i)) ∘ (fun p ↦ (ρ • p.1, p.2))
      from rfl, ← Measure.map_map h_m1 h_m2, h_prod]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply h_m1 hs, Measure.prod_apply (h_m1 hs), Measure.compProd_apply hs]
  refine lintegral_congr_ae (ae_of_all _ fun μ ↦ ?_); dsimp only
  have h_add_meas : Measurable (fun (x : Fin n → Vec d) (i : Fin n) ↦ μ + x i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_const_add μ).comp (measurable_pi_apply i)
  rw [gaussianSampleKernel_apply, multivariateGaussian_one_eq_map_stdGaussian,
    ← Measure.pi_map_pi fun _ ↦ (measurable_const_add μ).aemeasurable,
    Measure.map_apply h_add_meas (measurable_prodMk_left hs)]
  rfl

private lemma map_stdGaussianProd_XVar_eq (n d : ℕ) (ρ : ℝ) :
    (stdProd n d).map (fun p ↦ fun i : Fin n ↦ ρ • p.1 + p.2 i) = gaussianMeanMarginal n d ρ := by
  have hm_X : Measurable (fun p : Vec d × (Fin n → Vec d) ↦ fun i : Fin n ↦ ρ • p.1 + p.2 i) :=
    measurable_pi_iff.mpr fun i ↦ ((continuous_const_smul ρ).measurable.comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hm_pair : Measurable (fun p : Vec d × (Fin n → Vec d) ↦
      (ρ • p.1, fun i : Fin n ↦ ρ • p.1 + p.2 i)) :=
    ((continuous_const_smul ρ).measurable.comp measurable_fst).prodMk hm_X
  rw [gaussianMeanMarginal_def, show (gaussianPriorMeasure d ρ).bind (gaussianSampleKernel n d) =
      (gaussianSampleKernel n d) ∘ₘ (gaussianPriorMeasure d ρ) from rfl,
    ← Measure.snd_compProd, ← map_stdGaussianProd_eq_prior_compProd_sample n d ρ, Measure.snd,
    Measure.map_map measurable_snd hm_pair]
  rfl

private lemma hasGaussianLaw_fst_stdProd (n d : ℕ) :
    HasGaussianLaw (Prod.fst : Vec d × (Fin n → Vec d) → Vec d) (stdProd n d) :=
  have : IsGaussian ((stdProd n d).map Prod.fst) := by
    rw [stdProd_def, (measurePreserving_fst (μ := stdGaussian (Vec d))
      (ν := Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d))).map_eq]; infer_instance
  IsGaussian.hasGaussianLaw measurable_fst.aemeasurable

private lemma hasLaw_smul_fst_add_smul_sum_snd (n d : ℕ) (c₀ c₁ : ℝ) :
    HasLaw (fun p : Vec d × (Fin n → Vec d) ↦ c₀ • p.1 + c₁ • ∑ i : Fin n, p.2 i)
      (multivariateGaussian 0 ((c₀ ^ 2 + (n : ℝ) * c₁ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (stdProd n d) := by
  let ν := stdGaussian (Vec d); let νn := Measure.pi fun _ : Fin n ↦ ν
  let f : Vec d × (Fin n → Vec d) → Vec d := fun p ↦ c₀ • p.1 + c₁ • ∑ i : Fin n, p.2 i
  have hsum_meas : Measurable (fun x : Fin n → Vec d ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hf_meas : Measurable f := ((continuous_const_smul c₀).measurable.comp measurable_fst).add
    ((continuous_const_smul c₁).measurable.comp (hsum_meas.comp measurable_snd))
  have h_sum : HasGaussianLaw (fun p : Vec d × (Fin n → Vec d) ↦ ∑ i : Fin n, p.2 i)
      (stdProd n d) := by
    have h_pi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id
    have h_sum_νn := h_pi.hasGaussianLaw_fun_sum fun i ↦
      ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw).hasGaussianLaw
    have : IsGaussian ((stdProd n d).map (fun p : Vec d × (Fin n → Vec d) ↦ ∑ i : Fin n, p.2 i)) :=
      by rw [stdProd_def, show (fun p : Vec d × (Fin n → Vec d) ↦ ∑ i : Fin n, p.2 i) =
            (fun x : Fin n → Vec d ↦ ∑ i : Fin n, x i) ∘ Prod.snd from rfl,
          ← Measure.map_map hsum_meas measurable_snd,
          (measurePreserving_snd (μ := ν) (ν := νn)).map_eq]; exact h_sum_νn.isGaussian_map
    exact IsGaussian.hasGaussianLaw (hsum_meas.comp measurable_snd).aemeasurable
  have hf_lin : f = (c₀ • ContinuousLinearMap.fst ℝ (Vec d) (Vec d) +
      c₁ • ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) ∘
      (fun p : Vec d × (Fin n → Vec d) ↦ (p.1, ∑ i : Fin n, p.2 i)) := by funext p; simp [f]
  have : IsGaussian ((stdProd n d).map f) :=
    (hf_lin ▸ ((indepFun_prod measurable_id hsum_meas).hasGaussianLaw
      (hasGaussianLaw_fst_stdProd n d) h_sum).map _).isGaussian_map
  have hS : ((c₀ ^ 2 + (n : ℝ) * c₁ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  refine ⟨hf_meas.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · simp only [id_eq]
    rw [integral_id_multivariateGaussian,
      integral_map (f := fun x : Vec d ↦ x) hf_meas.aemeasurable measurable_id.aestronglyMeasurable]
    have h_int1 : Integrable (fun p : Vec d × (Fin n → Vec d) ↦ p.1) (stdProd n d) :=
      (IsGaussian.memLp_two_id.comp_measurePreserving
        (by rw [stdProd_def]; exact measurePreserving_fst)).integrable one_le_two
    have h_int2 : ∀ i : Fin n, Integrable (fun p : Vec d × (Fin n → Vec d) ↦ p.2 i) (stdProd n d) :=
      fun i ↦ (IsGaussian.memLp_two_id.comp_measurePreserving (by
        rw [stdProd_def]
        exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).comp
          measurePreserving_snd)).integrable one_le_two
    have h_p_id : ∀ {g : Vec d × (Fin n → Vec d) → Vec d},
        MeasurePreserving g (stdProd n d) (stdGaussian (Vec d)) →
        ∫ p, g p ∂stdProd n d = 0 := fun {g} hmp ↦ by
      change ∫ p, id (g p) ∂stdProd n d = 0
      rw [← integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable, hmp.map_eq]
      exact integral_id_stdGaussian
    have h_p1 : ∫ p : Vec d × (Fin n → Vec d), p.1 ∂stdProd n d = 0 :=
      h_p_id (by rw [stdProd_def]; exact measurePreserving_fst)
    have h_p2 : ∀ i : Fin n, ∫ p : Vec d × (Fin n → Vec d), p.2 i ∂stdProd n d = 0 := fun i ↦
      h_p_id (by rw [stdProd_def]; exact
        (measurePreserving_eval (fun _ : Fin n ↦ ν) i).comp measurePreserving_snd)
    have h_s1 : Integrable (fun p : Vec d × (Fin n → Vec d) ↦ c₀ • p.1) (stdProd n d) :=
      h_int1.smul c₀
    have h_s2 : Integrable (fun p : Vec d × (Fin n → Vec d) ↦ c₁ • ∑ i : Fin n, p.2 i)
        (stdProd n d) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ h_int2 i).smul c₁
    simp only [f]
    rw [integral_add h_s1 h_s2, integral_smul, integral_smul, h_p1,
      integral_finsetSum Finset.univ fun i _ ↦ h_int2 i]
    simp [h_p2]
  · ext u w
    have hcov_map : cov[fun x : Vec d ↦ ⟪u, x⟫_ℝ, fun x : Vec d ↦ ⟪w, x⟫_ℝ; (stdProd n d).map f] =
        cov[fun p ↦ ⟪u, f p⟫_ℝ, fun p ↦ ⟪w, f p⟫_ℝ; stdProd n d] :=
      covariance_map_fun (innerSL ℝ u).continuous.measurable.aestronglyMeasurable
        (innerSL ℝ w).continuous.measurable.aestronglyMeasurable hf_meas.aemeasurable
    rw [covarianceBilin_multivariateGaussian hS,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, hcov_map]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [show u.ofLp ⬝ᵥ w.ofLp = ⟪u, w⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
    have h_inner_eq : ∀ v : Vec d, (fun p ↦ ⟪v, f p⟫_ℝ) =
        fun p ↦ ⟪c₀ • v, p.1⟫_ℝ + ∑ i : Fin n, ⟪c₁ • v, p.2 i⟫_ℝ := fun v ↦ by
      funext p; simp [f, inner_add_right, inner_smul_right, inner_sum, real_inner_smul_left,
        Finset.mul_sum]
    rw [h_inner_eq u, h_inner_eq w, cov_linear_stdGaussianProd]
    simp only [real_inner_smul_left, real_inner_smul_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring

/-- Posterior swap factorization (`clm:posterior-gauss`): swapping $(\mu, X)$ gives the product
of the sample marginal and the conjugate Gaussian posterior kernel. -/
theorem map_swap_gaussianPrior_compProd_sampleKernel (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d).map Prod.swap =
      gaussianMeanMarginal n d ρ ⊗ₘ gaussianPosteriorKernel n d ρ := by
  let ν := stdGaussian (Vec d); let νn := Measure.pi fun _ : Fin n ↦ ν; let P₀ := stdProd n d
  let μVar : Vec d × (Fin n → Vec d) → Vec d := fun p ↦ ρ • p.1
  let XVar : Vec d × (Fin n → Vec d) → (Fin n → Vec d) := fun p i ↦ ρ • p.1 + p.2 i
  let ηVar : Vec d × (Fin n → Vec d) → Vec d := fun p ↦ μVar p - gaussianPosteriorMean ρ (XVar p)
  let eX := piEuclEquiv n d
  let XEucl : Vec d × (Fin n → Vec d) → EuclideanSpace ℝ (Fin n × Fin d) := eX ∘ XVar
  have h_mX : Measurable XVar := measurable_pi_iff.mpr fun i ↦
    ((continuous_const_smul ρ).measurable.comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd)
  have h_mPair : Measurable (fun p : Vec d × (Fin n → Vec d) ↦ (μVar p, XVar p)) :=
    ((continuous_const_smul ρ).measurable.comp measurable_fst).prodMk h_mX
  have h_swap : (gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d).map Prod.swap =
      P₀.map (fun p ↦ (XVar p, μVar p)) := by
    rw [← map_stdGaussianProd_eq_prior_compProd_sample n d ρ,
      Measure.map_map measurable_swap h_mPair]; rfl
  let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  have h_gauss_pair : HasGaussianLaw (fun p ↦ (ηVar p, XEucl p)) P₀ := by
    have h_snd : HasGaussianLaw (eX ∘ Prod.snd) P₀ := by
      have h_pi_gauss := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ ν)
        (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).hasGaussianLaw fun i ↦
        ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw).hasGaussianLaw
      have h_snd_gauss : HasGaussianLaw Prod.snd P₀ := by
        have : IsGaussian (P₀.map Prod.snd) := by
          rw [show P₀ = stdProd n d from rfl, stdProd_def,
            (measurePreserving_snd (μ := ν) (ν := νn)).map_eq]
          simpa using h_pi_gauss.isGaussian_map
        exact IsGaussian.hasGaussianLaw measurable_snd.aemeasurable
      exact h_snd_gauss.map eX.toContinuousLinearMap
    have h_base := (indepFun_prod measurable_id eX.continuous.measurable).hasGaussianLaw
      (hasGaussianLaw_fst_stdProd n d) h_snd
    let L : (Vec d × EuclideanSpace ℝ (Fin n × Fin d)) →ₗ[ℝ]
        (Vec d × EuclideanSpace ℝ (Fin n × Fin d)) :=
      { toFun := fun q ↦ let x := fun i ↦ ρ • q.1 + eX.symm q.2 i
          (ρ • q.1 - ((n : ℝ) / n') • sampleMean x, eX x)
        map_add' := fun ⟨q₁₁, q₁₂⟩ ⟨q₂₁, q₂₂⟩ ↦ by
          have hsum_add : (fun i ↦ ρ • (q₁₁ + q₂₁) + eX.symm (q₁₂ + q₂₂) i) =
              (fun i ↦ ρ • q₁₁ + eX.symm q₁₂ i) + (fun i ↦ ρ • q₂₁ + eX.symm q₂₂ i) := by
            funext i; simp only [Pi.add_apply, map_add, smul_add]; abel
          have h_sm_add : sampleMean ((fun i ↦ ρ • q₁₁ + eX.symm q₁₂ i) +
                fun i ↦ ρ • q₂₁ + eX.symm q₂₂ i) =
              sampleMean (fun i ↦ ρ • q₁₁ + eX.symm q₁₂ i) +
                sampleMean (fun i ↦ ρ • q₂₁ + eX.symm q₂₂ i) := by
            simp only [sampleMean_def, Pi.add_apply, Finset.sum_add_distrib, smul_add]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, Prod.snd_add]
            rw [hsum_add, h_sm_add, smul_add, smul_add]; abel
          · simp only [Prod.fst_add, Prod.snd_add]; rw [hsum_add, map_add]
        map_smul' := fun c ⟨q₁, q₂⟩ ↦ by
          have hsum_smul : (fun i ↦ ρ • (c • q₁) + eX.symm (c • q₂) i) =
              fun i ↦ c • (ρ • q₁ + eX.symm q₂ i) := by
            funext i; simp only [map_smul, smul_add, smul_comm c ρ]; rfl
          have h_sm_smul : sampleMean (fun i ↦ c • (ρ • q₁ + eX.symm q₂ i)) =
              c • sampleMean (fun i ↦ ρ • q₁ + eX.symm q₂ i) := by
            rw [sampleMean_def, sampleMean_def, ← Finset.smul_sum, smul_comm]
          refine Prod.ext ?_ ?_
          · simp only [Prod.smul_fst, Prod.smul_snd]
            rw [hsum_smul, h_sm_smul, smul_sub, RingHom.id_apply, smul_comm c ρ,
              smul_comm c ((n : ℝ) / n')]
          · simp only [Prod.smul_fst, Prod.smul_snd]
            rw [hsum_smul]; exact eX.map_smul c (fun i ↦ ρ • q₁ + eX.symm q₂ i) }
    rw [show (fun p ↦ (ηVar p, XEucl p)) = L.toContinuousLinearMap ∘
        (fun p ↦ (p.1, (eX ∘ Prod.snd) p)) from by
      funext p; simp [L, ηVar, XEucl, μVar, XVar, gaussianPosteriorMean_def, n']]
    exact h_base.map L.toContinuousLinearMap
  let c₀ : ℝ := (1 - (if n = 0 then (0 : ℝ) else (n : ℝ) / n')) * ρ
  let c₁ : ℝ := -(if n = 0 then (0 : ℝ) else n'⁻¹)
  have hη_eq : ηVar = fun p : Vec d × (Fin n → Vec d) ↦ c₀ • p.1 + c₁ • ∑ i : Fin n, p.2 i := by
    funext p; rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn, ηVar, μVar, XVar, gaussianPosteriorMean_def, c₀, c₁]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h_sm : sampleMean (fun i : Fin n ↦ ρ • p.1 + p.2 i) =
          ρ • p.1 + (n : ℝ)⁻¹ • ∑ i : Fin n, p.2 i := by
        rw [sampleMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
          inv_mul_cancel₀ hn_pos.ne', one_smul]
      simp only [ηVar, μVar, XVar, gaussianPosteriorMean_def, h_sm, smul_add, smul_smul, c₀, c₁,
        hn.ne', ↓reduceIte, n']
      have h_mul : ((n : ℝ) / gaussianPosteriorPrecision n ρ) * (n : ℝ)⁻¹ =
          (gaussianPosteriorPrecision n ρ)⁻¹ := by field_simp [hn_pos.ne']
      rw [h_mul]
      ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hη_expr : ∀ (u : Vec d) p,
      ⟪u, ηVar p⟫_ℝ = ⟪c₀ • u, p.1⟫_ℝ + ∑ i : Fin n, ⟪c₁ • u, p.2 i⟫_ℝ := fun u p ↦ by
    rw [hη_eq, inner_add_right, inner_smul_right, inner_smul_right, inner_sum, real_inner_smul_left]
    simp [Finset.mul_sum, real_inner_smul_left]
  have heX_apply : ∀ x i j, (eX x).ofLp (i, j) = (x i).ofLp j := fun _ _ _ ↦ rfl
  have hX_expr : ∀ (v : EuclideanSpace ℝ (Fin n × Fin d)) p, ⟪v, XEucl p⟫_ℝ =
      ⟪ρ • ∑ i : Fin n, WithLp.toLp 2 (fun j ↦ v.ofLp (i, j)), p.1⟫_ℝ +
        ∑ i : Fin n, ⟪WithLp.toLp 2 (fun j ↦ v.ofLp (i, j)), p.2 i⟫_ℝ := fun v p ↦ by
    simp only [XEucl, Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type, heX_apply, XVar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h_ofLp_sum : ∀ s : Finset (Fin n),
        (∑ i ∈ s, (WithLp.toLp 2 (fun k ↦ v.ofLp (i, k)) : Vec d)).ofLp j =
          ∑ i ∈ s, v.ofLp (i, j) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [h_ofLp_sum Finset.univ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h_ind_eucl : IndepFun ηVar XEucl P₀ := by
    refine h_gauss_pair.indepFun_of_covariance_inner fun u v ↦ ?_
    simp_rw [hη_expr u, hX_expr v]; rw [cov_linear_stdGaussianProd]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [real_inner_smul_left, real_inner_smul_right, inner_sum, Finset.mul_sum]
      have h_coeff : c₀ * ρ + c₁ = 0 := by
        dsimp [c₀, c₁]; simp only [hn.ne', ↓reduceIte]
        have hn'_def : n' = n + ρ⁻¹ ^ 2 := rfl
        field_simp [hn'_pos.ne', hρ.ne']; rw [hn'_def]; field_simp [hρ.ne']; ring
      simp_rw [← Finset.mul_sum]
      linear_combination (∑ i : Fin n, ⟪u, WithLp.toLp 2 (fun j ↦ v.ofLp (i, j))⟫_ℝ) * h_coeff
  have h_ind : IndepFun XVar ηVar P₀ :=
    (h_ind_eucl.symm).comp eX.symm.continuous.measurable measurable_id
  have h_var_coeff : c₀ ^ 2 + (n : ℝ) * c₁ ^ 2 = n'⁻¹ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hn'_eq : n' = ρ⁻¹ ^ 2 := by simp [n', gaussianPosteriorPrecision_def]
      simp [c₀, c₁, hn'_eq, inv_pow]
    · dsimp [c₀, c₁]; simp only [hn.ne', ↓reduceIte]
      have hn'_def : n' = n + ρ⁻¹ ^ 2 := rfl
      field_simp [hn'_pos.ne', hρ.ne']; rw [hn'_def]; field_simp [hρ.ne']; ring
  have hη_law : P₀.map ηVar = multivariateGaussian 0 (n'⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [hη_eq, (hasLaw_smul_fst_add_smul_sum_snd n d c₀ c₁).map_eq, h_var_coeff]
  have h_post_add : ∀ x : Fin n → Vec d,
      (P₀.map ηVar).map (fun η ↦ gaussianPosteriorMean ρ x + η) =
        gaussianPosteriorKernel n d ρ x := fun x ↦ by
    rw [hη_law, gaussianPosteriorKernel_apply]
    simpa [add_comm] using TauCeti.Probability.map_affine_multivariateGaussian (0 : Vec d)
      (Matrix.PosSemidef.one.smul (inv_nonneg.mpr hn'_pos.le)) 1 (gaussianPosteriorMean ρ x)
  have h_mη : Measurable ηVar := ((continuous_const_smul ρ).measurable.comp measurable_fst).sub
    ((measurable_gaussianPosteriorMean n d ρ).comp h_mX)
  have h_m_add :
      Measurable (fun q : (Fin n → Vec d) × Vec d ↦ (q.1, gaussianPosteriorMean ρ q.1 + q.2)) :=
    measurable_fst.prodMk
      (((measurable_gaussianPosteriorMean n d ρ).comp measurable_fst).add measurable_snd)
  rw [h_swap, show (fun p : Vec d × (Fin n → Vec d) ↦ (XVar p, μVar p)) =
      (fun q : (Fin n → Vec d) × Vec d ↦ (q.1, gaussianPosteriorMean ρ q.1 + q.2)) ∘
        (fun p ↦ (XVar p, ηVar p)) from by funext p; simp [ηVar],
    ← Measure.map_map h_m_add (h_mX.prodMk h_mη),
    (indepFun_iff_map_prod_eq_prod_map_map h_mX.aemeasurable h_mη.aemeasurable).mp h_ind,
    map_stdGaussianProd_XVar_eq]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply h_m_add hs, Measure.prod_apply (h_m_add hs), Measure.compProd_apply hs]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [← h_post_add x, Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]; rfl

/-- Regular conditional distribution of $\mu$ given $X$ (`clm:posterior-gauss`). -/
theorem gaussian_posterior_condDistrib_ae (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    condDistrib Prod.fst Prod.snd (gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d) =ᵐ[
      gaussianMeanMarginal n d ρ] gaussianPosteriorKernel n d ρ := by
  have h_snd : (gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d).map Prod.snd =
      gaussianMeanMarginal n d ρ := by
    rw [gaussianMeanMarginal_def, show (gaussianPriorMeasure d ρ).bind (gaussianSampleKernel n d) =
        (gaussianSampleKernel n d) ∘ₘ (gaussianPriorMeasure d ρ) from rfl,
      ← Measure.snd_compProd]; rfl
  rw [← h_snd]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_snd measurable_fst ?_
  rw [h_snd]; exact map_swap_gaussianPrior_compProd_sampleKernel n d hρ

/-- Centered posterior residual $\eta = \mu - \bar{\mu}(x)$ under `gaussianPosteriorKernel`
has law $\mathcal{N}(0, (n')^{-1} I_d)$. -/
lemma gaussianPosteriorKernel_map_sub_eq (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianPosteriorKernel n d ρ x).map (fun μ ↦ μ - gaussianPosteriorMean ρ x) =
      multivariateGaussian 0 ((gaussianPosteriorPrecision n ρ)⁻¹ •
        (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussianPosteriorKernel_apply]
  simpa [sub_eq_add_neg] using TauCeti.Probability.map_affine_multivariateGaussian
    (gaussianPosteriorMean ρ x) (Matrix.PosSemidef.one.smul (inv_nonneg.mpr
      (gaussianPosteriorPrecision_pos n hρ).le)) 1 (-gaussianPosteriorMean ρ x)

/-- Representation of $\mathcal{N}(0, s I_d)$ ($s \ge 0$) as the Euclidean pushforward of i.i.d.
1D Gaussians $\mathcal{N}(0, s)^{\otimes d}$. -/
lemma multivariateGaussian_smul_one_eq_map_pi (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    multivariateGaussian 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal s)).map (WithLp.toLp 2) := by
  have h_map : (stdGaussian (Vec d)).map (fun g ↦ √s • g) =
      multivariateGaussian 0 (s • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa [Real.sq_sqrt hs] using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : Vec d) Matrix.PosSemidef.one 0 (√s)
  have h_pi : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
      (fun (v : Fin d → ℝ) (j : Fin d) ↦ √s * v j) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal s) := by
    rw [Measure.pi_map_pi fun _ ↦ (measurable_const_mul (√s)).aemeasurable]
    congr 1; funext _; rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; apply NNReal.eq; simp [Real.sq_sqrt hs, Real.coe_toNNReal _ hs]
  have hm_mul : Measurable fun (v : Fin d → ℝ) (j : Fin d) ↦ √s * v j :=
    measurable_pi_iff.mpr fun j ↦ (measurable_const_mul (√s)).comp (measurable_pi_apply j)
  rw [← h_map, ← map_pi_eq_stdGaussian, Measure.map_map (continuous_const_smul (√s)).measurable
    (WithLp.measurable_toLp 2 _), ← h_pi, Measure.map_map (WithLp.measurable_toLp 2 _) hm_mul]
  congr 1

/-- Marginal law of the sample mean $\bar{X}$ under `gaussianMeanMarginal n d ρ`:
$\bar{X} \sim \mathcal{N}(0, (\rho^2 + 1/n) I_d)$. -/
theorem gaussianSampleMean_hasLaw {n d : ℕ} (hn : 0 < n) (ρ : ℝ) :
    HasLaw (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ sampleMean x)
      (multivariateGaussian 0 ((ρ ^ 2 + (n : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (gaussianMeanMarginal n d ρ) := by
  let XVar : Vec d × (Fin n → Vec d) → (Fin n → Vec d) := fun p i ↦ ρ • p.1 + p.2 i
  have h_XVar_meas : Measurable XVar := measurable_pi_iff.mpr fun i ↦
    ((continuous_const_smul ρ).measurable.comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨(measurable_sampleMean n d).aemeasurable, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_sm_eq : (sampleMean ∘ XVar) = fun p : Vec d × (Fin n → Vec d) ↦
      ρ • p.1 + (n : ℝ)⁻¹ • ∑ i : Fin n, p.2 i := by
    funext p; rw [Function.comp_apply, sampleMean_def]
    simp only [XVar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel_left₀ hn_pos.ne']
  have h_coeff : ρ ^ 2 + (n : ℝ) * (n : ℝ)⁻¹ ^ 2 = ρ ^ 2 + (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  rw [← map_stdGaussianProd_XVar_eq n d ρ, Measure.map_map (measurable_sampleMean n d) h_XVar_meas,
    h_sm_eq, (hasLaw_smul_fst_add_smul_sum_snd n d ρ (n : ℝ)⁻¹).map_eq, h_coeff]

end GaussianPosterior

/-! ### 4. Gaussian empirical covariance bound (`fact:covariance-new`) -/

section EmpiricalCovarianceBound
open scoped Matrix.Norms.L2Operator

private lemma opNorm_mul_transpose_self {d n : ℕ} (G : Matrix (Fin d) (Fin n) ℝ) :
    ‖(G * Gᵀ).toEuclideanLin.toContinuousLinearMap‖ =
      ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  change ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (G * Gᵀ)‖ =
    ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) G‖ ^ 2
  rw [← Matrix.l2_opNorm_def, ← Matrix.l2_opNorm_def]
  have h_mul : ‖G * Gᵀ‖ = ‖Gᵀ‖ * ‖Gᵀ‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self Gᵀ
  have h_tr : ‖Gᵀ‖ = ‖G‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose G
  rw [h_mul, h_tr, sq]

/-- The $\ell_2$ operator norm of the $d \times d$ identity matrix is at most $1$. -/
lemma opNorm_one_le (d : ℕ) : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  have h_id : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (1 : Matrix (Fin d) (Fin d) ℝ) = ContinuousLinearMap.id ℝ (Vec d) := by ext v j; simp
  rw [h_id]; exact ContinuousLinearMap.norm_id_le

private lemma opNorm_one_clm_le (d : ℕ) :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  change ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1
  rw [← Matrix.l2_opNorm_def]; exact opNorm_one_le d

private def addCols {n d : ℕ} (μ : Vec d) (G : Matrix (Fin d) (Fin n) ℝ) : Fin n → Vec d :=
  fun i ↦ μ + WithLp.toLp 2 fun j ↦ G j i

private lemma measurable_addCols {n d : ℕ} (μ : Vec d) : Measurable (addCols (n := n) μ) :=
  measurable_pi_iff.mpr fun _i ↦ measurable_const.add
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _j ↦ Matrix.measurable_apply))

private def piFunToEucl (n d : ℕ) (f : Fin n → Fin d → ℝ) : EuclideanSpace ℝ (Fin n × Fin d) :=
  WithLp.toLp 2 fun p : Fin n × Fin d ↦ f p.1 p.2

private def piVecToPiFun (n d : ℕ) (f : Fin n → Vec d) : Fin n → Fin d → ℝ :=
  fun i ↦ (f i).ofLp

private lemma measurable_piFunToEucl (n d : ℕ) : Measurable (piFunToEucl n d) :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

private lemma measurable_piVecToPiFun (n d : ℕ) : Measurable (piVecToPiFun n d) :=
  measurable_pi_iff.mpr fun i ↦ (WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i)

private lemma map_cols_add_stdGaussianMatrix {n d : ℕ} (μ : Vec d) :
    (TauCeti.Probability.stdGaussianMatrix d n).map (addCols (n := n) μ) =
      Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1 := by
  let e := piEuclEquiv n d
  let mVec : EuclideanSpace ℝ (Fin n × Fin d) := WithLp.toLp 2 fun p : Fin n × Fin d ↦ μ.ofLp p.2
  have hmp_mat : MeasurePreserving
      ((fun G : Matrix (Fin n) (Fin d) ℝ ↦
        WithLp.toLp 2 fun p : Fin n × Fin d ↦ G p.1 p.2) ∘ Matrix.transpose)
      (TauCeti.Probability.stdGaussianMatrix d n)
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) :=
    (TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n d).comp
      ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply,
        TauCeti.Probability.map_transpose_stdGaussianMatrix d n⟩
  have hmap_L : ((TauCeti.Probability.stdGaussianMatrix d n).map (addCols (n := n) μ)).map e =
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))).map (fun x ↦ mVec + x) := by
    rw [Measure.map_map e.continuous.measurable (measurable_addCols μ),
      show (e ∘ addCols (n := n) μ) = (fun x ↦ mVec + x) ∘
        ((fun G : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin d ↦ G p.1 p.2) ∘
          Matrix.transpose) by funext G; ext ⟨i, j⟩; rfl,
      ← Measure.map_map (measurable_const_add mVec) hmp_mat.measurable, hmp_mat.map_eq]
  have hmap_R : (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1).map e =
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))).map (fun x ↦ mVec + x) := by
    have h_pi_eq : (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1) =
        (Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d)).map (fun f i ↦ μ + f i) := by
      rw [multivariateGaussian_one_eq_map_stdGaussian,
        Measure.pi_map_pi fun _ ↦ (measurable_const_add μ).aemeasurable]
    have h_of_map : (stdGaussian (Vec d)).map (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) =
        Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 _)
        (WithLp.measurable_toLp 2 _), show (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) ∘
        WithLp.toLp 2 = id from funext fun _ ↦ rfl, Measure.map_id]
    have hmp1 : MeasurePreserving (piVecToPiFun n d)
        (Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d))
        (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
      measurePreserving_pi (fun _ : Fin n ↦ stdGaussian (Vec d))
        (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
        (fun _ ↦ ⟨WithLp.measurable_ofLp 2 _, h_of_map⟩)
    have hunc : Measurable (fun f : Fin n → Fin d → ℝ ↦ fun p : Fin n × Fin d ↦ f p.1 p.2) :=
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    have hpi_eucl : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦
        gaussianReal 0 1).map (piFunToEucl n d) =
        stdGaussian (EuclideanSpace ℝ (Fin n × Fin d)) := by
      rw [← map_pi_eq_stdGaussian, show piFunToEucl n d = (WithLp.toLp 2) ∘
          fun f : Fin n → Fin d → ℝ ↦ fun p : Fin n × Fin d ↦ f p.1 p.2 from rfl,
        ← Measure.map_map (WithLp.measurable_toLp 2 _) hunc]
      congr 1; refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hunc (MeasurableSet.univ_pi hs),
        show (fun f : Fin n → Fin d → ℝ ↦ fun p : Fin n × Fin d ↦ f p.1 p.2) ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun j : Fin d ↦ s (i, j) by
          ext f; simp [Set.mem_pi],
        Measure.pi_pi]
      simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
    have hmp2 : MeasurePreserving (piFunToEucl n d ∘ piVecToPiFun n d)
        (Measure.pi fun _ : Fin n ↦ stdGaussian (Vec d))
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) :=
      ⟨(measurable_piFunToEucl n d).comp (measurable_piVecToPiFun n d),
        by rw [← Measure.map_map (measurable_piFunToEucl n d) (measurable_piVecToPiFun n d),
          hmp1.map_eq, hpi_eucl]⟩
    have hm_add_f : Measurable (fun (f : Fin n → Vec d) (i : Fin n) ↦ μ + f i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_const_add μ).comp (measurable_pi_apply i)
    rw [h_pi_eq, Measure.map_map e.continuous.measurable hm_add_f,
      show (e ∘ fun f : Fin n → Vec d ↦ fun i ↦ μ + f i) =
        (fun x ↦ mVec + x) ∘ (piFunToEucl n d ∘ piVecToPiFun n d) by funext f; ext ⟨i, j⟩; rfl,
      ← Measure.map_map (measurable_const_add mVec) hmp2.measurable, hmp2.map_eq]
  have hinv := congrArg (Measure.map e.symm) (hmap_L.trans hmap_R.symm)
  have hid_e : (e.symm ∘ e) = id := funext fun f ↦ e.symm_apply_apply f
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable, hid_e,
    Measure.map_id, Measure.map_id] at hinv

private lemma empCov_addCols {n d : ℕ} (μ : Vec d) (G : Matrix (Fin d) (Fin n) ℝ) :
    empCov μ (addCols (n := n) μ G) = (n : ℝ)⁻¹ • (G * Gᵀ) := by
  rw [empCov_def]; congr 1; ext j k
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ∀ r, (addCols (n := n) μ G i - μ).ofLp r = G r i := fun r ↦ by
    dsimp [addCols]; ring
  rw [hsub j, hsub k]

private lemma opNorm_empCov_addCols {n d : ℕ} (μ : Vec d) (G : Matrix (Fin d) (Fin n) ℝ) :
    ‖(empCov μ (addCols (n := n) μ G)).toEuclideanLin.toContinuousLinearMap‖ =
      (n : ℝ)⁻¹ * ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  have hclm : ((n : ℝ)⁻¹ • (G * Gᵀ)).toEuclideanLin.toContinuousLinearMap =
      (n : ℝ)⁻¹ • (G * Gᵀ).toEuclideanLin.toContinuousLinearMap := by
    ext v j
    simp only [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.smul_mulVec, PiLp.smul_apply, smul_eq_mul]
  rw [empCov_addCols μ G, hclm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    opNorm_mul_transpose_self]

/-- Gaussian empirical covariance operator-norm tail bound (`fact:covariance-new`):
$\Pr_{X_1,\dots,X_n \sim \mathcal{N}(\mu, I_d)}(\|\widehat{\Sigma}_\mu(X)\|_{\mathrm{op}} > 9d/n)
\le e^{-d/2}$ for $0 < n \le d$. -/
theorem gaussian_empCov_opNorm_tail_le {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1).real
        {x | 9 * (d : ℝ) / n < ‖(empCov μ x).toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-(d : ℝ) / 2) := by
  have h_emp_meas : Measurable (fun x : Fin n → Vec d ↦
      (empCov μ x).toEuclideanLin.toContinuousLinearMap) := by
    let φ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Vec d →L[ℝ] Vec d) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact (LinearMap.continuous_of_finiteDimensional φ).measurable.comp
      ((continuous_empCov n d).comp (continuous_const.prodMk continuous_id)).measurable
  have h_set_meas : MeasurableSet
      {x : Fin n → Vec d | 9 * (d : ℝ) / n < ‖(empCov μ x).toEuclideanLin.toContinuousLinearMap‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp h_emp_meas)
  rw [← map_cols_add_stdGaussianMatrix μ, map_measureReal_apply (measurable_addCols μ) h_set_meas]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_norm_Id := opNorm_one_clm_le d; have h_norm_In := opNorm_one_clm_le n
  let Id : Matrix (Fin d) (Fin d) ℝ := 1; let In : Matrix (Fin n) (Fin n) ℝ := 1
  have h_sub : addCols (n := n) μ ⁻¹'
      {x | 9 * (d : ℝ) / n < ‖(empCov μ x).toEuclideanLin.toContinuousLinearMap‖} ⊆
      {G : Matrix (Fin d) (Fin n) ℝ |
        ‖Id.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Inᵀ * In).trace +
          Real.sqrt (Idᵀ * Id).trace * ‖In.toEuclideanLin.toContinuousLinearMap‖ +
          √d * ‖Id.toEuclideanLin.toContinuousLinearMap‖ *
            ‖In.toEuclideanLin.toContinuousLinearMap‖ <
          ‖(Id * G * In).toEuclideanLin.toContinuousLinearMap‖} := by
    intro G hG
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, opNorm_empCov_addCols] at hG ⊢
    have h_sq_gt : (3 * √d) ^ 2 < ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
      have h9 : 9 * (d : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
        have := mul_lt_mul_of_pos_left hG hn_pos
        rwa [mul_div_cancel₀ _ hn_pos.ne', ← mul_assoc,
          mul_inv_cancel₀ hn_pos.ne', one_mul] at this
      simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), show (3 : ℝ) ^ 2 = 9 by norm_num]
        using h9
    have h_gt : 3 * √d < ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
      by_contra hle
      exact absurd h_sq_gt (not_lt.mpr (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hle) 2))
    have h_snd : √n ≤ √d := Real.sqrt_le_sqrt (Nat.cast_le.mpr hnd)
    have h_thr_le :
        ‖Id.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Inᵀ * In).trace +
          Real.sqrt (Idᵀ * Id).trace * ‖In.toEuclideanLin.toContinuousLinearMap‖ +
          √d * ‖Id.toEuclideanLin.toContinuousLinearMap‖ *
            ‖In.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √d := by
      simp only [Id, In, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
      calc _ ≤ 1 * √n + √d * 1 + √d * 1 * 1 := by gcongr
        _ ≤ 1 * √d + √d * 1 + √d * 1 * 1 := by gcongr
        _ = 3 * √d := by ring
    rw [show Id * G * In = G by simp [Id, In]]; exact h_thr_le.trans_lt h_gt
  have h_bound := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
    Id In (Real.sqrt_nonneg d)
  exact (measureReal_mono h_sub).trans
    (h_bound.trans_eq (by rw [Real.sq_sqrt (Nat.cast_nonneg d)]))

/-- Joint-measure empirical covariance operator-norm tail bound (`G₅` failure bound). -/
theorem gaussianJoint_empCov_opNorm_tail_le {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) (ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] :
    (gaussianJointMeasure n d ρ A).real
        {p | 9 * (d : ℝ) / n < ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-(d : ℝ) / 2) := by
  let S : Set (Vec d × (Fin n → Vec d)) :=
    {q | 9 * (d : ℝ) / n < ‖(empCov q.1 q.2).toEuclideanLin.toContinuousLinearMap‖}
  have h_fst : (gaussianJointMeasure n d ρ A).map Prod.fst =
      gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d := by
    rw [gaussianJointMeasure_def]; exact Measure.fst_compProd _ _
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_empCov_clm n d))
  rw [show {p : (Vec d × (Fin n → Vec d)) × Vec d |
        9 * (d : ℝ) / n < ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖} =
      Prod.fst ⁻¹' S from rfl,
    ← map_measureReal_apply measurable_fst hS_meas, h_fst, Measure.real,
    Measure.compProd_apply hS_meas]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  calc ∫⁻ μ, gaussianSampleKernel n d μ (Prod.mk μ ⁻¹' S) ∂gaussianPriorMeasure d ρ
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-(d : ℝ) / 2)) ∂gaussianPriorMeasure d ρ := by
        refine lintegral_mono fun μ ↦ ?_
        rw [gaussianSampleKernel_apply, ← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (gaussian_empCov_opNorm_tail_le hn hnd μ)
    _ = ENNReal.ofReal (Real.exp (-(d : ℝ) / 2)) := by simp

end EmpiricalCovarianceBound

end Papers.arxiv_2610_36458
