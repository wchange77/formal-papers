module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Discrete-Time State-Space Models, Smoothing Problem, and Chapman–Kolmogorov

Formalization of Section II-A and II-B1–B2 of Kullberg, Skoglund, Skog, and Hendeby,
*Dynamically Iterated Filters: A unified framework for improved iterated filtering via smoothing*
(`arXiv:2404.15359`):

1. **Probabilistic state-space model (`eq:ssm`, `eq:transitiondensity`, `eq:observationdensity`)**:
   Markov transition and observation kernels `ssmTransitionKernel` and `ssmObservationKernel`, plus
   their real-valued Gaussian densities `ssmTransitionDensity` and `ssmObservationDensity`.
2. **Smoothing, marginal filtering, and Chapman–Kolmogorov (`eq:smoothingproblem`,
   `eq:statemarginaltimek`, `eq:chapman`)**: unnormalized and normalized trajectory smoothing
   densities, Chapman–Kolmogorov predictive measure `ssmChapmanPred`, affine-noise composition
   product representation `ssmCompProd_transition_eq_map_prod`, and one-step Bayes filtering
   density `ssmBayesPosteriorDensity`.

## Main declarations

* `Papers.arxiv_2404_15359.ssmTransitionKernel`,
  `Papers.arxiv_2404_15359.ssmObservationKernel`,
  `Papers.arxiv_2404_15359.ssmTransitionDensity`,
  `Papers.arxiv_2404_15359.ssmObservationDensity`,
  `Papers.arxiv_2404_15359.ssmTransitionKernel_eq_withDensity`,
  `Papers.arxiv_2404_15359.ssmObservationKernel_eq_withDensity`.
* `Papers.arxiv_2404_15359.ssmSmoothingUnnormDensity`,
  `Papers.arxiv_2404_15359.ssmSmoothingPosteriorDensity`,
  `Papers.arxiv_2404_15359.ssmChapmanPred`,
  `Papers.arxiv_2404_15359.ssmChapmanPred_apply`,
  `Papers.arxiv_2404_15359.ssmCompProd_transition_eq_map_prod`,
  `Papers.arxiv_2404_15359.ssmBayesPosteriorDensity`,
  `Papers.arxiv_2404_15359.integral_ssmBayesPosteriorDensity`.

## Source correspondence

* `sections/problem.tex`:
  , , ,
  , , ,
  , ,
  .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder RealInnerProductSpace

section TransitionKernelsAndDensities

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- State transition Markov kernel `p(x_{k+1} | x_k) = N(x_{k+1}; f x_k, Q)`. -/
noncomputable def ssmTransitionKernel
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    (Q : Matrix nx nx ℝ) : Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ nx) where
  toFun x := multivariateGaussian (f x) Q
  measurable' := measurable_multivariateGaussian.comp (hf.prodMk measurable_const)

/-- Definitional unfolding of `ssmTransitionKernel`. -/
lemma ssmTransitionKernel_def
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    (Q : Matrix nx nx ℝ) (x : EuclideanSpace ℝ nx) :
    ssmTransitionKernel f hf Q x = multivariateGaussian (f x) Q := rfl

/-- Evaluation of `ssmTransitionKernel` at a state `x`. -/
@[simp, grind =]
lemma ssmTransitionKernel_apply
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    (Q : Matrix nx nx ℝ) (x : EuclideanSpace ℝ nx) :
    ssmTransitionKernel f hf Q x = multivariateGaussian (f x) Q := rfl

/-- Markov kernel instance for `ssmTransitionKernel`. -/
scoped instance instIsMarkovKernelSsmTransitionKernel
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f) (Q : Matrix nx nx ℝ) :
    IsMarkovKernel (ssmTransitionKernel f hf Q) :=
  ⟨fun x ↦ by rw [ssmTransitionKernel_apply]; infer_instance⟩

/-- Gaussian transition density `p(x' | x) = N(x'; f x, Q)` against Lebesgue measure. -/
noncomputable def ssmTransitionDensity
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (Q : Matrix nx nx ℝ)
    (x x' : EuclideanSpace ℝ nx) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (f x) Q x'

/-- Definitional unfolding of `ssmTransitionDensity`. -/
lemma ssmTransitionDensity_def
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (Q : Matrix nx nx ℝ)
    (x x' : EuclideanSpace ℝ nx) :
    ssmTransitionDensity f Q x x' =
      TauCeti.Probability.multivariateGaussianPDFReal (f x) Q x' := rfl

/-- Nonnegativity of `ssmTransitionDensity`. -/
lemma ssmTransitionDensity_nonneg
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (Q : Matrix nx nx ℝ)
    (x x' : EuclideanSpace ℝ nx) :
    0 ≤ ssmTransitionDensity f Q x x' :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg (f x) Q x'

/-- Strict positivity of `ssmTransitionDensity` when `Q` is positive definite. -/
lemma ssmTransitionDensity_pos
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) {Q : Matrix nx nx ℝ} (hQ : Q.PosDef)
    (x x' : EuclideanSpace ℝ nx) :
    0 < ssmTransitionDensity f Q x x' :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hQ.det_pos (f x) x'

/-- Density representation of `ssmTransitionKernel f hf Q x` when `Q.PosDef`. -/
theorem ssmTransitionKernel_eq_withDensity
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    {Q : Matrix nx nx ℝ} (hQ : Q.PosDef) (x : EuclideanSpace ℝ nx) :
    ssmTransitionKernel f hf Q x =
      volume.withDensity (fun x' ↦ ENNReal.ofReal (ssmTransitionDensity f Q x x')) := by
  rw [ssmTransitionKernel_apply, TauCeti.Probability.multivariateGaussian_eq_withDensity hQ]
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  rfl

end TransitionKernelsAndDensities

section ObservationKernelsAndDensities

variable {nx ny : Type*} [Fintype ny] [DecidableEq ny]

/-- Observation Markov kernel `p(y_k | x_k) = N(y_k; h x_k, R)`. -/
noncomputable def ssmObservationKernel
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h)
    (R : Matrix ny ny ℝ) : Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ ny) where
  toFun x := multivariateGaussian (h x) R
  measurable' := measurable_multivariateGaussian.comp (hh.prodMk measurable_const)

/-- Definitional unfolding of `ssmObservationKernel`. -/
lemma ssmObservationKernel_def
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h)
    (R : Matrix ny ny ℝ) (x : EuclideanSpace ℝ nx) :
    ssmObservationKernel h hh R x = multivariateGaussian (h x) R := rfl

/-- Evaluation of `ssmObservationKernel` at a state `x`. -/
@[simp, grind =]
lemma ssmObservationKernel_apply
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h)
    (R : Matrix ny ny ℝ) (x : EuclideanSpace ℝ nx) :
    ssmObservationKernel h hh R x = multivariateGaussian (h x) R := rfl

/-- Markov kernel instance for `ssmObservationKernel`. -/
scoped instance instIsMarkovKernelSsmObservationKernel
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h) (R : Matrix ny ny ℝ) :
    IsMarkovKernel (ssmObservationKernel h hh R) :=
  ⟨fun x ↦ by rw [ssmObservationKernel_apply]; infer_instance⟩

/-- Gaussian observation density `p(y | x) = N(y; h x, R)` against Lebesgue measure. -/
noncomputable def ssmObservationDensity
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (R : Matrix ny ny ℝ)
    (x : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (h x) R y

/-- Definitional unfolding of `ssmObservationDensity`. -/
lemma ssmObservationDensity_def
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (R : Matrix ny ny ℝ)
    (x : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny) :
    ssmObservationDensity h R x y =
      TauCeti.Probability.multivariateGaussianPDFReal (h x) R y := rfl

/-- Nonnegativity of `ssmObservationDensity`. -/
lemma ssmObservationDensity_nonneg
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (R : Matrix ny ny ℝ)
    (x : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny) :
    0 ≤ ssmObservationDensity h R x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg (h x) R y

/-- Strict positivity of `ssmObservationDensity` when `R` is positive definite. -/
lemma ssmObservationDensity_pos
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (x : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny) :
    0 < ssmObservationDensity h R x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hR.det_pos (h x) y

/-- Density representation of `ssmObservationKernel h hh R x` when `R.PosDef`. -/
theorem ssmObservationKernel_eq_withDensity
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h)
    {R : Matrix ny ny ℝ} (hR : R.PosDef) (x : EuclideanSpace ℝ nx) :
    ssmObservationKernel h hh R x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ssmObservationDensity h R x y)) := by
  rw [ssmObservationKernel_apply, TauCeti.Probability.multivariateGaussian_eq_withDensity hR]
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  rfl

end ObservationKernelsAndDensities

section SmoothingDensity

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Unnormalized joint smoothing density `p(x₀) ∏_{i=1}^k p(y_i | x_i) p(x_i | x_{i-1})` over
a state trajectory `x : Fin (k + 1) → EuclideanSpace ℝ nx`. -/
noncomputable def ssmSmoothingUnnormDensity {k : ℕ}
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (x₀hat : EuclideanSpace ℝ nx) (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (y : Fin k → EuclideanSpace ℝ ny)
    (x : Fin (k + 1) → EuclideanSpace ℝ nx) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal x₀hat P₀ (x 0) *
    ∏ i : Fin k, ssmObservationDensity h R (x i.succ) (y i) *
      ssmTransitionDensity f Q (x i.castSucc) (x i.succ)

/-- Definitional unfolding of `ssmSmoothingUnnormDensity`. -/
lemma ssmSmoothingUnnormDensity_def {k : ℕ}
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (x₀hat : EuclideanSpace ℝ nx) (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (y : Fin k → EuclideanSpace ℝ ny)
    (x : Fin (k + 1) → EuclideanSpace ℝ nx) :
    ssmSmoothingUnnormDensity f h x₀hat P₀ Q R y x =
      TauCeti.Probability.multivariateGaussianPDFReal x₀hat P₀ (x 0) *
        ∏ i : Fin k, ssmObservationDensity h R (x i.succ) (y i) *
          ssmTransitionDensity f Q (x i.castSucc) (x i.succ) := rfl

/-- Nonnegativity of the unnormalized joint smoothing density. -/
lemma ssmSmoothingUnnormDensity_nonneg {k : ℕ}
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (x₀hat : EuclideanSpace ℝ nx) (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (y : Fin k → EuclideanSpace ℝ ny)
    (x : Fin (k + 1) → EuclideanSpace ℝ nx) :
    0 ≤ ssmSmoothingUnnormDensity f h x₀hat P₀ Q R y x := by
  rw [ssmSmoothingUnnormDensity_def]
  refine mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) ?_
  exact Finset.prod_nonneg fun i _ ↦
    mul_nonneg (ssmObservationDensity_nonneg _ _ _ _) (ssmTransitionDensity_nonneg _ _ _ _)

/-- Normalized joint smoothing density `p(x_{0:k} | y_{1:k}) = unnorm / Z_{1:k}`, defined as `0`
when the normalizing integral `Z_{1:k}`
vanishes or fails to be integrable. -/
noncomputable def ssmSmoothingPosteriorDensity {k : ℕ}
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (x₀hat : EuclideanSpace ℝ nx) (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (y : Fin k → EuclideanSpace ℝ ny)
    (x : Fin (k + 1) → EuclideanSpace ℝ nx) : ℝ :=
  ssmSmoothingUnnormDensity f h x₀hat P₀ Q R y x /
    ∫ x', ssmSmoothingUnnormDensity f h x₀hat P₀ Q R y x'

/-- Definitional unfolding of `ssmSmoothingPosteriorDensity`. -/
lemma ssmSmoothingPosteriorDensity_def {k : ℕ}
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (x₀hat : EuclideanSpace ℝ nx) (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (y : Fin k → EuclideanSpace ℝ ny)
    (x : Fin (k + 1) → EuclideanSpace ℝ nx) :
    ssmSmoothingPosteriorDensity f h x₀hat P₀ Q R y x =
      ssmSmoothingUnnormDensity f h x₀hat P₀ Q R y x /
        ∫ x', ssmSmoothingUnnormDensity f h x₀hat P₀ Q R y x' := rfl

end SmoothingDensity

section ChapmanKolmogorov

open scoped Papers.arxiv_2404_15359

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Chapman–Kolmogorov predictive distribution `p(x_k | y_{1:k-1})` formed by composing the prior
measure `μ` with the transition kernel `ssmTransitionKernel f hf Q`. -/
noncomputable def ssmChapmanPred
    (μ : Measure (EuclideanSpace ℝ nx))
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    (Q : Matrix nx nx ℝ) : Measure (EuclideanSpace ℝ nx) :=
  μ.bind (ssmTransitionKernel f hf Q)

/-- Definitional unfolding of `ssmChapmanPred`. -/
lemma ssmChapmanPred_def
    (μ : Measure (EuclideanSpace ℝ nx))
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    (Q : Matrix nx nx ℝ) :
    ssmChapmanPred μ f hf Q = μ.bind (ssmTransitionKernel f hf Q) := rfl

/-- Measure-evaluation form of the Chapman–Kolmogorov integral. -/
theorem ssmChapmanPred_apply
    (μ : Measure (EuclideanSpace ℝ nx))
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    (Q : Matrix nx nx ℝ) {s : Set (EuclideanSpace ℝ nx)} (hs : MeasurableSet s) :
    ssmChapmanPred μ f hf Q s = ∫⁻ x, multivariateGaussian (f x) Q s ∂μ := by
  rw [ssmChapmanPred_def,
    Measure.bind_apply hs (ssmTransitionKernel f hf Q).measurable.aemeasurable]
  rfl

/-- Composition-product with a Gaussian additive-noise kernel equals the pushforward of the product
measure `μ × N(0, Q)` along `(x, w) ↦ (x, f x + w)`. -/
theorem ssmCompProd_transition_eq_map_prod
    (μ : Measure (EuclideanSpace ℝ nx)) [IsFiniteMeasure μ]
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f)
    (Q : Matrix nx nx ℝ) :
    μ ⊗ₘ ssmTransitionKernel f hf Q =
      (μ.prod (multivariateGaussian 0 Q)).map
        (fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦ (p.1, f p.1 + p.2)) := by
  have hmap_k : ∀ x : EuclideanSpace ℝ nx,
      (multivariateGaussian (0 : EuclideanSpace ℝ nx) Q).map (fun w ↦ f x + w) =
        ssmTransitionKernel f hf Q x := fun x ↦ by
    have hfun : (fun w : EuclideanSpace ℝ nx ↦ f x + w) =
        fun w ↦ (1 : Matrix nx nx ℝ).toEuclideanLin w + f x := by
      ext w i
      simp [add_comm]
    rw [ssmTransitionKernel_apply, hfun]
    by_cases hQ : Q.PosSemidef
    · rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hQ 1 (f x)]
      simp
    · rw [multivariateGaussian_of_not_posSemidef _ hQ,
        multivariateGaussian_of_not_posSemidef _ hQ, Measure.map_dirac' (by fun_prop)]
      simp
  ext s hs
  have hcomp_meas : Measurable
      (fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦ (p.1, f p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  rw [Measure.compProd_apply hs, Measure.map_apply hcomp_meas hs,
    Measure.prod_apply (hs.preimage hcomp_meas)]
  refine lintegral_congr fun x ↦ ?_
  rw [← hmap_k x, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

end ChapmanKolmogorov

section BayesPosterior

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- One-step Bayes posterior density `q(x_k | y_{1:k})` given predictive density `qPred` and
observation density `ssmObservationDensity h R`. -/
noncomputable def ssmBayesPosteriorDensity
    (qPred : EuclideanSpace ℝ nx → ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (R : Matrix ny ny ℝ)
    (y : EuclideanSpace ℝ ny) (x : EuclideanSpace ℝ nx) : ℝ :=
  (ssmObservationDensity h R x y * qPred x) /
    ∫ x', ssmObservationDensity h R x' y * qPred x'

/-- Definitional unfolding of `ssmBayesPosteriorDensity`. -/
lemma ssmBayesPosteriorDensity_def
    (qPred : EuclideanSpace ℝ nx → ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (R : Matrix ny ny ℝ)
    (y : EuclideanSpace ℝ ny) (x : EuclideanSpace ℝ nx) :
    ssmBayesPosteriorDensity qPred h R y x =
      (ssmObservationDensity h R x y * qPred x) /
        ∫ x', ssmObservationDensity h R x' y * qPred x' := rfl

/-- Normalization property: when `0 < ∫ x', ssmObservationDensity h R x' y * qPred x'` (which in
particular guarantees Bochner integrability), `ssmBayesPosteriorDensity` integrates to `1`. -/
theorem integral_ssmBayesPosteriorDensity
    {qPred : EuclideanSpace ℝ nx → ℝ}
    {h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny} {R : Matrix ny ny ℝ}
    {y : EuclideanSpace ℝ ny}
    (hZ : 0 < ∫ x', ssmObservationDensity h R x' y * qPred x') :
    ∫ x, ssmBayesPosteriorDensity qPred h R y x = 1 := by
  simp_rw [ssmBayesPosteriorDensity_def, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hZ.ne'

end BayesPosterior

end Papers.arxiv_2404_15359
