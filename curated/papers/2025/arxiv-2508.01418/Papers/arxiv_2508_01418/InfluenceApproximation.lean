module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Gibson, "Bayesian Conformal
   Prediction via the Bayesian Bootstrap", arXiv:2508.01418 (v1),
   https://arxiv.org/abs/2508.01418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01418.BayesianBootstrap

/-!
# Influence Function Approximation, Sharp Error Bounds, and Appendix A.1 Erratum

Formalization of Section 2.2 (lines 50–60), Section 4 (line 193), and Appendix A.1 (lines
212–225) of Graham Gibson, *Bayesian Conformal Prediction via the Bayesian Bootstrap*
(`arXiv:2508.01418v1`), using genuine Mathlib Fréchet derivatives (`fderiv ℝ`) under standard Lean
axioms.

## Source correspondence & errata

- Section 2.2 & Appendix A.1 (lines 50–60, 212–223): empirical and weighted risks (`empiricalRisk`,
  `weightedEmpiricalRisk`, `IsERM`, `IsWeightedERM`), Hessians (`empiricalHessian`,
  `weightedHessian`), influence approximations (`influenceParamApprox`, `influencePredApprox`),
  calculus links, ERM stationarity, and symmetric Dirichlet unbiasedness.
- Section 4 & Appendix A.1 (lines 193, 224): quadratic Taylor remainder
  (`norm_sub_fderiv_le_half_mul_sq`), exact decomposition (`sub_influenceParamApprox_eq`), sharp
  $O(\|w - u_\iota\|^2)$ and constant-Hessian/ray-ratio $O(\|\theta_w - \hat{\theta}\|^2)$ bounds
  for parameter and prediction errors, and `counterexample_appendixA1_not_bigO_param_sq` refuting
  the literal unqualified $O(\|\hat{\theta}_w - \hat{\theta}\|^2)$ claim (see
  `README.md#formalization-notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_01418

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Empirical Risks, ERM Predicates, and Influence Approximations -/
section CoreDefinitions

variable {ι Z X Θ : Type*} [Fintype ι]

section RiskAndHessian

variable (loss : Z → Θ → ℝ) (D : ι → Z)

/-- Uniform-weight empirical risk $|\iota|^{-1} \sum_{i \in \iota} \ell(z_i, \theta)$. -/
def empiricalRisk (θ : Θ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, loss (D i) θ
/-- Defining formula for `empiricalRisk`. -/
theorem empiricalRisk_def (θ : Θ) :
    empiricalRisk loss D θ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, loss (D i) θ := by rfl

/-- Weighted empirical risk $\sum_{i \in \iota} w_i \ell(z_i, \theta)$. -/
def weightedEmpiricalRisk (w : EuclideanSpace ℝ ι) (θ : Θ) : ℝ := ∑ i : ι, w i * loss (D i) θ
/-- Defining formula for `weightedEmpiricalRisk`. -/
theorem weightedEmpiricalRisk_def (w : EuclideanSpace ℝ ι) (θ : Θ) :
    weightedEmpiricalRisk loss D w θ = ∑ i : ι, w i * loss (D i) θ := by rfl
/-- Evaluating `weightedEmpiricalRisk` at `uniformWeightVector ι` recovers `empiricalRisk`. -/
@[simp, grind =] theorem weightedEmpiricalRisk_uniformWeightVector (θ : Θ) :
    weightedEmpiricalRisk loss D (uniformWeightVector ι) θ = empiricalRisk loss D θ := by
  simp [weightedEmpiricalRisk_def, empiricalRisk_def, ← Finset.mul_sum]

/-- Predicate asserting that $\hat{\theta}$ is a local minimizer of `empiricalRisk loss D`. -/
def IsERM [TopologicalSpace Θ] (θ_hat : Θ) : Prop := IsLocalMin (empiricalRisk loss D) θ_hat
/-- Characterization of `IsERM`. -/
@[simp, grind =] theorem isERM_iff [TopologicalSpace Θ] (θ_hat : Θ) :
    IsERM loss D θ_hat ↔ IsLocalMin (empiricalRisk loss D) θ_hat := by rfl

/-- Predicate asserting that $\theta_w$ is a local minimizer of `weightedEmpiricalRisk loss D w`. -/
def IsWeightedERM [TopologicalSpace Θ] (w : EuclideanSpace ℝ ι) (θ_w : Θ) : Prop :=
  IsLocalMin (weightedEmpiricalRisk loss D w) θ_w
/-- Characterization of `IsWeightedERM`. -/
@[simp, grind =] theorem isWeightedERM_iff [TopologicalSpace Θ] (w : EuclideanSpace ℝ ι)
    (θ_w : Θ) : IsWeightedERM loss D w θ_w ↔ IsLocalMin (weightedEmpiricalRisk loss D w) θ_w := by
  rfl
/-- At `uniformWeightVector ι`, `IsWeightedERM` coincides with `IsERM`. -/
theorem isWeightedERM_uniformWeightVector_iff [TopologicalSpace Θ] (θ_hat : Θ) :
    IsWeightedERM loss D (uniformWeightVector ι) θ_hat ↔ IsERM loss D θ_hat := by
  simp [isWeightedERM_iff, isERM_iff, show weightedEmpiricalRisk loss D (uniformWeightVector ι) =
    empiricalRisk loss D from funext (weightedEmpiricalRisk_uniformWeightVector loss D)]

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Empirical Hessian $|\iota|^{-1} \sum_{i \in \iota} D_\theta^2 \ell(z_i, \hat{\theta})$. -/
def empiricalHessian (θ_hat : Θ) : Θ →L[ℝ] StrongDual ℝ Θ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat
/-- Defining formula for `empiricalHessian`. -/
theorem empiricalHessian_def (θ_hat : Θ) : empiricalHessian loss D θ_hat =
    (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat := by rfl

/-- Weighted empirical Hessian $\sum_{i \in \iota} w_i D_\theta^2 \ell(z_i, \hat{\theta})$. -/
def weightedHessian (θ_hat : Θ) (w : EuclideanSpace ℝ ι) : Θ →L[ℝ] StrongDual ℝ Θ :=
  ∑ i : ι, w i • fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat
/-- Defining formula for `weightedHessian`. -/
theorem weightedHessian_def (θ_hat : Θ) (w : EuclideanSpace ℝ ι) :
    weightedHessian loss D θ_hat w = ∑ i : ι, w i • fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat := by
  rfl
/-- At `uniformWeightVector ι`, `weightedHessian` coincides with `empiricalHessian`. -/
@[simp, grind =] theorem weightedHessian_uniformWeightVector (θ_hat : Θ) :
    weightedHessian loss D θ_hat (uniformWeightVector ι) = empiricalHessian loss D θ_hat := by
  simp [weightedHessian_def, empiricalHessian_def, ← Finset.smul_sum]

/-- Centered weighted gradient $\sum_i (w_i - |\iota|^{-1}) D_\theta \ell(z_i, \hat{\theta})$. -/
def weightedGradientDiff (θ_hat : Θ) (w : EuclideanSpace ℝ ι) : StrongDual ℝ Θ :=
  ∑ i : ι, (w i - (Fintype.card ι : ℝ)⁻¹) • fderiv ℝ (loss (D i)) θ_hat
/-- Defining formula for `weightedGradientDiff`. -/
theorem weightedGradientDiff_def (θ_hat : Θ) (w : EuclideanSpace ℝ ι) :
    weightedGradientDiff loss D θ_hat w =
      ∑ i : ι, (w i - (Fintype.card ι : ℝ)⁻¹) • fderiv ℝ (loss (D i)) θ_hat := by rfl
/-- At `uniformWeightVector ι`, `weightedGradientDiff` vanishes. -/
@[simp, grind =] theorem weightedGradientDiff_uniformWeightVector (θ_hat : Θ) :
    weightedGradientDiff loss D θ_hat (uniformWeightVector ι) = 0 := by
  simp [weightedGradientDiff_def]
/-- Under $\sum_i D_\theta \ell(z_i, \hat{\theta}) = 0$, `weightedGradientDiff` equals the
uncentered weighted gradient sum. -/
theorem weightedGradientDiff_eq_sum_smul_of_sum_fderiv_eq_zero (θ_hat : Θ)
    (hstat : ∑ i : ι, fderiv ℝ (loss (D i)) θ_hat = 0) (w : EuclideanSpace ℝ ι) :
    weightedGradientDiff loss D θ_hat w = ∑ i : ι, w i • fderiv ℝ (loss (D i)) θ_hat := by
  simp only [weightedGradientDiff_def, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    hstat, smul_zero, sub_zero]

end RiskAndHessian

/-- Every global minimizer of `empiricalRisk loss D` satisfies `IsERM`. -/
theorem isERM_of_isMinOn_univ [TopologicalSpace Θ] {loss : Z → Θ → ℝ} {D : ι → Z} {θ_hat : Θ}
    (hmin : ∀ θ : Θ, empiricalRisk loss D θ_hat ≤ empiricalRisk loss D θ) :
    IsERM loss D θ_hat := Filter.Eventually.of_forall hmin

/-- Every global minimizer of `weightedEmpiricalRisk loss D w` satisfies `IsWeightedERM`. -/
theorem isWeightedERM_of_isMinOn_univ [TopologicalSpace Θ] {loss : Z → Θ → ℝ} {D : ι → Z}
    {w : EuclideanSpace ℝ ι} {θ_w : Θ}
    (hmin : ∀ θ : Θ, weightedEmpiricalRisk loss D w θ_w ≤ weightedEmpiricalRisk loss D w θ) :
    IsWeightedERM loss D w θ_w := Filter.Eventually.of_forall hmin

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

section InfluenceDefs

variable (loss : Z → Θ → ℝ) (H_inv : StrongDual ℝ Θ →L[ℝ] Θ) (D : ι → Z) (θ_hat : Θ)

/-- First-order influence-function parameter approximation. -/
def influenceParamApprox (w : EuclideanSpace ℝ ι) : Θ :=
  θ_hat - H_inv (weightedGradientDiff loss D θ_hat w)
/-- Defining formula for `influenceParamApprox`. -/
theorem influenceParamApprox_def (w : EuclideanSpace ℝ ι) :
    influenceParamApprox loss H_inv D θ_hat w =
      θ_hat - H_inv (weightedGradientDiff loss D θ_hat w) := by rfl
/-- At `uniformWeightVector ι`, `influenceParamApprox` equals $\hat{\theta}$. -/
@[simp, grind =] theorem influenceParamApprox_uniformWeightVector :
    influenceParamApprox loss H_inv D θ_hat (uniformWeightVector ι) = θ_hat := by
  simp [influenceParamApprox_def]

end InfluenceDefs

section InfluencePredDefs

variable (f : X → Θ → ℝ) (loss : Z → Θ → ℝ) (H_inv : StrongDual ℝ Θ →L[ℝ] Θ) (D : ι → Z)
  (θ_hat : Θ)

/-- Linearized influence-function prediction approximation. -/
def influencePredApprox (w : EuclideanSpace ℝ ι) (x_star : X) : ℝ :=
  f x_star θ_hat + fderiv ℝ (f x_star) θ_hat (influenceParamApprox loss H_inv D θ_hat w - θ_hat)
/-- Defining formula for `influencePredApprox`. -/
theorem influencePredApprox_def (w : EuclideanSpace ℝ ι) (x_star : X) :
    influencePredApprox f loss H_inv D θ_hat w x_star =
      f x_star θ_hat +
        fderiv ℝ (f x_star) θ_hat (influenceParamApprox loss H_inv D θ_hat w - θ_hat) := by rfl
/-- At `uniformWeightVector ι`, `influencePredApprox` equals $f(x^*, \hat{\theta})$. -/
@[simp, grind =] theorem influencePredApprox_uniformWeightVector (x_star : X) :
    influencePredApprox f loss H_inv D θ_hat (uniformWeightVector ι) x_star = f x_star θ_hat := by
  simp [influencePredApprox_def]
/-- Affine coordinate expansion of `influencePredApprox` in $w_i - |\iota|^{-1}$. -/
theorem influencePredApprox_eq_sub_sum (w : EuclideanSpace ℝ ι) (x_star : X) :
    influencePredApprox f loss H_inv D θ_hat w x_star =
      f x_star θ_hat - ∑ i : ι, (w i - (Fintype.card ι : ℝ)⁻¹) *
        fderiv ℝ (f x_star) θ_hat (H_inv (fderiv ℝ (loss (D i)) θ_hat)) := by
  rw [influencePredApprox_def, influenceParamApprox_def, sub_sub_cancel_left,
    weightedGradientDiff_def, map_neg, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, sub_eq_add_neg]

end InfluencePredDefs

/-- First-order Taylor remainder of $D_\theta \ell(z, \cdot)$ around $\hat{\theta}$. -/
def gradientTaylorRemainder (loss : Z → Θ → ℝ) (z : Z) (θ_hat θ : Θ) : StrongDual ℝ Θ :=
  fderiv ℝ (loss z) θ - fderiv ℝ (loss z) θ_hat - fderiv ℝ (fderiv ℝ (loss z)) θ_hat (θ - θ_hat)
/-- Defining formula for `gradientTaylorRemainder`. -/
theorem gradientTaylorRemainder_def (loss : Z → Θ → ℝ) (z : Z) (θ_hat θ : Θ) :
    gradientTaylorRemainder loss z θ_hat θ = fderiv ℝ (loss z) θ - fderiv ℝ (loss z) θ_hat -
      fderiv ℝ (fderiv ℝ (loss z)) θ_hat (θ - θ_hat) := by rfl
/-- At $\theta = \hat{\theta}$, `gradientTaylorRemainder` vanishes. -/
@[simp, grind =] theorem gradientTaylorRemainder_self (loss : Z → Θ → ℝ) (z : Z) (θ_hat : Θ) :
    gradientTaylorRemainder loss z θ_hat θ_hat = 0 := by simp [gradientTaylorRemainder_def]

end CoreDefinitions

/-! ### Calculus Links, ERM Stationarity, Unbiasedness, and Taylor Remainder -/

section CalculusAndTaylor

variable {ι Z X Θ : Type*} [Fintype ι] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

section RiskDerivs

variable (loss : Z → Θ → ℝ) (D : ι → Z)

/-- Fréchet derivative of `empiricalRisk loss D` at $\theta$. -/
theorem hasFDerivAt_empiricalRisk (θ : Θ) (hdiff : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ) :
    HasFDerivAt (empiricalRisk loss D)
      ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, fderiv ℝ (loss (D i)) θ) θ :=
  (HasFDerivAt.fun_sum fun i _ ↦ (hdiff i).hasFDerivAt).const_smul (Fintype.card ι : ℝ)⁻¹

/-- Fréchet derivative of `weightedEmpiricalRisk loss D w` at $\theta$. -/
theorem hasFDerivAt_weightedEmpiricalRisk (w : EuclideanSpace ℝ ι) (θ : Θ)
    (hdiff : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ) :
    HasFDerivAt (weightedEmpiricalRisk loss D w) (∑ i : ι, w i • fderiv ℝ (loss (D i)) θ) θ :=
  HasFDerivAt.fun_sum fun i _ ↦ (hdiff i).hasFDerivAt.const_smul (w i)

/-- The `fderiv` of `weightedEmpiricalRisk loss D w` equals the weighted gradient sum. -/
theorem fderiv_weightedEmpiricalRisk (w : EuclideanSpace ℝ ι) (θ : Θ)
    (hdiff : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ) :
    fderiv ℝ (weightedEmpiricalRisk loss D w) θ = ∑ i : ι, w i • fderiv ℝ (loss (D i)) θ :=
  (hasFDerivAt_weightedEmpiricalRisk loss D w θ hdiff).fderiv

/-- The iterated Fréchet derivative of `empiricalRisk loss D` equals `empiricalHessian`. -/
theorem fderiv_fderiv_empiricalRisk (θ_hat : Θ)
    (hdiff1 : ∀ i : ι, ∀ᶠ θ in 𝓝 θ_hat, DifferentiableAt ℝ (loss (D i)) θ)
    (hdiff2 : ∀ i : ι, DifferentiableAt ℝ (fderiv ℝ (loss (D i))) θ_hat) :
    fderiv ℝ (fderiv ℝ (empiricalRisk loss D)) θ_hat = empiricalHessian loss D θ_hat := by
  have hev : fderiv ℝ (empiricalRisk loss D) =ᶠ[𝓝 θ_hat]
      fun θ ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, fderiv ℝ (loss (D i)) θ := by
    filter_upwards [Filter.eventually_all.mpr hdiff1] with θ hθ
    exact (hasFDerivAt_empiricalRisk loss D θ hθ).fderiv
  rw [hev.fderiv_eq]
  exact ((HasFDerivAt.fun_sum fun i _ ↦ (hdiff2 i).hasFDerivAt).const_smul
    (Fintype.card ι : ℝ)⁻¹).fderiv

end RiskDerivs

/-- First-order stationarity of an empirical risk minimizer. -/
theorem sum_fderiv_loss_eq_zero_of_isERM [Nonempty ι] {loss : Z → Θ → ℝ} {D : ι → Z} {θ_hat : Θ}
    (herm : IsERM loss D θ_hat) (hdiff : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ_hat) :
    ∑ i : ι, fderiv ℝ (loss (D i)) θ_hat = 0 :=
  (smul_eq_zero.mp ((isERM_iff loss D θ_hat |>.mp herm).hasFDerivAt_eq_zero
    (hasFDerivAt_empiricalRisk loss D θ_hat hdiff))).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- First-order stationarity of a weighted empirical risk minimizer. -/
theorem sum_smul_fderiv_loss_eq_zero_of_isWeightedERM {loss : Z → Θ → ℝ} {D : ι → Z}
    {w : EuclideanSpace ℝ ι} {θ_w : Θ} (hwerm : IsWeightedERM loss D w θ_w)
    (hdiff : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ_w) :
    ∑ i : ι, w i • fderiv ℝ (loss (D i)) θ_w = 0 :=
  (isWeightedERM_iff loss D w θ_w |>.mp hwerm).hasFDerivAt_eq_zero
    (hasFDerivAt_weightedEmpiricalRisk loss D w θ_w hdiff)

/-- Unbiasedness of `influenceParamApprox` under symmetric Dirichlet weights ($\alpha > 0$). -/
theorem integral_influenceParamApprox_symmetricDirichletMeasure [Nonempty ι] [CompleteSpace Θ]
    {α : ℝ} (hα : 0 < α) (loss : Z → Θ → ℝ) (H_inv : StrongDual ℝ Θ →L[ℝ] Θ) (D : ι → Z)
    (θ_hat : Θ) :
    ∫ w, influenceParamApprox loss H_inv D θ_hat w ∂symmetricDirichletMeasure ι α = θ_hat := by
  let _ := isProbabilityMeasure_symmetricDirichletMeasure (ι := ι) hα
  have hint : ∀ i : ι, Integrable (fun w : EuclideanSpace ℝ ι ↦
      (w i - (Fintype.card ι : ℝ)⁻¹) • H_inv (fderiv ℝ (loss (D i)) θ_hat))
      (symmetricDirichletMeasure ι α) := fun i ↦
    ((integrable_eval_symmetricDirichletMeasure i).sub (integrable_const _)).smul_const _
  rw [show (fun w ↦ influenceParamApprox loss H_inv D θ_hat w) = fun w ↦ θ_hat -
        ∑ i : ι, (w i - (Fintype.card ι : ℝ)⁻¹) • H_inv (fderiv ℝ (loss (D i)) θ_hat) from
      funext fun w ↦ by simp [influenceParamApprox_def, weightedGradientDiff_def, map_sum,
        map_smul],
    integral_sub (integrable_const _) (integrable_finsetSum Finset.univ fun i _ ↦ hint i),
    integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  simp [integral_smul_const, integral_sub_inv_card_symmetricDirichletMeasure hα]

/-- Unbiasedness of `influencePredApprox` under symmetric Dirichlet weights ($\alpha > 0$). -/
theorem integral_influencePredApprox_symmetricDirichletMeasure [Nonempty ι]
    {α : ℝ} (hα : 0 < α) (f : X → Θ → ℝ) (loss : Z → Θ → ℝ) (H_inv : StrongDual ℝ Θ →L[ℝ] Θ)
    (D : ι → Z) (θ_hat : Θ) (x_star : X) :
    ∫ w, influencePredApprox f loss H_inv D θ_hat w x_star
      ∂symmetricDirichletMeasure ι α = f x_star θ_hat := by
  have h := bayesianBootstrapPredictive_affine (ι := ι) hα (fun x' _ ↦ f x' θ_hat)
    (fun i x' _ ↦ -fderiv ℝ (f x') θ_hat (H_inv (fderiv ℝ (loss (D i)) θ_hat))) x_star ()
  rw [bayesianBootstrapPredictive_def] at h; convert h using 2; ext w
  rw [influencePredApprox_eq_sub_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]; simp [mul_neg]

/-- Sharp quadratic Taylor remainder bound via the fundamental theorem of calculus on
`segment ℝ a b`: $\|g(b) - g(a) - Dg(a)(b - a)\| \le \frac{M}{2} \|b - a\|^2$. -/
theorem norm_sub_fderiv_le_half_mul_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Θ → F} {a b : Θ} {M : ℝ}
    (hdiff : ∀ θ ∈ segment ℝ a b, DifferentiableAt ℝ g θ)
    (hcont : ContinuousOn (fderiv ℝ g) (segment ℝ a b))
    (hlip : ∀ θ ∈ segment ℝ a b, ‖fderiv ℝ g θ - fderiv ℝ g a‖ ≤ M * ‖θ - a‖) :
    ‖g b - g a - fderiv ℝ g a (b - a)‖ ≤ (M / 2) * ‖b - a‖ ^ 2 := by
  let γ : ℝ → Θ := fun t ↦ a + t • (b - a)
  let φ : ℝ → F := fun t ↦ g (γ t) - g a - t • fderiv ℝ g a (b - a)
  let φ' : ℝ → F := fun t ↦ (fderiv ℝ g (γ t) - fderiv ℝ g a) (b - a)
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ segment ℝ a b := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hγd : HasDerivAt γ (b - a) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    have hg : HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (γ t) (b - a)) t :=
      (hdiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t hγd
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ g a (b - a)) (fderiv ℝ g a (b - a)) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (fderiv ℝ g a (b - a))
    simpa only [φ, φ', sub_apply] using (hg.sub_const (g a)).fun_sub hlin
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) 1) :=
    ((hcont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hγ_mem).sub continuousOn_const).clm_apply continuousOn_const
  rw [show g b - g a - fderiv ℝ g a (b - a) = ∫ t in (0 : ℝ)..1, φ' t by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_cont.intervalIntegrable]
    simp [φ, γ]]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖φ' t‖ ≤ (M * ‖b - a‖ ^ 2) * t := fun t ht ↦ by
    have hmem := hγ_mem t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)
    calc ‖φ' t‖ ≤ ‖fderiv ℝ g (γ t) - fderiv ℝ g a‖ * ‖b - a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖γ t - a‖) * ‖b - a‖ := mul_le_mul_of_nonneg_right (hlip _ hmem) (norm_nonneg _)
      _ = (M * ‖b - a‖ ^ 2) * t := by
          simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
          ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound)
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 1)
  have hpow : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
    rw [show (fun t : ℝ ↦ t) = fun t ↦ t ^ 1 from funext fun t ↦ (pow_one t).symm, integral_pow]
    norm_num
  rwa [show ∫ t in (0 : ℝ)..1, (M * ‖b - a‖ ^ 2) * t = (M / 2) * ‖b - a‖ ^ 2 by
    rw [intervalIntegral.integral_const_mul, hpow]; ring] at hle

end CalculusAndTaylor

/-! ### Exact Decomposition, Sharp Error Bounds, and Repairs -/

section ErrorBounds

variable {ι Z X Θ : Type*} [Fintype ι] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

private theorem norm_sum_sub_inv_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) (w : EuclideanSpace ℝ ι) :
    ‖∑ i : ι, (w i - (Fintype.card ι : ℝ)⁻¹) • v i‖ ≤
      √(∑ i : ι, ‖v i‖ ^ 2) * ‖w - uniformWeightVector ι‖ := by
  calc _ ≤ ∑ i : ι, ‖(w i - (Fintype.card ι : ℝ)⁻¹) • v i‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖v i‖ * |w i - (Fintype.card ι : ℝ)⁻¹| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_comm]
    _ ≤ √(∑ i : ι, ‖v i‖ ^ 2) * √(∑ i : ι, |w i - (Fintype.card ι : ℝ)⁻¹| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = _ := by
        congr 1; rw [EuclideanSpace.norm_eq]
        exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs])

/-- Cauchy–Schwarz bound on $H_w - H$ in terms of $\|w - u_\iota\|$. -/
theorem norm_weightedHessian_sub_empiricalHessian_le (loss : Z → Θ → ℝ) (D : ι → Z) (θ_hat : Θ)
    (w : EuclideanSpace ℝ ι) :
    ‖weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat‖ ≤
      √(∑ i : ι, ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ^ 2) *
        ‖w - uniformWeightVector ι‖ := by
  rw [show weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat =
      ∑ i : ι, (w i - (Fintype.card ι : ℝ)⁻¹) • fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat by
    simp only [weightedHessian_def, empiricalHessian_def, sub_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum]]
  exact norm_sum_sub_inv_smul_le (fun i ↦ fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat) w

/-- Cauchy–Schwarz bound on `weightedGradientDiff` in terms of $\|w - u_\iota\|$. -/
theorem norm_weightedGradientDiff_le (loss : Z → Θ → ℝ) (D : ι → Z) (θ_hat : Θ)
    (w : EuclideanSpace ℝ ι) :
    ‖weightedGradientDiff loss D θ_hat w‖ ≤
      √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) * ‖w - uniformWeightVector ι‖ := by
  rw [weightedGradientDiff_def]
  exact norm_sum_sub_inv_smul_le (fun i ↦ fderiv ℝ (loss (D i)) θ_hat) w

/-- Under $\mu$-strong convexity gradient monotonicity of `weightedEmpiricalRisk`, the parameter
displacement $\|\theta_w - \hat{\theta}\|$ is linearly bounded by $\|w - u_\iota\|$. -/
theorem norm_sub_le_of_strongConvex [Nonempty ι] (loss : Z → Θ → ℝ) (D : ι → Z)
    (θ_hat θ_w : Θ) (w : EuclideanSpace ℝ ι) {μ : ℝ} (hμ : 0 < μ)
    (herm : IsERM loss D θ_hat) (hwerm : IsWeightedERM loss D w θ_w)
    (hdiff_hat : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ_hat)
    (hdiff_w : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ_w)
    (hstrong : μ * ‖θ_w - θ_hat‖ ^ 2 ≤
      (fderiv ℝ (weightedEmpiricalRisk loss D w) θ_w -
        fderiv ℝ (weightedEmpiricalRisk loss D w) θ_hat) (θ_w - θ_hat)) :
    ‖θ_w - θ_hat‖ ≤
      μ⁻¹ * √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) * ‖w - uniformWeightVector ι‖ := by
  rw [fderiv_weightedEmpiricalRisk loss D w θ_w hdiff_w,
    sum_smul_fderiv_loss_eq_zero_of_isWeightedERM hwerm hdiff_w,
    fderiv_weightedEmpiricalRisk loss D w θ_hat hdiff_hat,
    ← weightedGradientDiff_eq_sum_smul_of_sum_fderiv_eq_zero loss D θ_hat
      (sum_fderiv_loss_eq_zero_of_isERM herm hdiff_hat) w, zero_sub, neg_apply] at hstrong
  have hupper : -weightedGradientDiff loss D θ_hat w (θ_w - θ_hat) ≤
      √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) *
        ‖w - uniformWeightVector ι‖ * ‖θ_w - θ_hat‖ :=
    (le_abs_self _).trans ((norm_neg _).le.trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_weightedGradientDiff_le loss D θ_hat w) (norm_nonneg _))))
  rcases eq_or_lt_of_le (norm_nonneg (θ_w - θ_hat)) with h0 | hpos
  · rw [← h0]; positivity
  · linarith [(le_inv_mul_iff₀ hμ).mpr (by nlinarith : μ * ‖θ_w - θ_hat‖ ≤
      √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) * ‖w - uniformWeightVector ι‖)]

section BoundFamily

variable [Nonempty ι] (loss : Z → Θ → ℝ) (H_inv : StrongDual ℝ Θ →L[ℝ] Θ) (D : ι → Z)
  (θ_hat θ_w : Θ) (w : EuclideanSpace ℝ ι)
  (hH : ∀ v : Θ, H_inv (empiricalHessian loss D θ_hat v) = v)
  (herm : IsERM loss D θ_hat) (hwerm : IsWeightedERM loss D w θ_w)
  (hdiff_hat : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ_hat)
  (hdiff_w : ∀ i : ι, DifferentiableAt ℝ (loss (D i)) θ_w)

include hH herm hwerm hdiff_hat hdiff_w

/-- Exact decomposition of $\theta_w - \hat{\theta}_w^{\mathrm{IF}}$ from `IsERM`,
`IsWeightedERM`, differentiability, and a left inverse $H^{-1}$ of `empiricalHessian`. -/
theorem sub_influenceParamApprox_eq :
    θ_w - influenceParamApprox loss H_inv D θ_hat w =
      -H_inv ((weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat) (θ_w - θ_hat) +
        ∑ i : ι, w i • gradientTaylorRemainder loss (D i) θ_hat θ_w) := by
  have hzero : weightedGradientDiff loss D θ_hat w + empiricalHessian loss D θ_hat (θ_w - θ_hat) +
      ((weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat) (θ_w - θ_hat) +
        ∑ i : ι, w i • gradientTaylorRemainder loss (D i) θ_hat θ_w) = 0 := by
    rw [← sum_smul_fderiv_loss_eq_zero_of_isWeightedERM hwerm hdiff_w,
      weightedGradientDiff_eq_sum_smul_of_sum_fderiv_eq_zero loss D θ_hat
        (sum_fderiv_loss_eq_zero_of_isERM herm hdiff_hat) w, sub_apply, weightedHessian_def,
      sum_apply]
    simp only [gradientTaylorRemainder_def, smul_apply, smul_sub, Finset.sum_sub_distrib]; abel
  have happly : H_inv (weightedGradientDiff loss D θ_hat w) + (θ_w - θ_hat) +
      H_inv ((weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat) (θ_w - θ_hat) +
        ∑ i : ι, w i • gradientTaylorRemainder loss (D i) θ_hat θ_w) = 0 := by
    nth_rw 1 [← hH (θ_w - θ_hat)]; rw [← map_add, ← map_add, hzero, map_zero]
  rw [influenceParamApprox_def, show θ_w - (θ_hat - H_inv (weightedGradientDiff loss D θ_hat w)) =
    H_inv (weightedGradientDiff loss D θ_hat w) + (θ_w - θ_hat) by abel]
  exact eq_neg_of_add_eq_zero_left happly

/-- Exactness of `influenceParamApprox` for quadratic losses with identical per-sample Hessians
along `segment ℝ θ_hat θ_w`. -/
theorem sub_influenceParamApprox_eq_zero_of_quadratic (hw_sum : ∑ i : ι, w i = 1)
    (hdiff2 : ∀ i : ι, ∀ θ ∈ segment ℝ θ_hat θ_w, DifferentiableAt ℝ (fderiv ℝ (loss (D i))) θ)
    (hhess_seg : ∀ i : ι, ∀ θ ∈ segment ℝ θ_hat θ_w,
      fderiv ℝ (fderiv ℝ (loss (D i))) θ = fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat)
    (hhess_const : ∀ i : ι,
      fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat = empiricalHessian loss D θ_hat) :
    θ_w - influenceParamApprox loss H_inv D θ_hat w = 0 := by
  rw [sub_influenceParamApprox_eq loss H_inv D θ_hat θ_w w hH herm hwerm hdiff_hat hdiff_w]
  have hHw : weightedHessian loss D θ_hat w = empiricalHessian loss D θ_hat := by
    rw [weightedHessian_def]; simp_rw [hhess_const, ← Finset.sum_smul, hw_sum, one_smul]
  have hrem : ∀ i : ι, gradientTaylorRemainder loss (D i) θ_hat θ_w = 0 := fun i ↦ by
    have hle := norm_sub_fderiv_le_half_mul_sq (M := 0) (hdiff2 i)
      (continuousOn_const.congr fun θ hθ ↦ hhess_seg i θ hθ) (fun θ hθ ↦ by simp [hhess_seg i θ hθ])
    rw [zero_div, zero_mul] at hle; exact norm_le_zero_iff.mp hle
  simp [hHw, hrem]

variable {M : ℝ} (hw_nonneg : ∀ i : ι, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
  (hdiff2 : ∀ i : ι, ∀ θ ∈ segment ℝ θ_hat θ_w, DifferentiableAt ℝ (fderiv ℝ (loss (D i))) θ)
  (hcont2 : ∀ i : ι, ContinuousOn (fderiv ℝ (fderiv ℝ (loss (D i)))) (segment ℝ θ_hat θ_w))
  (hlip2 : ∀ i : ι, ∀ θ ∈ segment ℝ θ_hat θ_w,
    ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ - fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ≤
      M * ‖θ - θ_hat‖)

include hw_nonneg hw_sum hdiff2 hcont2 hlip2

/-- General sharp parameter error bound for `influenceParamApprox` under Lipschitz second Fréchet
derivatives along `segment ℝ θ_hat θ_w` and simplex weights. -/
theorem norm_sub_influenceParamApprox_le :
    ‖θ_w - influenceParamApprox loss H_inv D θ_hat w‖ ≤
      ‖H_inv‖ *
        (‖weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat‖ * ‖θ_w - θ_hat‖ +
          (M / 2) * ‖θ_w - θ_hat‖ ^ 2) := by
  rw [sub_influenceParamApprox_eq loss H_inv D θ_hat θ_w w hH herm hwerm hdiff_hat hdiff_w,
    norm_neg]
  have hsum_rem : ‖∑ i : ι, w i • gradientTaylorRemainder loss (D i) θ_hat θ_w‖ ≤
      (M / 2) * ‖θ_w - θ_hat‖ ^ 2 := by
    calc _ ≤ ∑ i : ι, ‖w i • gradientTaylorRemainder loss (D i) θ_hat θ_w‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, w i * ((M / 2) * ‖θ_w - θ_hat‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg i)]
          exact mul_le_mul_of_nonneg_left
            (norm_sub_fderiv_le_half_mul_sq (hdiff2 i) (hcont2 i) (hlip2 i)) (hw_nonneg i)
      _ = (M / 2) * ‖θ_w - θ_hat‖ ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  exact (H_inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) hsum_rem))
    (norm_nonneg H_inv))

/-- Second-order $O(\|w - u_\iota\|^2)$ parameter error bound under strong convexity of the
weighted empirical risk and Lipschitz second Fréchet derivatives. -/
theorem norm_sub_influenceParamApprox_le_mul_weight_sq {μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hstrong : μ * ‖θ_w - θ_hat‖ ^ 2 ≤
      (fderiv ℝ (weightedEmpiricalRisk loss D w) θ_w -
        fderiv ℝ (weightedEmpiricalRisk loss D w) θ_hat) (θ_w - θ_hat)) :
    ‖θ_w - influenceParamApprox loss H_inv D θ_hat w‖ ≤
      ‖H_inv‖ *
        (√(∑ i : ι, ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ^ 2) *
            √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) / μ +
          (M / 2) * (√(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) / μ) ^ 2) *
        ‖w - uniformWeightVector ι‖ ^ 2 := by
  set C_H := √(∑ i : ι, ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ^ 2)
  set G := √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2); set δ := ‖w - uniformWeightVector ι‖
  have hdisp : ‖θ_w - θ_hat‖ ≤ (G / μ) * δ := by
    simpa only [div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm] using
      norm_sub_le_of_strongConvex loss D θ_hat θ_w w hμ herm hwerm hdiff_hat hdiff_w hstrong
  have h1 := mul_le_mul (norm_weightedHessian_sub_empiricalHessian_le loss D θ_hat w) hdisp
    (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdisp 2)
    (div_nonneg hM zero_le_two)
  calc _ ≤ ‖H_inv‖ * ((C_H * δ) * ((G / μ) * δ) + (M / 2) * ((G / μ) * δ) ^ 2) :=
        (norm_sub_influenceParamApprox_le loss H_inv D θ_hat θ_w w hH herm hwerm hdiff_hat hdiff_w
          hw_nonneg hw_sum hdiff2 hcont2 hlip2).trans
          (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg H_inv))
    _ = _ := by ring

/-- Sharp quadratic $O(\|\theta_w - \hat{\theta}\|^2)$ parameter error bound when all per-sample
Hessians agree at $\hat{\theta}$. -/
theorem norm_sub_influenceParamApprox_le_mul_sq_of_const_hessian
    (hhess_const : ∀ i : ι,
      fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat = empiricalHessian loss D θ_hat) :
    ‖θ_w - influenceParamApprox loss H_inv D θ_hat w‖ ≤ ‖H_inv‖ * (M / 2) * ‖θ_w - θ_hat‖ ^ 2 := by
  have hgen := norm_sub_influenceParamApprox_le loss H_inv D θ_hat θ_w w hH herm hwerm
    hdiff_hat hdiff_w hw_nonneg hw_sum hdiff2 hcont2 hlip2
  have hHw : weightedHessian loss D θ_hat w = empiricalHessian loss D θ_hat := by
    rw [weightedHessian_def]; simp_rw [hhess_const, ← Finset.sum_smul, hw_sum, one_smul]
  simp [hHw] at hgen; rwa [mul_assoc]

/-- Sharp quadratic $O(\|\theta_w - \hat{\theta}\|^2)$ parameter error bound under a ray-ratio
condition $\|w - u_\iota\| \le \kappa \|\theta_w - \hat{\theta}\|$. -/
theorem norm_sub_influenceParamApprox_le_mul_sq_of_weight_le {κ : ℝ}
    (hκ : ‖w - uniformWeightVector ι‖ ≤ κ * ‖θ_w - θ_hat‖) :
    ‖θ_w - influenceParamApprox loss H_inv D θ_hat w‖ ≤
      ‖H_inv‖ * (κ * √(∑ i : ι, ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ^ 2) + M / 2) *
        ‖θ_w - θ_hat‖ ^ 2 := by
  set C_H := √(∑ i : ι, ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ^ 2)
  have hHdiff : ‖weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat‖ *
      ‖θ_w - θ_hat‖ ≤ (C_H * (κ * ‖θ_w - θ_hat‖)) * ‖θ_w - θ_hat‖ :=
    mul_le_mul_of_nonneg_right ((norm_weightedHessian_sub_empiricalHessian_le loss D θ_hat w).trans
      (mul_le_mul_of_nonneg_left hκ (Real.sqrt_nonneg _))) (norm_nonneg _)
  calc _ ≤ ‖H_inv‖ * ((C_H * (κ * ‖θ_w - θ_hat‖)) * ‖θ_w - θ_hat‖ + (M / 2) * ‖θ_w - θ_hat‖ ^ 2) :=
        (norm_sub_influenceParamApprox_le loss H_inv D θ_hat θ_w w hH herm hwerm hdiff_hat hdiff_w
          hw_nonneg hw_sum hdiff2 hcont2 hlip2).trans
          (mul_le_mul_of_nonneg_left (add_le_add hHdiff le_rfl) (norm_nonneg H_inv))
    _ = _ := by ring

section PredBounds

variable (f : X → Θ → ℝ) (x_star : X) {M_f : ℝ}
  (hf_diff : ∀ θ ∈ segment ℝ θ_hat θ_w, DifferentiableAt ℝ (f x_star) θ)
  (hf_cont : ContinuousOn (fderiv ℝ (f x_star)) (segment ℝ θ_hat θ_w))
  (hf_lip : ∀ θ ∈ segment ℝ θ_hat θ_w,
    ‖fderiv ℝ (f x_star) θ - fderiv ℝ (f x_star) θ_hat‖ ≤ M_f * ‖θ - θ_hat‖)

include hf_diff hf_cont hf_lip

omit [Nonempty ι] hH herm hwerm hdiff_hat hdiff_w hw_nonneg hw_sum hdiff2 hcont2 hlip2 in
private theorem abs_sub_influencePredApprox_split :
    |f x_star θ_w - influencePredApprox f loss H_inv D θ_hat w x_star| ≤
      (M_f / 2) * ‖θ_w - θ_hat‖ ^ 2 +
        ‖fderiv ℝ (f x_star) θ_hat‖ * ‖θ_w - influenceParamApprox loss H_inv D θ_hat w‖ := by
  have hsub : fderiv ℝ (f x_star) θ_hat (θ_w - influenceParamApprox loss H_inv D θ_hat w) =
      fderiv ℝ (f x_star) θ_hat (θ_w - θ_hat) -
        fderiv ℝ (f x_star) θ_hat (influenceParamApprox loss H_inv D θ_hat w - θ_hat) := by
    rw [← map_sub]; congr 1; abel
  rw [show f x_star θ_w - influencePredApprox f loss H_inv D θ_hat w x_star =
      (f x_star θ_w - f x_star θ_hat - fderiv ℝ (f x_star) θ_hat (θ_w - θ_hat)) +
        fderiv ℝ (f x_star) θ_hat (θ_w - influenceParamApprox loss H_inv D θ_hat w) by
    rw [influencePredApprox_def, hsub]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    (by simpa only [Real.norm_eq_abs] using norm_sub_fderiv_le_half_mul_sq hf_diff hf_cont hf_lip)
    (by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _))

/-- General sharp prediction error bound for `influencePredApprox`. -/
theorem abs_sub_influencePredApprox_le :
    |f x_star θ_w - influencePredApprox f loss H_inv D θ_hat w x_star| ≤
      (M_f / 2) * ‖θ_w - θ_hat‖ ^ 2 + ‖fderiv ℝ (f x_star) θ_hat‖ * (‖H_inv‖ *
        (‖weightedHessian loss D θ_hat w - empiricalHessian loss D θ_hat‖ * ‖θ_w - θ_hat‖ +
          (M / 2) * ‖θ_w - θ_hat‖ ^ 2)) :=
  (abs_sub_influencePredApprox_split loss H_inv D θ_hat θ_w w f x_star hf_diff hf_cont hf_lip).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (norm_sub_influenceParamApprox_le loss H_inv D θ_hat θ_w w hH herm hwerm hdiff_hat hdiff_w
        hw_nonneg hw_sum hdiff2 hcont2 hlip2) (norm_nonneg _)))

/-- Second-order $O(\|w - u_\iota\|^2)$ prediction error bound under strong convexity. -/
theorem abs_sub_influencePredApprox_le_mul_weight_sq {μ : ℝ} (hM : 0 ≤ M) (hMf : 0 ≤ M_f)
    (hμ : 0 < μ)
    (hstrong : μ * ‖θ_w - θ_hat‖ ^ 2 ≤
      (fderiv ℝ (weightedEmpiricalRisk loss D w) θ_w -
        fderiv ℝ (weightedEmpiricalRisk loss D w) θ_hat) (θ_w - θ_hat)) :
    |f x_star θ_w - influencePredApprox f loss H_inv D θ_hat w x_star| ≤
      ((M_f / 2) * (√(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) / μ) ^ 2 +
        ‖fderiv ℝ (f x_star) θ_hat‖ * ‖H_inv‖ *
          (√(∑ i : ι, ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ^ 2) *
              √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) / μ +
            (M / 2) * (√(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2) / μ) ^ 2)) *
        ‖w - uniformWeightVector ι‖ ^ 2 := by
  set C_H := √(∑ i : ι, ‖fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat‖ ^ 2)
  set G := √(∑ i : ι, ‖fderiv ℝ (loss (D i)) θ_hat‖ ^ 2); set δ := ‖w - uniformWeightVector ι‖
  have hdisp : ‖θ_w - θ_hat‖ ≤ (G / μ) * δ := by
    simpa only [div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm] using
      norm_sub_le_of_strongConvex loss D θ_hat θ_w w hμ herm hwerm hdiff_hat hdiff_w hstrong
  have hf_term := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdisp 2)
    (div_nonneg hMf zero_le_two)
  have hparam := norm_sub_influenceParamApprox_le_mul_weight_sq loss H_inv D θ_hat θ_w w
    hH herm hwerm hdiff_hat hdiff_w hw_nonneg hw_sum hdiff2 hcont2 hlip2 hM hμ hstrong
  calc _ ≤ (M_f / 2) * ((G / μ) * δ) ^ 2 +
          ‖fderiv ℝ (f x_star) θ_hat‖ * (‖H_inv‖ * (C_H * G / μ + (M / 2) * (G / μ) ^ 2) * δ ^ 2) :=
        (abs_sub_influencePredApprox_split loss H_inv D θ_hat θ_w w f x_star
          hf_diff hf_cont hf_lip).trans
          (add_le_add hf_term (mul_le_mul_of_nonneg_left hparam (norm_nonneg _)))
    _ = _ := by ring

/-- Quadratic $O(\|\theta_w - \hat{\theta}\|^2)$ prediction error bound when all per-sample
Hessians agree at $\hat{\theta}$. -/
theorem abs_sub_influencePredApprox_le_mul_sq_of_const_hessian
    (hhess_const : ∀ i : ι,
      fderiv ℝ (fderiv ℝ (loss (D i))) θ_hat = empiricalHessian loss D θ_hat) :
    |f x_star θ_w - influencePredApprox f loss H_inv D θ_hat w x_star| ≤
      (M_f / 2 + ‖fderiv ℝ (f x_star) θ_hat‖ * ‖H_inv‖ * (M / 2)) * ‖θ_w - θ_hat‖ ^ 2 := by
  have hparam := norm_sub_influenceParamApprox_le_mul_sq_of_const_hessian loss H_inv D θ_hat θ_w w
    hH herm hwerm hdiff_hat hdiff_w hw_nonneg hw_sum hdiff2 hcont2 hlip2 hhess_const
  calc _ ≤ (M_f / 2) * ‖θ_w - θ_hat‖ ^ 2 +
          ‖fderiv ℝ (f x_star) θ_hat‖ * (‖H_inv‖ * (M / 2) * ‖θ_w - θ_hat‖ ^ 2) :=
        (abs_sub_influencePredApprox_split loss H_inv D θ_hat θ_w w f x_star
          hf_diff hf_cont hf_lip).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hparam (norm_nonneg _)))
    _ = _ := by ring

end PredBounds

end BoundFamily

end ErrorBounds

/-! ### Counterexample to the Unqualified $O(\|\hat{\theta}_w - \hat{\theta}\|^2)$ Claim -/

section Counterexample

private def ceA : Fin 3 → ℝ | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 2
private def ceB : Fin 3 → ℝ | 0 => 1 | 1 => -1 | 2 => 0
private def ceLoss (i : Fin 3) (θ : ℝ) : ℝ := ceA i * θ ^ 2 + ceB i * θ
private def ceHInv : StrongDual ℝ ℝ →L[ℝ] ℝ := (2⁻¹ : ℝ) • ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
private def ceT (k : ℕ) : ℝ := (10 * ((k : ℝ) + 1))⁻¹
private def ceWeights (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ match i with
    | 0 => 1 / 3 - ceT k + (ceT k) ^ 3 | 1 => 1 / 3 - ceT k - (ceT k) ^ 3 | 2 => 1 / 3 + 2 * ceT k
private def ceThetaW (k : ℕ) : ℝ := -(ceWeights k 0 - ceWeights k 1) / (1 + 3 * ceWeights k 2)

private theorem fderiv_ceLoss_eq (i : Fin 3) (θ : ℝ) :
    fderiv ℝ (ceLoss i) θ = (2 * ceA i * θ + ceB i) • ContinuousLinearMap.id ℝ ℝ := by
  have hsq : HasDerivAt (fun x : ℝ ↦ ceA i * x ^ 2) (2 * ceA i * θ) θ := by
    convert (hasDerivAt_pow 2 θ).const_mul (ceA i) using 1; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ ceB i * x) (ceB i) θ := by
    simpa using (hasDerivAt_id θ).const_mul (ceB i)
  rw [show (2 * ceA i * θ + ceB i) • ContinuousLinearMap.id ℝ ℝ =
    ContinuousLinearMap.toSpanSingleton ℝ (2 * ceA i * θ + ceB i) by ext; simp]
  exact (hsq.fun_add hlin).hasFDerivAt.fderiv

private theorem fderiv_fderiv_ceLoss_eq (i : Fin 3) (θ : ℝ) :
    fderiv ℝ (fderiv ℝ (ceLoss i)) θ = ContinuousLinearMap.smulRight
      ((2 * ceA i) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
  rw [show fderiv ℝ (ceLoss i) = fun x ↦ (2 * ceA i * x + ceB i) • ContinuousLinearMap.id ℝ ℝ from
    funext (fderiv_ceLoss_eq i)]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * ceA i * x + ceB i) (2 * ceA i) θ := by
    simpa using ((hasDerivAt_id θ).const_mul (2 * ceA i)).add_const (ceB i)
  have hsp : ContinuousLinearMap.toSpanSingleton ℝ (2 * ceA i) =
      (2 * ceA i) • ContinuousLinearMap.id ℝ ℝ := by ext; simp
  exact ((hsp ▸ h1.hasFDerivAt).smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv

private theorem ceThetaW_eq (k : ℕ) : ceThetaW k = -(ceT k) ^ 3 / (1 + 3 * ceT k) := by
  rw [ceThetaW]; change -((1 / 3 - ceT k + (ceT k) ^ 3) - (1 / 3 - ceT k - (ceT k) ^ 3)) /
    (1 + 3 * (1 / 3 + 2 * ceT k)) = _
  rw [show -((1 / 3 - ceT k + (ceT k) ^ 3) - (1 / 3 - ceT k - (ceT k) ^ 3)) =
      2 * (-(ceT k) ^ 3) by ring, show 1 + 3 * (1 / 3 + 2 * ceT k) = 2 * (1 + 3 * ceT k) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem ceEmpiricalRisk_min (θ : ℝ) :
    empiricalRisk ceLoss id 0 ≤ empiricalRisk ceLoss id θ := by
  have hemp : ∀ x : ℝ, empiricalRisk ceLoss id x = x ^ 2 := fun x ↦ by
    rw [empiricalRisk_def, Fin.sum_univ_three]
    simp only [Fintype.card_fin, Nat.cast_ofNat, id_eq, ceLoss, ceA, ceB]; ring
  rw [hemp 0, hemp θ]; norm_num; exact sq_nonneg θ

private theorem ceWeightedRisk_min (k : ℕ) (θ : ℝ) :
    weightedEmpiricalRisk ceLoss id (ceWeights k) (ceThetaW k) ≤
      weightedEmpiricalRisk ceLoss id (ceWeights k) θ := by
  have ht0 : 0 < ceT k := by rw [ceT]; positivity
  have hw : ∀ x : ℝ, weightedEmpiricalRisk ceLoss id (ceWeights k) x =
      (1 + 3 * ceT k) * x ^ 2 + 2 * (ceT k) ^ 3 * x := fun x ↦ by
    rw [weightedEmpiricalRisk_def, Fin.sum_univ_three]; simp only [id_eq, ceLoss, ceA, ceB]
    change (1 / 3 - ceT k + (ceT k) ^ 3) * (1 / 2 * x ^ 2 + 1 * x) +
        (1 / 3 - ceT k - (ceT k) ^ 3) * (1 / 2 * x ^ 2 + (-1) * x) +
        (1 / 3 + 2 * ceT k) * (2 * x ^ 2 + 0 * x) = _; ring
  have hdiff : weightedEmpiricalRisk ceLoss id (ceWeights k) θ -
      weightedEmpiricalRisk ceLoss id (ceWeights k) (ceThetaW k) =
      (1 + 3 * ceT k) * (θ - ceThetaW k) ^ 2 := by
    rw [hw θ, hw (ceThetaW k), ceThetaW_eq]; field_simp [(by linarith : (1 : ℝ) + 3 * ceT k ≠ 0)]
    ring
  linarith [show 0 ≤ (1 + 3 * ceT k) * (θ - ceThetaW k) ^ 2 by positivity]

/-- Counterexample refuting the unqualified $O(\|\hat{\theta}_w - \hat{\theta}\|^2)$ error claim
for the influence-function parameter approximation: smooth ($C^\infty$), strongly convex quadratic
per-sample losses on $\mathbb{R}$ ($n = 3$) with constant per-sample Hessians, global uniform ERM
$\hat{\theta} = 0$, invertible empirical Hessian $H = 2$, strictly positive simplex weights
$w^{(k)} \to u_3$, and unique global weighted ERMs $\theta_{w^{(k)}} \to 0$
($\theta_{w^{(k)}} \ne 0$) with
$\|\theta_{w^{(k)}} - \hat{\theta}_{w^{(k)}}^{\mathrm{IF}}\| / \|\theta_{w^{(k)}} - 0\|^2 \to
+\infty$. -/
theorem counterexample_appendixA1_not_bigO_param_sq :
    ∃ (loss : Fin 3 → ℝ → ℝ) (H_inv : StrongDual ℝ ℝ →L[ℝ] ℝ)
      (w : ℕ → EuclideanSpace ℝ (Fin 3)) (θ_w : ℕ → ℝ),
      (∀ i, ContDiff ℝ ⊤ (loss i)) ∧ (∀ i, Differentiable ℝ (loss i)) ∧
      (∀ i, Differentiable ℝ (fderiv ℝ (loss i))) ∧
      (∀ i θ, fderiv ℝ (fderiv ℝ (loss i)) θ = fderiv ℝ (fderiv ℝ (loss i)) 0) ∧
      (∀ θ, empiricalRisk loss id 0 ≤ empiricalRisk loss id θ) ∧ IsERM loss id 0 ∧
      (∀ v : ℝ, H_inv (empiricalHessian loss id 0 v) = v) ∧
      (∀ k i, 0 < w k i) ∧ (∀ k, ∑ i, w k i = 1) ∧
      Tendsto w atTop (𝓝 (uniformWeightVector (Fin 3))) ∧
      (∀ k θ, weightedEmpiricalRisk loss id (w k) (θ_w k) ≤
        weightedEmpiricalRisk loss id (w k) θ) ∧
      (∀ k, IsWeightedERM loss id (w k) (θ_w k)) ∧ Tendsto θ_w atTop (𝓝 0) ∧ (∀ k, θ_w k ≠ 0) ∧
      Tendsto (fun k ↦ ‖θ_w k - influenceParamApprox loss H_inv id 0 (w k)‖ / ‖θ_w k - 0‖ ^ 2)
        atTop atTop := by
  have hceT_pos : ∀ k : ℕ, 0 < ceT k := fun k ↦ by rw [ceT]; positivity
  have hceT_lim : Tendsto ceT atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
      (by norm_num))
  refine ⟨ceLoss, ceHInv, ceWeights, ceThetaW,
    fun i ↦ (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id),
    fun i θ ↦ ((differentiableAt_id.pow 2).const_mul _).add (differentiableAt_id.const_mul _),
    fun i θ ↦ by
      rw [show fderiv ℝ (ceLoss i) = fun x ↦ (2 * ceA i * x + ceB i) • ContinuousLinearMap.id ℝ ℝ
        from funext (fderiv_ceLoss_eq i)]
      exact ((differentiableAt_id.const_mul _).add_const _).smul_const _,
    fun i θ ↦ by rw [fderiv_fderiv_ceLoss_eq, fderiv_fderiv_ceLoss_eq],
    ceEmpiricalRisk_min, isERM_of_isMinOn_univ ceEmpiricalRisk_min, ?_, ?_, ?_, ?_,
    ceWeightedRisk_min, fun k ↦ isWeightedERM_of_isMinOn_univ (ceWeightedRisk_min k), ?_, ?_, ?_⟩
  · intro v; rw [empiricalHessian_def, ceHInv, Fin.sum_univ_three]
    simp only [Fintype.card_fin, Nat.cast_ofNat, id_eq, fderiv_fderiv_ceLoss_eq, ceA, smul_apply,
      add_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  · intro k i; have ht0 := hceT_pos k
    have ht1 : ceT k ≤ 1 / 10 := by
      rw [ceT]; simpa only [one_div] using inv_anti₀ (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (10 : ℝ) ≤ 10 * ((k : ℝ) + 1))
    have ht3 : (ceT k) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ ht0.le ht1 3
    fin_cases i
    · change 0 < 1 / 3 - ceT k + (ceT k) ^ 3; nlinarith [pow_pos ht0 3]
    · change 0 < 1 / 3 - ceT k - (ceT k) ^ 3; linarith
    · change 0 < 1 / 3 + 2 * ceT k; linarith
  · intro k; rw [Fin.sum_univ_three]
    change (1 / 3 - ceT k + (ceT k) ^ 3) + (1 / 3 - ceT k - (ceT k) ^ 3) + (1 / 3 + 2 * ceT k) = 1
    ring
  · have hpi : Tendsto (fun k i ↦ ceWeights k i) atTop (𝓝 fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simpa [ceWeights] using (tendsto_const_nhds.sub hceT_lim).add (hceT_lim.pow 3)
      · simpa [ceWeights] using (tendsto_const_nhds.sub hceT_lim).sub (hceT_lim.pow 3)
      · simpa [ceWeights] using tendsto_const_nhds.add (hceT_lim.const_mul 2)
    rw [show uniformWeightVector (Fin 3) = (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun _ ↦ (3 : ℝ)⁻¹) from by ext i; simp [uniformWeightVector_apply]]
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp hpi
  · rw [show ceThetaW = fun k ↦ -(ceT k) ^ 3 / (1 + 3 * ceT k) from funext ceThetaW_eq]
    have hdiv := (hceT_lim.pow 3).neg.div (tendsto_const_nhds.add (hceT_lim.const_mul 3))
      (by norm_num : (1 : ℝ) + 3 * 0 ≠ 0)
    rw [show -(0 : ℝ) ^ 3 / (1 + 3 * 0) = 0 by norm_num] at hdiv; exact hdiv
  · intro k; rw [ceThetaW_eq]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hceT_pos k).ne')) (by linarith [hceT_pos k])
  · have hratio : ∀ k : ℕ, ‖ceThetaW k - influenceParamApprox ceLoss ceHInv id 0 (ceWeights k)‖ /
        ‖ceThetaW k - 0‖ ^ 2 = 3 * (1 + 3 * ceT k) / (ceT k) ^ 2 := fun k ↦ by
      have ht0 := hceT_pos k; have hpos : 0 < 1 + 3 * ceT k := by linarith
      have hif : influenceParamApprox ceLoss ceHInv id 0 (ceWeights k) = -(ceT k) ^ 3 := by
        rw [influenceParamApprox_def, weightedGradientDiff_def, ceHInv, Fin.sum_univ_three]
        simp only [Fintype.card_fin, Nat.cast_ofNat, id_eq, fderiv_ceLoss_eq, ceA, ceB, smul_apply,
          ContinuousLinearMap.apply_apply, add_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          mul_one]
        change 0 - 2⁻¹ * (((1 / 3 - ceT k + (ceT k) ^ 3) - 3⁻¹) * (2 * (1 / 2) * 0 + 1) +
            ((1 / 3 - ceT k - (ceT k) ^ 3) - 3⁻¹) * (2 * (1 / 2) * 0 + -1) +
            ((1 / 3 + 2 * ceT k) - 3⁻¹) * (2 * 2 * 0 + 0)) = -(ceT k) ^ 3; ring
      have herr : ceThetaW k - influenceParamApprox ceLoss ceHInv id 0 (ceWeights k) =
          3 * (ceT k) ^ 4 / (1 + 3 * ceT k) := by rw [ceThetaW_eq, hif]; field_simp [hpos.ne']; ring
      rw [herr, ceThetaW_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_div, abs_neg, abs_of_pos (pow_pos ht0 3), abs_of_pos hpos]
      field_simp [ht0.ne', hpos.ne']
    simp_rw [hratio]
    refine tendsto_atTop_mono (fun k ↦ ?_)
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
        (by norm_num : (0 : ℝ) < 300))
    have ht0 := hceT_pos k; have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.le_add_left 1 k
    have hinv : 3 / (ceT k) ^ 2 = 300 * ((k : ℝ) + 1) ^ 2 := by
      rw [ceT]; field_simp [(by positivity : (10 : ℝ) * ((k : ℝ) + 1) ≠ 0)]; ring
    nlinarith [div_le_div_of_nonneg_right (by linarith : (3 : ℝ) ≤ 3 * (1 + 3 * ceT k))
      (sq_nonneg (ceT k))]

end Counterexample
end Papers.arxiv_2508_01418
end
