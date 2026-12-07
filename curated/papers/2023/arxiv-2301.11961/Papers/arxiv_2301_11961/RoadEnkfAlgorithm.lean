module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11961.EnsembleKalmanRecursion
public import Papers.arxiv_2301_11961.EvaluationAndObservation

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ROAD-EnKF Algorithm, Reparameterization Trick, and Pathwise Differentiability

Formalizes Section 3.3 and the
training/test regularized pipeline of Section 4.3 (`\label{ssec:latent_regularization}`, line 470)
in Yuming Chen, Daniel Sanz-Alonso, and Rebecca Willett, *Reduced-Order Autodifferentiable Ensemble
Kalman Filters* (`ROAD-EnKF.tex`):
1. **Reparameterization trick (`\label{ssec:main-algorithm}`, line 344)**:
   `reparamGaussianNoise L ε` maps a standard Gaussian sample $\varepsilon \sim \mathcal{N}(0, I)$
   to $L \varepsilon \sim \mathcal{N}(0, L L^\top)$ (`hasLaw_reparamGaussianNoise`) while preserving
   Fréchet differentiability with respect to parameter-dependent square-root factors $L(\theta)$
   (`differentiableAt_reparamGaussianNoise`).
2. **Matrix determinant and inverse differentiability on positive-definite matrices**:
   entrywise $\mathbb{R}$-differentiability of `Matrix.det`, `Matrix.adjugate`,
   `Real.log ∘ Matrix.det`, and `Matrix.inv` around any positive-definite matrix $A(\theta_0) \succ
   0$ (`differentiableAt_matrix_det`, `differentiableAt_matrix_inv_of_posDef`,
   `differentiableAt_log_matrix_det_of_posDef`).
3. **Pathwise Fréchet differentiability of EnKF trajectories and log-likelihoods
   (`\label{ssec:main-algorithm}`, line 362)**: proves `Differentiable ℝ` of the single-step
   Kalman gain, analysis ensemble, innovation log-likelihood increment, sequential $T$-step
   trajectory `enkfParticles`, horizon-$T$ estimator `enkfLogLikelihood`, mini-batch estimator
   `batchEnKFLogLikelihood`, and TBPTT subwindow objective `enkfSubwindowLogLikelihood` whenever
   $N \ge 2$, $R_t(\theta) \succ 0$, and the model maps are $\mathbb{R}$-differentiable.
4. **Algorithm 2 & probabilistic pushforward interpretation
   (line 350)**: defines `augmentedReducedOrderSSM` for regularized training, stochastic
   gradient-ascent parameter updates `roadEnkfGradientStep` and `roadEnkfTrainIterates` (line 363),
   test-phase state reconstruction `roadEnkfReconstructParticles`, open-loop latent and
   decoded forecasting `roadEnkfOpenLoopLatentForecast` / `roadEnkfForecastParticles`
   (lines 367–368), pushforward of empirical particle measures (`map_empiricalParticleMeasure`),
   and a joint non-vacuity witness `exists_differentiable_roadEnkf_witness`.

## Main declarations

- Reparameterization & matrix calculus: `Papers.arxiv_2301_11961.reparamGaussianNoise`,
  `Papers.arxiv_2301_11961.hasLaw_reparamGaussianNoise`,
  `Papers.arxiv_2301_11961.differentiableAt_reparamGaussianNoise`,
  `Papers.arxiv_2301_11961.differentiableAt_matrix_det`,
  `Papers.arxiv_2301_11961.differentiableAt_matrix_adjugate`,
  `Papers.arxiv_2301_11961.differentiableAt_matrix_inv_of_posDef`,
  `Papers.arxiv_2301_11961.differentiableAt_log_matrix_det_of_posDef`.
- Pathwise EnKF differentiability:
  `Papers.arxiv_2301_11961.differentiableAt_enkfForecastStep`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfKalmanGain_entry`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfAnalysisStep`,
  `Papers.arxiv_2301_11961.differentiableAt_enkfLogLikelihoodStep`,
  `Papers.arxiv_2301_11961.differentiable_enkfParticles`,
  `Papers.arxiv_2301_11961.differentiable_enkfLogLikelihood`,
  `Papers.arxiv_2301_11961.differentiable_batchEnKFLogLikelihood`,
  `Papers.arxiv_2301_11961.differentiable_enkfSubwindowLogLikelihood`.
- Algorithm 2 & empirical pushforward:
  `Papers.arxiv_2301_11961.augmentedReducedOrderSSM`,
  `Papers.arxiv_2301_11961.posDef_augmentedReducedOrderSSM_R`,
  `Papers.arxiv_2301_11961.roadEnkfGradientStep`,
  `Papers.arxiv_2301_11961.roadEnkfTrainIterates`,
  `Papers.arxiv_2301_11961.roadEnkfReconstructParticles`,
  `Papers.arxiv_2301_11961.roadEnkfOpenLoopLatentForecast`,
  `Papers.arxiv_2301_11961.roadEnkfForecastParticles`,
  `Papers.arxiv_2301_11961.empiricalParticleMeasure`,
  `Papers.arxiv_2301_11961.map_empiricalParticleMeasure`,
  `Papers.arxiv_2301_11961.exists_differentiable_roadEnkf_witness`.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
- Section 3.3 (`\label{ssec:main-algorithm}`, lines 343–375) and Section 4.3
  (`\label{ssec:latent_regularization}`, line 470).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11961

/-! ### 1. Reparameterization Trick and Matrix Calculus on Positive-Definite Matrices -/

section ReparamAndMatrixCalculus

/-- Gaussian reparameterization map $\varepsilon \mapsto L \varepsilon$ transforming a standard
normal sample $\varepsilon \sim \mathcal{N}(0, I)$ into a correlated Gaussian perturbation
$\mathcal{N}(0, L L^\top)$ (`ROAD-EnKF.tex`, Section 3.3, line 344). -/
noncomputable def reparamGaussianNoise {d : Type*} [Fintype d] [DecidableEq d]
    (L : Matrix d d ℝ) (ε : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  L.toEuclideanLin ε

lemma reparamGaussianNoise_def {d : Type*} [Fintype d] [DecidableEq d]
    (L : Matrix d d ℝ) (ε : EuclideanSpace ℝ d) :
    reparamGaussianNoise L ε = L.toEuclideanLin ε := rfl

@[simp, grind =] lemma reparamGaussianNoise_apply {d : Type*} [Fintype d] [DecidableEq d]
    (L : Matrix d d ℝ) (ε : EuclideanSpace ℝ d) :
    (reparamGaussianNoise L ε).ofLp = L.mulVec ε.ofLp := by
  simpa only [reparamGaussianNoise_def, Matrix.toLin'_apply] using
    Matrix.ofLp_toLpLin (p := 2) (q := 2) L ε

/-- **Gaussian Reparameterization Law**: if $\varepsilon \sim \mathcal{N}(0, I_d)$ under `P`, then
$L \varepsilon \sim \mathcal{N}(0, L L^\top)$ under `P`. -/
theorem hasLaw_reparamGaussianNoise {Ω d : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype d] [DecidableEq d] {ε : Ω → EuclideanSpace ℝ d}
    (hε : HasLaw ε (multivariateGaussian 0 (1 : Matrix d d ℝ)) P) (L : Matrix d d ℝ) :
    HasLaw (fun ω ↦ reparamGaussianNoise L (ε ω)) (multivariateGaussian 0 (L * Lᵀ)) P := by
  have h1 : (1 : Matrix d d ℝ).PosSemidef := Matrix.PosSemidef.one
  simpa only [reparamGaussianNoise_def, map_zero, add_zero, Matrix.mul_one] using
    HasLaw.affine_multivariateGaussian hε h1 L 0

private lemma differentiableAt_euclideanSpace_of_coord {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : E → EuclideanSpace ℝ ι} {θ₀ : E}
    (h : ∀ i, DifferentiableAt ℝ (fun θ ↦ (f θ).ofLp i) θ₀) :
    DifferentiableAt ℝ f θ₀ := by
  cases nonempty_fintype ι
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).comp_differentiableAt_iff.mp
    (differentiableAt_pi.mpr h)

private lemma differentiableAt_euclideanSpace_coord {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : E → EuclideanSpace ℝ ι} {θ₀ : E}
    (hf : DifferentiableAt ℝ f θ₀) (i : ι) :
    DifferentiableAt ℝ (fun θ ↦ (f θ).ofLp i) θ₀ := by
  cases nonempty_fintype ι
  exact differentiableAt_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).comp_differentiableAt_iff.mpr hf) i

/-- Pathwise Fréchet differentiability of `θ ↦ reparamGaussianNoise (L θ) ε` whenever each entry
of `L θ` is differentiable at `θ₀`. -/
theorem differentiableAt_reparamGaussianNoise {E d : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype d] [DecidableEq d]
    {L : E → Matrix d d ℝ} {θ₀ : E}
    (hL : ∀ i j, DifferentiableAt ℝ (fun θ ↦ L θ i j) θ₀) (ε : EuclideanSpace ℝ d) :
    DifferentiableAt ℝ (fun θ ↦ reparamGaussianNoise (L θ) ε) θ₀ := by
  refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
  simp only [reparamGaussianNoise_apply, Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun j _ ↦ (hL i j).mul_const (ε.ofLp j)

private lemma differentiableAt_finset_prod {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {θ₀ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ ∏ i ∈ s, f i θ) θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Entrywise $\mathbb{R}$-differentiability of `A : E → Matrix n n ℝ` implies differentiability
of the determinant `θ ↦ (A θ).det`. -/
theorem differentiableAt_matrix_det {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ (A θ).det) θ₀ := by
  simp_rw [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  exact (differentiableAt_finset_prod Finset.univ fun i _ ↦ hA (σ i) i).const_smul
    (Equiv.Perm.sign σ : ℤ)

/-- Entrywise $\mathbb{R}$-differentiability of `A : E → Matrix n n ℝ` implies entrywise
differentiability of the adjugate matrix `θ ↦ (A θ).adjugate i j`. -/
theorem differentiableAt_matrix_adjugate {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀) (i j : n) :
    DifferentiableAt ℝ (fun θ ↦ (A θ).adjugate i j) θ₀ := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiableAt_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self, differentiableAt_const]
  · simp [Matrix.updateRow_ne hr, hA r c]

/-- Entrywise Fréchet differentiability of the matrix inverse `θ ↦ (A θ)⁻¹ i j` around any
point `θ₀` where `A θ₀` is positive definite (`(A θ₀).det > 0`). -/
theorem differentiableAt_matrix_inv_of_posDef {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀)
    (hA₀ : (A θ₀).PosDef) (i j : n) :
    DifferentiableAt ℝ (fun θ ↦ (A θ)⁻¹ i j) θ₀ := by
  have hdet_ne : (A θ₀).det ≠ 0 := hA₀.det_pos.ne'
  have hinv_eq : (fun θ ↦ (A θ)⁻¹ i j) = fun θ ↦ ((A θ).det)⁻¹ * (A θ).adjugate i j := by
    funext θ; simp [Matrix.inv_def]
  rw [hinv_eq]
  exact ((differentiableAt_matrix_det hA).inv hdet_ne).mul
    (differentiableAt_matrix_adjugate hA i j)

/-- Fréchet differentiability of `θ ↦ Real.log (A θ).det` around any point `θ₀` where
`A θ₀` is positive definite. -/
theorem differentiableAt_log_matrix_det_of_posDef {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    {A : E → Matrix n n ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀)
    (hA₀ : (A θ₀).PosDef) :
    DifferentiableAt ℝ (fun θ ↦ Real.log (A θ).det) θ₀ :=
  (differentiableAt_matrix_det hA).log hA₀.det_pos.ne'

end ReparamAndMatrixCalculus

/-! ### 2. Pathwise Fréchet Differentiability of Stochastic EnKF and Log-Likelihood -/

section EnKFDifferentiability

/-- Single-step forecast differentiability for `enkfForecastStep`. -/
theorem differentiableAt_enkfForecastStep {E dz : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dz]
    {G : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dz}
    {zPrev ζ : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hG : ∀ n, DifferentiableAt ℝ (fun θ ↦ G θ (zPrev θ n)) θ₀)
    (hζ : ∀ n, DifferentiableAt ℝ (fun θ ↦ ζ θ n) θ₀) (n : Fin N) :
    DifferentiableAt ℝ (fun θ ↦ enkfForecastStep (G θ) (zPrev θ) (ζ θ) n) θ₀ := by
  cases nonempty_fintype dz
  simp only [enkfForecastStep_def]
  exact (hG n).add (hζ n)

private lemma differentiableAt_enkfInnovationCov_entry {E dz dy : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dy]
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} {zf : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀) (i j : dy) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfInnovationCov (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ) i j) θ₀ := by
  have hy_coord : ∀ (n : Fin N) (k : dy),
      DifferentiableAt ℝ (fun θ ↦ enkfObsEnsemble (obsOp θ) (zf θ) n k) θ₀ :=
    fun n k ↦ differentiableAt_euclideanSpace_coord (hObs n) k
  have hmean : ∀ k : dy,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)) k) θ₀ := by
    intro k
    simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hy_coord n k).const_mul ((N : ℝ)⁻¹)
  simp only [enkfInnovationCov_apply, ensembleCovarianceMatrix_apply]
  refine (((DifferentiableAt.fun_sum fun n _ ↦
    ((hy_coord n i).sub (hmean i)).mul ((hy_coord n j).sub (hmean j))).const_mul
      (((N : ℝ) - 1)⁻¹)).add (hR i j))

/-- Entrywise Fréchet differentiability of the empirical EnKF Kalman gain
$\widehat{\mathcal{K}}(\theta) = \widehat{C}_{zy}(\theta)(\widehat{C}_{yy}(\theta) +
R(\theta))^{-1}$ for $N \ge 2$ and $R(\theta_0) \succ 0$. -/
theorem differentiableAt_enkfKalmanGain_entry {E dz dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dz] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} {zf : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hzf : ∀ n, DifferentiableAt ℝ (fun θ ↦ zf θ n) θ₀)
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀)
    (hR₀ : (R θ₀).PosDef) (i : dz) (j : dy) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfKalmanGain (fun m ↦ (zf θ m).ofLp)
        (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ) i j) θ₀ := by
  have hz_coord : ∀ (n : Fin N) (k : dz),
      DifferentiableAt ℝ (fun θ ↦ (zf θ n).ofLp k) θ₀ :=
    fun n k ↦ differentiableAt_euclideanSpace_coord (hzf n) k
  have hy_coord : ∀ (n : Fin N) (k : dy),
      DifferentiableAt ℝ (fun θ ↦ enkfObsEnsemble (obsOp θ) (zf θ) n k) θ₀ :=
    fun n k ↦ differentiableAt_euclideanSpace_coord (hObs n) k
  have hz_mean : ∀ k : dz,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (fun m ↦ (zf θ m).ofLp) k) θ₀ := by
    intro k; simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hz_coord n k).const_mul ((N : ℝ)⁻¹)
  have hy_mean : ∀ k : dy,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)) k) θ₀ := by
    intro k; simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hy_coord n k).const_mul ((N : ℝ)⁻¹)
  have hCzy : ∀ (r : dz) (c : dy),
      DifferentiableAt ℝ
        (fun θ ↦ ensembleCrossCovarianceMatrix (fun m ↦ (zf θ m).ofLp)
          (enkfObsEnsemble (obsOp θ) (zf θ)) r c) θ₀ := by
    intro r c
    simp only [ensembleCrossCovarianceMatrix_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦
      ((hz_coord n r).sub (hz_mean r)).mul ((hy_coord n c).sub (hy_mean c))).const_mul
        (((N : ℝ) - 1)⁻¹)
  have hInnovPos :
      (enkfInnovationCov (enkfObsEnsemble (obsOp θ₀) (zf θ₀)) (R θ₀)).PosDef :=
    posDef_enkfInnovationCov hN _ hR₀
  have hInnovInv : ∀ (r c : dy),
      DifferentiableAt ℝ
        (fun θ ↦ (enkfInnovationCov (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ))⁻¹ r c) θ₀ :=
    differentiableAt_matrix_inv_of_posDef
      (differentiableAt_enkfInnovationCov_entry hObs hR) hInnovPos
  simp only [enkfKalmanGain_apply, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hCzy i k).mul (hInnovInv k j)

/-- Fréchet differentiability of the single-step stochastic EnKF analysis particle
$z_t^n(\theta) = \widehat{z}_t^n(\theta) + \widehat{\mathcal{K}}_t(\theta)(y_t + \eta_t^n(\theta) -
\mathcal{H}_t(\theta, \widehat{z}_t^n(\theta)))$ for $N \ge 2$ and $R(\theta_0) \succ 0$. -/
theorem differentiableAt_enkfAnalysisStep {E dz dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite dz] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} (y : EuclideanSpace ℝ dy)
    {zf : E → Fin N → EuclideanSpace ℝ dz}
    {η : E → Fin N → EuclideanSpace ℝ dy} {θ₀ : E}
    (hzf : ∀ n, DifferentiableAt ℝ (fun θ ↦ zf θ n) θ₀)
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hη : ∀ n, DifferentiableAt ℝ (fun θ ↦ η θ n) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀)
    (hR₀ : (R θ₀).PosDef) (n : Fin N) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfAnalysisStep (obsOp θ) (R θ) y (zf θ) (η θ) n) θ₀ := by
  refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
  have hK := differentiableAt_enkfKalmanGain_entry hN hzf hObs hR hR₀ i
  have hres : ∀ j : dy,
      DifferentiableAt ℝ
        (fun θ ↦ y.ofLp j + (η θ n).ofLp j - enkfObsEnsemble (obsOp θ) (zf θ) n j) θ₀ := by
    intro j
    exact ((differentiableAt_const (y.ofLp j)).add
      (differentiableAt_euclideanSpace_coord (hη n) j)).sub
      (differentiableAt_euclideanSpace_coord (hObs n) j)
  simp only [enkfAnalysisStep_ofLp, enkfAnalysisParticle_apply, Matrix.mulVec, dotProduct]
  exact (differentiableAt_euclideanSpace_coord (hzf n) i).add
    (DifferentiableAt.fun_sum fun j _ ↦ (hK j).mul (hres j))

/-- Fréchet differentiability of the single-step EnKF Gaussian innovation log-likelihood
$\ell_{\mathrm{EnKF}, t}(\theta) = \log \mathcal{N}(y_t; \widehat{\mathcal{H}}_t(\theta),
\widehat{C}_{yy,t}(\theta) + R_t(\theta))$ for $N \ge 2$ and $R(\theta_0) \succ 0$. -/
theorem differentiableAt_enkfLogLikelihoodStep {E dz dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    {obsOp : E → EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : E → Matrix dy dy ℝ} (y : EuclideanSpace ℝ dy)
    {zf : E → Fin N → EuclideanSpace ℝ dz} {θ₀ : E}
    (hObs : ∀ n, DifferentiableAt ℝ (fun θ ↦ obsOp θ (zf θ n)) θ₀)
    (hR : ∀ i j, DifferentiableAt ℝ (fun θ ↦ R θ i j) θ₀)
    (hR₀ : (R θ₀).PosDef) :
    DifferentiableAt ℝ
      (fun θ ↦ enkfLogLikelihoodStep (obsOp θ) (R θ) y (zf θ)) θ₀ := by
  have hy_coord : ∀ (n : Fin N) (k : dy),
      DifferentiableAt ℝ (fun θ ↦ enkfObsEnsemble (obsOp θ) (zf θ) n k) θ₀ :=
    fun n k ↦ differentiableAt_euclideanSpace_coord (hObs n) k
  have hmean : ∀ k : dy,
      DifferentiableAt ℝ (fun θ ↦ ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)) k) θ₀ := by
    intro k; simp only [ensembleMean_apply]
    exact (DifferentiableAt.fun_sum fun n _ ↦ hy_coord n k).const_mul ((N : ℝ)⁻¹)
  have hInnovEntry := differentiableAt_enkfInnovationCov_entry hObs hR
  have hInnovPos :
      (enkfInnovationCov (enkfObsEnsemble (obsOp θ₀) (zf θ₀)) (R θ₀)).PosDef :=
    posDef_enkfInnovationCov hN _ hR₀
  have hlogdet := differentiableAt_log_matrix_det_of_posDef hInnovEntry hInnovPos
  have hinv := differentiableAt_matrix_inv_of_posDef hInnovEntry hInnovPos
  have hquad : DifferentiableAt ℝ
      (fun θ ↦ dotProduct (y.ofLp - ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ)))
        ((enkfInnovationCov (enkfObsEnsemble (obsOp θ) (zf θ)) (R θ))⁻¹ *ᵥ
          (y.ofLp - ensembleMean (enkfObsEnsemble (obsOp θ) (zf θ))))) θ₀ := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    refine ((differentiableAt_const (y.ofLp i)).sub (hmean i)).mul ?_
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (hinv i j).mul ((differentiableAt_const (y.ofLp j)).sub (hmean j))
  simp only [enkfLogLikelihoodStep_def, gaussianInnovLogLikelihoodStep_def]
  exact (((differentiableAt_const ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi))).add
    hlogdet).add hquad).const_mul (-(1 / 2 : ℝ))

private lemma differentiableAt_comp_pair {E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E × X → Y) (hF : Differentiable ℝ F) {x : E → X} {θ₀ : E}
    (hx : DifferentiableAt ℝ x θ₀) :
    DifferentiableAt ℝ (fun θ ↦ F (θ, x θ)) θ₀ :=
  DifferentiableAt.comp θ₀ (hg := hF.differentiableAt) (hf := differentiableAt_id.prodMk hx)

private lemma differentiableAt_finset_sum_real {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {θ₀ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ ∑ i ∈ s, f i θ) θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Pathwise Fréchet Differentiability of EnKF Particle Trajectories**: for $N \ge 2$,
positive-definite $R_t(\theta) \succ 0$, jointly $\mathbb{R}$-differentiable latent dynamics
$(\theta, z) \mapsto G_\alpha(z)$ and combined observation maps $(\theta, z) \mapsto
\mathcal{H}_{\gamma,t}(z)$, and $\mathbb{R}$-differentiable reparameterized perturbations
$(z_0(\theta), \zeta_t(\theta), \eta_t(\theta))$, every particle $z_t^n(\theta)$ is globally
`Differentiable ℝ` in $\theta$. -/
theorem differentiable_enkfParticles {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ n, Differentiable ℝ (fun θ ↦ z₀ θ n))
    (hζ : ∀ t n, Differentiable ℝ (fun θ ↦ ζ θ t n))
    (hη : ∀ t n, Differentiable ℝ (fun θ ↦ η θ t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) :
    ∀ t n, Differentiable ℝ (fun θ ↦ enkfParticles (M θ) y (z₀ θ) (ζ θ) (η θ) t n) := by
  let _ : Fintype dz := Fintype.ofFinite dz
  intro t
  induction t with
  | zero => intro n θ; exact hz₀ n θ
  | succ s ih =>
    intro n θ
    have hG_step : ∀ k, DifferentiableAt ℝ
        (fun θ' ↦ (M θ').G (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') s k)) θ :=
      fun k ↦ differentiableAt_comp_pair
        (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2) hG (ih k θ)
    have hzf : ∀ m, DifferentiableAt ℝ
        (fun θ' ↦ enkfForecastStep (M θ').G
          (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') s) (ζ θ' (s + 1)) m) θ := fun m ↦
      differentiableAt_enkfForecastStep hG_step (fun k ↦ hζ (s + 1) k θ) m
    have hObs_zf : ∀ m, DifferentiableAt ℝ
        (fun θ' ↦ (M θ').combinedObsOp (s + 1)
          (enkfForecastStep (M θ').G
            (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') s) (ζ θ' (s + 1)) m)) θ := fun m ↦
      differentiableAt_comp_pair
        (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp (s + 1) p.2)
        (hObs (s + 1)) (hzf m)
    simp_rw [enkfParticles_succ]
    exact differentiableAt_enkfAnalysisStep hN (y (s + 1)) hzf hObs_zf
      (fun m ↦ hη (s + 1) m θ) (fun i j ↦ hR (s + 1) i j θ) (hR_pos θ (s + 1)) n

/-- **Main Pathwise Autodiff Theorem (`\label{ssec:main-algorithm}`, line 362)**: under the
hypotheses of `differentiable_enkfParticles`, the sequential $T$-step EnKF data log-likelihood
estimator $\theta \mapsto \mathcal{L}_{\mathrm{EnKF}}(\theta)$ is globally Fréchet differentiable
(`Differentiable ℝ`). -/
theorem differentiable_enkfLogLikelihood {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ n, Differentiable ℝ (fun θ ↦ z₀ θ n))
    (hζ : ∀ t n, Differentiable ℝ (fun θ ↦ ζ θ t n))
    (hη : ∀ t n, Differentiable ℝ (fun θ ↦ η θ t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) (T : ℕ) :
    Differentiable ℝ (fun θ ↦ enkfLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) T) := by
  let _ : Fintype dz := Fintype.ofFinite dz
  have hz := differentiable_enkfParticles hN M y z₀ ζ η hG hObs hz₀ hζ hη hR hR_pos
  intro θ
  rw [show (fun θ' ↦ enkfLogLikelihood (M θ') y (z₀ θ') (ζ θ') (η θ') T) =
      fun θ' ↦ ∑ t ∈ Finset.Icc 1 T, enkfLogLikelihoodStep ((M θ').combinedObsOp t)
        ((M θ').R t) (y t) (enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t) from rfl]
  refine differentiableAt_finset_sum_real (Finset.Icc 1 T) fun t _ ↦ ?_
  have hG_step : ∀ k, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').G (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') (t - 1) k)) θ :=
    fun k ↦ differentiableAt_comp_pair
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2) hG (hz (t - 1) k θ)
  have hzf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m) θ := fun m ↦ by
    simp only [enkfForecastParticles_def]
    exact differentiableAt_enkfForecastStep hG_step (fun k ↦ hζ t k θ) m
  have hObs_zf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').combinedObsOp t
        (enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m)) θ := fun m ↦
    differentiableAt_comp_pair
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2)
      (hObs t) (hzf m)
  exact differentiableAt_enkfLogLikelihoodStep hN (y t) hObs_zf
    (fun i j ↦ hR t i j θ) (hR_pos θ t)

/-- Global Fréchet differentiability of the mini-batch averaged EnKF log-likelihood
$\theta \mapsto \bar{\mathcal{L}}_{\mathrm{EnKF}}(\theta; \mathcal{I}_B)$ (`\label{alg:ROAD-EnKF}`,
line 362). -/
theorem differentiable_batchEnKFLogLikelihood {E ι dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (IB : Finset ι)
    (y : ι → ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → ι → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ι → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ι → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ i n, Differentiable ℝ (fun θ ↦ z₀ θ i n))
    (hζ : ∀ i t n, Differentiable ℝ (fun θ ↦ ζ θ i t n))
    (hη : ∀ i t n, Differentiable ℝ (fun θ ↦ η θ i t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) (T : ℕ) :
    Differentiable ℝ (fun θ ↦ batchEnKFLogLikelihood (M θ) IB y (z₀ θ) (ζ θ) (η θ) T) := by
  intro θ
  rw [show (fun θ' ↦ batchEnKFLogLikelihood (M θ') IB y (z₀ θ') (ζ θ') (η θ') T) =
      fun θ' ↦ (IB.card : ℝ)⁻¹ *
        ∑ i ∈ IB, enkfLogLikelihood (M θ') (y i) (z₀ θ' i) (ζ θ' i) (η θ' i) T from rfl]
  refine (differentiableAt_finset_sum_real IB fun i _ ↦ ?_).const_mul ((IB.card : ℝ)⁻¹)
  exact differentiable_enkfLogLikelihood hN M (y i) (fun θ' ↦ z₀ θ' i) (fun θ' ↦ ζ θ' i)
    (fun θ' ↦ η θ' i) hG hObs (hz₀ i) (hζ i) (hη i) hR hR_pos T θ

/-- Global Fréchet differentiability of the TBPTT subwindow EnKF log-likelihood
$\theta \mapsto \mathcal{L}_{\mathrm{EnKF}}^{(t_0, t_1]}(\theta)$ (`ROAD-EnKF.tex`, Section 4.2,
line 416). -/
theorem differentiable_enkfSubwindowLogLikelihood {E dz du dy : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite dz] [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]
    {N : ℕ} (hN : 2 ≤ N)
    (M : E → ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
    (z₀ : E → Fin N → EuclideanSpace ℝ dz)
    (ζ : E → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : E → ℕ → Fin N → EuclideanSpace ℝ dy)
    (hG : Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2))
    (hObs : ∀ t, Differentiable ℝ (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2))
    (hz₀ : ∀ n, Differentiable ℝ (fun θ ↦ z₀ θ n))
    (hζ : ∀ t n, Differentiable ℝ (fun θ ↦ ζ θ t n))
    (hη : ∀ t n, Differentiable ℝ (fun θ ↦ η θ t n))
    (hR : ∀ t i j, Differentiable ℝ (fun θ ↦ (M θ).R t i j))
    (hR_pos : ∀ θ t, ((M θ).R t).PosDef) (t₀ t₁ : ℕ) :
    Differentiable ℝ (fun θ ↦ enkfSubwindowLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) t₀ t₁) := by
  let _ : Fintype dz := Fintype.ofFinite dz
  have hz := differentiable_enkfParticles hN M y z₀ ζ η hG hObs hz₀ hζ hη hR hR_pos
  intro θ
  rw [show (fun θ' ↦ enkfSubwindowLogLikelihood (M θ') y (z₀ θ') (ζ θ') (η θ') t₀ t₁) =
      fun θ' ↦ ∑ t ∈ Finset.Ioc t₀ t₁, enkfLogLikelihoodStep ((M θ').combinedObsOp t)
        ((M θ').R t) (y t) (enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t) from rfl]
  refine differentiableAt_finset_sum_real (Finset.Ioc t₀ t₁) fun t _ ↦ ?_
  have hG_step : ∀ k, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').G (enkfParticles (M θ') y (z₀ θ') (ζ θ') (η θ') (t - 1) k)) θ :=
    fun k ↦ differentiableAt_comp_pair
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).G p.2) hG (hz (t - 1) k θ)
  have hzf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m) θ := fun m ↦ by
    simp only [enkfForecastParticles_def]
    exact differentiableAt_enkfForecastStep hG_step (fun k ↦ hζ t k θ) m
  have hObs_zf : ∀ m, DifferentiableAt ℝ
      (fun θ' ↦ (M θ').combinedObsOp t
        (enkfForecastParticles (M θ') y (z₀ θ') (ζ θ') (η θ') t m)) θ := fun m ↦
    differentiableAt_comp_pair
      (fun p : E × EuclideanSpace ℝ dz ↦ (M p.1).combinedObsOp t p.2)
      (hObs t) (hzf m)
  exact differentiableAt_enkfLogLikelihoodStep hN (y t) hObs_zf
    (fun i j ↦ hR t i j θ) (hR_pos θ t)

end EnKFDifferentiability

/-! ### 3. Algorithm 2 (ROAD-EnKF), Regularized Training, and Probabilistic Pushforward -/

section RoadEnkfAlgorithm

/-- Augmented reduced-order SSM (`ROAD-EnKF.tex`, Section 4.3, line 470)
lifting the decoder to $z \mapsto [\mathcal{D}_\gamma(z)^\top, z^\top]^\top$ and observation noise
covariance to $R_t^{\mathrm{aug}} = \mathrm{diag}(R_t, \sigma^2 I_{d_z})$ for training-phase EnKF
likelihood regularization. -/
noncomputable def augmentedReducedOrderSSM {dz du dy : Type*} [DecidableEq dz]
    (M : ReducedOrderSSM dz du dy) (σ : ℝ) : ReducedOrderSSM dz (du ⊕ dz) (dy ⊕ dz) where
  G := M.G
  S := M.S
  D := fun z ↦ WithLp.toLp 2 (Sum.elim (M.D z).ofLp z.ofLp)
  H := fun t ↦ Matrix.fromBlocks (M.H t) 0 0 (1 : Matrix dz dz ℝ)
  R := fun t ↦ augmentedObsCov (M.R t) σ
  initLaw := M.initLaw

/-- The combined observation operator of `augmentedReducedOrderSSM M σ` coincides identically with
`augmentedObsOp (M.combinedObsOp t)`. -/
theorem augmentedReducedOrderSSM_combinedObsOp {dz du dy : Type*}
    [Fintype du] [DecidableEq du] [Fintype dz] [DecidableEq dz]
    (M : ReducedOrderSSM dz du dy) (σ : ℝ) (t : ℕ) (z : EuclideanSpace ℝ dz) :
    (augmentedReducedOrderSSM M σ).combinedObsOp t z = augmentedObsOp (M.combinedObsOp t) z := by
  ext idx
  have happly := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2)
    ((augmentedReducedOrderSSM M σ).H t) ((augmentedReducedOrderSSM M σ).D z)) idx
  rw [Matrix.toLin'_apply] at happly
  have happlyM := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (M.H t) (M.D z))
  cases idx with
  | inl i =>
    have hM := happlyM i
    rw [Matrix.toLin'_apply] at hM
    simp only [ReducedOrderSSM.combinedObsOp_apply, augmentedReducedOrderSSM] at happly ⊢
    rw [happly]
    simp [Matrix.fromBlocks_mulVec, hM]
  | inr j =>
    simp only [ReducedOrderSSM.combinedObsOp_apply, augmentedReducedOrderSSM] at happly ⊢
    rw [happly]
    simp [Matrix.fromBlocks_mulVec]

/-- Whenever $R_t \succ 0$ and $\sigma \ne 0$, the observation noise covariance of
`augmentedReducedOrderSSM M σ` is positive definite. -/
theorem posDef_augmentedReducedOrderSSM_R {dz du dy : Type*}
    [Finite dy] [Finite dz] [DecidableEq dz]
    {M : ReducedOrderSSM dz du dy} {t : ℕ} (hR : (M.R t).PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    ((augmentedReducedOrderSSM M σ).R t).PosDef :=
  posDef_augmentedObsCov hR hσ

/-- Single gradient-ascent parameter update $\theta^{k+1} = \theta^k + \eta \nabla_\theta
J(\theta^k)$ in Euclidean parameter space `EuclideanSpace ℝ dθ` (`\label{alg:ROAD-EnKF}`,
line 363). -/
noncomputable def roadEnkfGradientStep {dθ : Type*} [DecidableEq dθ]
    (J : EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ : EuclideanSpace ℝ dθ) : EuclideanSpace ℝ dθ :=
  θ + lr • WithLp.toLp 2 (fun j : dθ ↦ fderiv ℝ J θ (EuclideanSpace.single j 1))

lemma roadEnkfGradientStep_def {dθ : Type*} [DecidableEq dθ]
    (J : EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ : EuclideanSpace ℝ dθ) :
    roadEnkfGradientStep J lr θ =
      θ + lr • WithLp.toLp 2 (fun j : dθ ↦ fderiv ℝ J θ (EuclideanSpace.single j 1)) := rfl

/-- Multi-step SGD / gradient-ascent parameter trajectory $\{\theta^k\}_{k \ge 0}$ generated by
iterating `roadEnkfGradientStep` with step-indexed mini-batch objectives `J k`
(`\label{alg:ROAD-EnKF}`, lines 358–364). -/
noncomputable def roadEnkfTrainIterates {dθ : Type*} [DecidableEq dθ]
    (J : ℕ → EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ₀ : EuclideanSpace ℝ dθ) :
    ℕ → EuclideanSpace ℝ dθ
  | 0 => θ₀
  | k + 1 => roadEnkfGradientStep (J k) lr (roadEnkfTrainIterates J lr θ₀ k)

@[simp, grind =] lemma roadEnkfTrainIterates_zero {dθ : Type*} [DecidableEq dθ]
    (J : ℕ → EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ₀ : EuclideanSpace ℝ dθ) :
    roadEnkfTrainIterates J lr θ₀ 0 = θ₀ := rfl

@[simp, grind =] lemma roadEnkfTrainIterates_succ {dθ : Type*} [DecidableEq dθ]
    (J : ℕ → EuclideanSpace ℝ dθ → ℝ) (lr : ℝ) (θ₀ : EuclideanSpace ℝ dθ) (k : ℕ) :
    roadEnkfTrainIterates J lr θ₀ (k + 1) =
      roadEnkfGradientStep (J k) lr (roadEnkfTrainIterates J lr θ₀ k) := rfl

/-- Test-phase state reconstruction ensemble $u_t^n = \mathcal{D}_\gamma(z_t^n)$ obtained by
decoding filtered latent particles $z_{0:T}^{1:N}$ (`\label{alg:ROAD-EnKF}`, lines 366, 368). -/
def roadEnkfReconstructParticles {N : ℕ} {dz du : Type*}
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zFilt : ℕ → Fin N → EuclideanSpace ℝ dz) (t : ℕ) (n : Fin N) : EuclideanSpace ℝ du :=
  D (zFilt t n)

@[simp, grind =] lemma roadEnkfReconstructParticles_apply {N : ℕ} {dz du : Type*}
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zFilt : ℕ → Fin N → EuclideanSpace ℝ dz) (t : ℕ) (n : Fin N) :
    roadEnkfReconstructParticles D zFilt t n = D (zFilt t n) := rfl

/-- Open-loop latent forecast recursion $z_{T+s}^n = G_\alpha(z_{T+s-1}^n) + \zeta_{T+s}^n$
starting from the terminal filtered ensemble $z_T^{1:N}$ (`\label{alg:ROAD-EnKF}`, line 367). -/
def roadEnkfOpenLoopLatentForecast {N : ℕ} {dz : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T : ℕ) :
    ℕ → Fin N → EuclideanSpace ℝ dz
  | 0 => zT
  | s + 1 => enkfForecastStep G (roadEnkfOpenLoopLatentForecast G zT ζ T s) (ζ (T + s + 1))

@[simp, grind =] lemma roadEnkfOpenLoopLatentForecast_zero {N : ℕ} {dz : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T : ℕ) :
    roadEnkfOpenLoopLatentForecast G zT ζ T 0 = zT := rfl

@[simp, grind =] lemma roadEnkfOpenLoopLatentForecast_succ {N : ℕ} {dz : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T s : ℕ) :
    roadEnkfOpenLoopLatentForecast G zT ζ T (s + 1) =
      enkfForecastStep G (roadEnkfOpenLoopLatentForecast G zT ζ T s) (ζ (T + s + 1)) := rfl

/-- Decoded multi-step state forecast ensemble $u_{T+s}^n = \mathcal{D}_\gamma(z_{T+s}^n)$ for
lead time $s \ge 1$ (`\label{alg:ROAD-EnKF}`, line 368). -/
def roadEnkfForecastParticles {N : ℕ} {dz du : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T s : ℕ) :
    Fin N → EuclideanSpace ℝ du :=
  fun n ↦ D (roadEnkfOpenLoopLatentForecast G zT ζ T s n)

@[simp, grind =] lemma roadEnkfForecastParticles_apply {N : ℕ} {dz du : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du)
    (zT : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (T s : ℕ) (n : Fin N) :
    roadEnkfForecastParticles G D zT ζ T s n =
      D (roadEnkfOpenLoopLatentForecast G zT ζ T s n) := rfl

/-- Equally weighted empirical particle measure $\frac{1}{N} \sum_{n=1}^N \delta_{x^n}$ on a
measurable space `α`. -/
noncomputable def empiricalParticleMeasure {N : ℕ} {α : Type*} [MeasurableSpace α]
    (x : Fin N → α) : Measure α :=
  (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (x n)

lemma empiricalParticleMeasure_def {N : ℕ} {α : Type*} [MeasurableSpace α] (x : Fin N → α) :
    empiricalParticleMeasure x = (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (x n) := rfl

/-- **Probabilistic Pushforward of Empirical Particle Approximations (`ROAD-EnKF.tex`, Section 3.3,
line 350)**: pushing forward the empirical latent particle measure $\frac{1}{N}\sum_{n=1}^N
\delta_{z_t^n}$ through a measurable decoder $\mathcal{D}_\gamma$ yields the empirical state
particle measure $\frac{1}{N}\sum_{n=1}^N \delta_{\mathcal{D}_\gamma(z_t^n)}$ for both filtering
($0 \le t \le T$) and forecasting ($T + 1 \le t \le T + T_f$). -/
theorem map_empiricalParticleMeasure {N : ℕ} {dz du : Type*}
    [MeasurableSpace dz] [MeasurableSpace du]
    (z : Fin N → dz) {D : dz → du} (hD : Measurable D) :
    (empiricalParticleMeasure z).map D = empiricalParticleMeasure (fun n ↦ D (z n)) := by
  rw [empiricalParticleMeasure_def, empiricalParticleMeasure_def,
    Measure.map_smul (hf := hD.aemeasurable)]
  refine congrArg ((N : ℝ≥0∞)⁻¹ • ·) ?_
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn,
      Measure.map_add _ _ hD, ih]
    simp [hD]

/-- **Intended-Domain Non-Vacuity Witness for Differentiable ROAD-EnKF**: exhibits a concrete
smooth parameterized reduced-order SSM (`dz = 1`, `du = 2`, `dy = 2`, `N = 2`, `T = 2`, `σ = 2`)
whose unregularized and Tikhonov-regularized sequential EnKF
log-likelihood objectives are both globally Fréchet differentiable (`Differentiable ℝ`). -/
theorem exists_differentiable_roadEnkf_witness :
    ∃ (M : ℝ → ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2))
      (y : ℕ → EuclideanSpace ℝ (Fin 2))
      (z₀ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ζ : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (η : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ (fun θ : ℝ ↦ enkfLogLikelihood (M θ) y (z₀ θ) (ζ θ) (η θ) 2) ∧
      Differentiable ℝ (fun θ : ℝ ↦
        enkfLogLikelihood (augmentedReducedOrderSSM (M θ) 2)
          (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) (z₀ θ) (ζ θ)
          (fun t n ↦ (augmentedObsVec (η θ t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) 2) := by
  let M : ℝ → ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2) := fun θ ↦
    { G := fun z ↦ WithLp.toLp 2 ![θ * z.ofLp 0]
      S := 1
      D := fun z ↦ WithLp.toLp 2 ![z.ofLp 0, θ * (z.ofLp 0) ^ 2]
      H := fun _ ↦ 1
      R := fun _ ↦ 1
      initLaw := multivariateGaussian 0 1 }
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
  let z₀ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ n ↦
    WithLp.toLp 2 ![if n = 0 then (1 : ℝ) else -1]
  let ζ : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun θ _ n ↦
    WithLp.toLp 2 ![θ * (if n = 0 then (1 : ℝ) else 0)]
  let η : ℝ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
  have hG : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (M p.1).G p.2) := by
    intro p
    refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
    fin_cases i
    have hp1 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.1) p :=
      differentiableAt_fst
    have hp2 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.ofLp 0) p :=
      differentiableAt_euclideanSpace_coord (differentiableAt_snd (𝕜 := ℝ)) 0
    exact hp1.mul hp2
  have hObs : ∀ t, Differentiable ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (M p.1).combinedObsOp t p.2) := by
    intro t p
    refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
    have hp1 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.1) p :=
      differentiableAt_fst
    have hp2 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.ofLp 0) p :=
      differentiableAt_euclideanSpace_coord (differentiableAt_snd (𝕜 := ℝ)) 0
    have hcoord_eq : (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        ((M q.1).combinedObsOp t q.2).ofLp i) =
        fun q ↦ ((M q.1).D q.2).ofLp i := by
      funext q
      have h1 := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((M q.1).D q.2)) i
      rw [Matrix.toLin'_apply, Matrix.one_mulVec] at h1
      exact h1
    rw [hcoord_eq]
    fin_cases i
    · exact hp2
    · exact hp1.mul (hp2.pow 2)
  have hz₀ : ∀ n, Differentiable ℝ (fun θ : ℝ ↦ z₀ θ n) := fun _ ↦ differentiable_const _
  have hζ : ∀ t n, Differentiable ℝ (fun θ : ℝ ↦ ζ θ t n) := by
    intro t n θ
    refine differentiableAt_euclideanSpace_of_coord fun i ↦ ?_
    fin_cases i
    exact (differentiableAt_id (𝕜 := ℝ)).mul_const (if n = 0 then (1 : ℝ) else 0)
  have hη : ∀ t n, Differentiable ℝ (fun θ : ℝ ↦ η θ t n) := fun _ _ ↦ differentiable_const _
  have hR : ∀ t i j, Differentiable ℝ (fun θ : ℝ ↦ (M θ).R t i j) :=
    fun _ _ _ ↦ differentiable_const _
  have hR_pos : ∀ θ t, ((M θ).R t).PosDef := fun _ _ ↦ Matrix.PosDef.one
  have hObs_aug : ∀ t, Differentiable ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (augmentedReducedOrderSSM (M p.1) 2).combinedObsOp t p.2) := by
    intro t p
    refine differentiableAt_euclideanSpace_of_coord fun idx ↦ ?_
    simp_rw [augmentedReducedOrderSSM_combinedObsOp]
    rcases idx with i | j
    · exact differentiableAt_euclideanSpace_coord (hObs t p) i
    · exact differentiableAt_euclideanSpace_coord (differentiableAt_snd (𝕜 := ℝ)) j
  have hη_aug : ∀ t n, Differentiable ℝ
      (fun θ : ℝ ↦ (augmentedObsVec (η θ t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))) :=
    fun _ _ ↦ differentiable_const (augmentedObsVec (dz := Fin 1) (0 : EuclideanSpace ℝ (Fin 2)))
  have hR_aug : ∀ t i j, Differentiable ℝ
      (fun θ : ℝ ↦ (augmentedReducedOrderSSM (M θ) 2).R t i j) :=
    fun _ i j ↦ differentiable_const (augmentedObsCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 i j)
  have hR_aug_pos : ∀ θ t, ((augmentedReducedOrderSSM (M θ) 2).R t).PosDef :=
    fun θ t ↦ posDef_augmentedReducedOrderSSM_R (hR_pos θ t) (by norm_num)
  exact ⟨M, y, z₀, ζ, η,
    differentiable_enkfLogLikelihood (by decide) M y z₀ ζ η hG hObs hz₀ hζ hη hR hR_pos 2,
    differentiable_enkfLogLikelihood (by decide)
      (fun θ ↦ augmentedReducedOrderSSM (M θ) 2)
      (fun t ↦ (augmentedObsVec (y t) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)))
      z₀ ζ
      (fun θ t n ↦ (augmentedObsVec (η θ t n) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)))
      hG hObs_aug hz₀ hζ hη_aug hR_aug hR_aug_pos 2⟩

end RoadEnkfAlgorithm

end Papers.arxiv_2301_11961
