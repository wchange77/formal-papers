module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian
   Processes with Low-Dimensional Interacting Structures", arXiv:2311.00902 (v1),
   https://arxiv.org/abs/2311.00902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2311_00902.EmpiricalSpace
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gaussian Process Priors, Marginal Likelihood, and Hyperparameter Derivatives

This module formalizes the centered independent Gaussian-process priors on the radial energy and
alignment interaction kernels, the two-snapshot joint Gaussian prior distribution and block
covariance formula, the noisy trajectory marginal Gaussian law and negative log marginal
likelihood, the exact partial derivatives of the log marginal likelihood with respect to the drift,
kernel, and noise hyperparameters, the preconditioned log-determinant decomposition, and the
closed-form predictive posterior mean and variance functionals for `arXiv:2311.00902v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00902.IndepCenteredGPPrior`,
  `Papers.arxiv_2311_00902.exists_indepCenteredGPPrior`: independent centered Gaussian-process
  prior predicate on $[0, R]$ and canonical product-space realization.
* `Papers.arxiv_2311_00902.hasLaw_multivariateGaussian_of_hasGaussianLaw`,
  `Papers.arxiv_2311_00902.IndepCenteredGPPrior.hasGaussianLaw_linear`: finite-dimensional
  Gaussian-vector law identification and joint linear image Gaussianity.
* `Papers.arxiv_2311_00902.twoSnapForceCov`,
  `Papers.arxiv_2311_00902.cov_interactionForceIcc_apply`,
  `Papers.arxiv_2311_00902.hasLaw_twoSnap_secondOrder`: two-snapshot interaction-force covariance
  blocks and joint Gaussian prior law.
* `Papers.arxiv_2311_00902.noisyForceCovMatrix`,
  `Papers.arxiv_2311_00902.mvnNegLogLik_noisyTraj_eq`,
  `Papers.arxiv_2311_00902.hasLaw_noisyTraj_secondOrder`,
  `Papers.arxiv_2311_00902.neg_log_pdf_noisyTraj_eq`: noisy trajectory marginal Gaussian law and
  negative log marginal likelihood via `ProbabilityTheory.mvnNegLogLik`.
* `Papers.arxiv_2311_00902.likelihoodGamma`,
  `Papers.arxiv_2311_00902.hasDerivAt_logMarginalLikelihood_alpha`,
  `Papers.arxiv_2311_00902.hasDerivAt_logMarginalLikelihood_theta`,
  `Papers.arxiv_2311_00902.hasDerivAt_logMarginalLikelihood_sigma`,
  `Papers.arxiv_2311_00902.log_det_noisyForceCovMatrix_preconditioned`: hyperparameter partial
  derivatives and
  preconditioned log-determinant identity (`ms.tex:879`).
* `Papers.arxiv_2311_00902.posteriorMeanE`, `Papers.arxiv_2311_00902.posteriorMeanA`,
  `Papers.arxiv_2311_00902.posteriorVarE`, `Papers.arxiv_2311_00902.posteriorVarA`: closed-form
  predictive posterior mean and variance.

## Source correspondence

* `ms.tex:634–676`, `ms.tex:777–783`, and `ms.tex:879`.
* `\label{lemma:prior}` (`ms.tex:1809–1832`), `\label{prop: liklihood}`
  (`ms.tex:1899–1921`), and `\label{prop: derivs}`
  (`ms.tex:1924–1937`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00902

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Operator ENNReal Topology

/-! ### Centered independent Gaussian-process priors and Gaussian-vector helpers -/

/-- Centered independent Gaussian-process prior specification (`ms.tex:634–640`) for the radial
energy and alignment interaction kernels $\phi^E \sim \mathcal{GP}(0, K^E)$ and
$\phi^A \sim \mathcal{GP}(0, K^A)$ on $[0, R]$. -/
def IndepCenteredGPPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : ℝ)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    ProbabilityTheory.IsGaussianProcess φE P ∧
    ProbabilityTheory.IsGaussianProcess φA P ∧
    (∀ r, Measurable (φE r)) ∧
    (∀ r, Measurable (φA r)) ∧
    ProbabilityTheory.IndepFun (fun ω r ↦ φE r ω) (fun ω r ↦ φA r ω) P ∧
    (∀ r, ∫ ω, φE r ω ∂P = 0) ∧
    (∀ r, ∫ ω, φA r ω ∂P = 0) ∧
    (∀ r r', ProbabilityTheory.covariance (φE r) (φE r') P = KE r r') ∧
    (∀ r r', ProbabilityTheory.covariance (φA r) (φA r') P = KA r r')

theorem indepCenteredGPPrior_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : ℝ)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ) :
    IndepCenteredGPPrior P R KE KA φE φA =
      (IsProbabilityMeasure P ∧
        ProbabilityTheory.IsGaussianProcess φE P ∧
        ProbabilityTheory.IsGaussianProcess φA P ∧
        (∀ r, Measurable (φE r)) ∧
        (∀ r, Measurable (φA r)) ∧
        ProbabilityTheory.IndepFun (fun ω r ↦ φE r ω) (fun ω r ↦ φA r ω) P ∧
        (∀ r, ∫ ω, φE r ω ∂P = 0) ∧
        (∀ r, ∫ ω, φA r ω ∂P = 0) ∧
        (∀ r r', ProbabilityTheory.covariance (φE r) (φE r') P = KE r r') ∧
        (∀ r r', ProbabilityTheory.covariance (φA r) (φA r') P = KA r r')) := by rfl

@[simp]
theorem indepCenteredGPPrior_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : ℝ}
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} :
    IndepCenteredGPPrior P R KE KA φE φA ↔
      IsProbabilityMeasure P ∧
        ProbabilityTheory.IsGaussianProcess φE P ∧
        ProbabilityTheory.IsGaussianProcess φA P ∧
        (∀ r, Measurable (φE r)) ∧
        (∀ r, Measurable (φA r)) ∧
        ProbabilityTheory.IndepFun (fun ω r ↦ φE r ω) (fun ω r ↦ φA r ω) P ∧
        (∀ r, ∫ ω, φE r ω ∂P = 0) ∧
        (∀ r, ∫ ω, φA r ω ∂P = 0) ∧
        (∀ r r', ProbabilityTheory.covariance (φE r) (φE r') P = KE r r') ∧
        (∀ r r', ProbabilityTheory.covariance (φA r) (φA r') P = KA r r') := by rfl

theorem IndepCenteredGPPrior.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA) :
    IsProbabilityMeasure P := hGP.1

theorem IndepCenteredGPPrior.memLp_phiE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (r : Set.Icc (0 : ℝ) R) : MemLp (φE r) 2 P :=
  (hGP.2.1.hasGaussianLaw_eval r).memLp_two

theorem IndepCenteredGPPrior.memLp_phiA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (r : Set.Icc (0 : ℝ) R) : MemLp (φA r) 2 P :=
  (hGP.2.2.1.hasGaussianLaw_eval r).memLp_two

theorem IndepCenteredGPPrior.integrable_phiE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (r : Set.Icc (0 : ℝ) R) : Integrable (φE r) P :=
  (hGP.2.1.hasGaussianLaw_eval r).integrable

theorem IndepCenteredGPPrior.integrable_phiA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (r : Set.Icc (0 : ℝ) R) : Integrable (φA r) P :=
  (hGP.2.2.1.hasGaussianLaw_eval r).integrable

theorem IndepCenteredGPPrior.cov_phiE_phiA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (r r' : Set.Icc (0 : ℝ) R) : cov[φE r, φA r'; P] = 0 :=
  (hGP.2.2.2.2.2.1.comp (measurable_pi_apply r) (measurable_pi_apply r')).covariance_eq_zero
    (hGP.memLp_phiE r) (hGP.memLp_phiA r')

theorem IndepCenteredGPPrior.isMeanCovGaussianProcessE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA) :
    ProbabilityTheory.IsMeanCovGaussianProcess φE 0 KE P :=
  ProbabilityTheory.isMeanCovGaussianProcess_iff.mpr
    ⟨hGP.2.1, hGP.2.2.2.2.2.2.1, hGP.2.2.2.2.2.2.2.2.1⟩

theorem IndepCenteredGPPrior.isMeanCovGaussianProcessA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ} (hGP : IndepCenteredGPPrior P R KE KA φE φA) :
    ProbabilityTheory.IsMeanCovGaussianProcess φA 0 KA P :=
  ProbabilityTheory.isMeanCovGaussianProcess_iff.mpr
    ⟨hGP.2.2.1, hGP.2.2.2.2.2.2.2.1, hGP.2.2.2.2.2.2.2.2.2⟩

/-- Canonical realization of two independent centered Gaussian processes on $[0, R]$ for any
positive-semidefinite covariance kernels $K^E, K^A$ (`ms.tex:634–640`). -/
theorem exists_indepCenteredGPPrior {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ),
      IndepCenteredGPPrior P R KE KA φE φA := by
  let T := Set.Icc (0 : ℝ) R
  have hCovE : ProbabilityTheory.IsCovarianceKernel KE :=
    ProbabilityTheory.isCovarianceKernel_iff.mpr fun I ↦ hKE.submatrix Subtype.val
  have hCovA : ProbabilityTheory.IsCovarianceKernel KA :=
    ProbabilityTheory.isCovarianceKernel_iff.mpr fun I ↦ hKA.submatrix Subtype.val
  let μE : Measure (T → ℝ) := ProbabilityTheory.gaussianProcessLaw 0 KE hCovE
  let μA : Measure (T → ℝ) := ProbabilityTheory.gaussianProcessLaw 0 KA hCovA
  let Ω := (T → ℝ) × (T → ℝ)
  let r₀ : T := ⟨0, Set.left_mem_Icc.mpr hR⟩
  have hNontriv : Nontrivial Ω :=
    ⟨((fun _ ↦ 0), (fun _ ↦ 0)), ((fun _ ↦ 1), (fun _ ↦ 0)), fun h ↦ by
      have h1 := congr_fun (congr_arg Prod.fst h) r₀
      norm_num at h1⟩
  let P : Measure Ω := μE.prod μA
  have hLawFst : HasLaw (Prod.fst : Ω → T → ℝ) μE P := measurePreserving_fst.hasLaw
  have hLawSnd : HasLaw (Prod.snd : Ω → T → ℝ) μA P := measurePreserving_snd.hasLaw
  refine ⟨Ω, hNontriv, inferInstance, P, (fun r ω ↦ ω.1 r), (fun r ω ↦ ω.2 r), ?_⟩
  rw [indepCenteredGPPrior_iff]
  refine ⟨inferInstance, ⟨fun I ↦
      ((hasLaw_restrict_gaussianProcessLaw 0 KE hCovE I).comp hLawFst).hasGaussianLaw⟩,
    ⟨fun I ↦ ((hasLaw_restrict_gaussianProcessLaw 0 KA hCovA I).comp hLawSnd).hasGaussianLaw⟩,
    fun r ↦ (measurable_pi_apply r).comp measurable_fst,
    fun r ↦ (measurable_pi_apply r).comp measurable_snd,
    (indepFun_iff_hasLaw_prodMk_prod hLawFst hLawSnd).mpr HasLaw.id, ?_, ?_, ?_, ?_⟩
  · intro r
    have hEv := (hasLaw_eval_gaussianProcessLaw 0 KE hCovE r).fun_comp hLawFst
    rw [hEv.integral_eq, integral_id_gaussianReal, Pi.zero_apply]
  · intro r
    have hEv := (hasLaw_eval_gaussianProcessLaw 0 KA hCovA r).fun_comp hLawSnd
    rw [hEv.integral_eq, integral_id_gaussianReal, Pi.zero_apply]
  · intro r r'
    rw [hLawFst.covariance_fun_comp (measurable_pi_apply r).aemeasurable
      (measurable_pi_apply r').aemeasurable]
    exact covariance_eval_gaussianProcessLaw 0 KE hCovE r r'
  · intro r r'
    rw [hLawSnd.covariance_fun_comp (measurable_pi_apply r).aemeasurable
      (measurable_pi_apply r').aemeasurable]
    exact covariance_eval_gaussianProcessLaw 0 KA hCovA r r'

/-- Any `HasGaussianLaw` vector in `EuclideanSpace ℝ ι` with componentwise mean `μ` and
componentwise covariance `S` has positive-semidefinite `S` and law `multivariateGaussian μ S`. -/
theorem hasLaw_multivariateGaussian_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasGaussianLaw X P)
    (hμ : ∀ i, ∫ ω, X ω i ∂P = μ i)
    (hS : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = S i j) :
    S.PosSemidef ∧ HasLaw X (multivariateGaussian μ S) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _ : IsGaussian (P.map X) := hX.isGaussian_map
  have hLawMap : HasLaw X (P.map X) P := hasLaw_map hX.aemeasurable
  have hCovEq : TauCeti.covMatrix (P.map X) = S := by
    ext i j
    rw [TauCeti.covMatrix_apply]
    have hproj : ∀ k : ι, Measurable (fun z : EuclideanSpace ℝ ι ↦ z k) := fun k ↦ by fun_prop
    rw [← hLawMap.covariance_fun_comp (hproj i).aemeasurable (hproj j).aemeasurable]
    exact hS i j
  have hMem : MemLp id 2 (P.map X) := IsGaussian.memLp_two_id
  have hPSD : S.PosSemidef := hCovEq ▸ TauCeti.posSemidef_covMatrix (P.map X) hMem
  refine ⟨hPSD, hX.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · ext i
    rw [integral_id_multivariateGaussian']
    have hProjInt : ∫ z, z i ∂P.map X = (∫ z, z ∂P.map X) i := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (IsGaussian.integrable_id (μ := P.map X))
    change (∫ z, z ∂P.map X) i = μ i
    rw [← hProjInt, integral_map hX.aemeasurable (by fun_prop)]
    exact hμ i
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map X) hMem x y, hCovEq,
      covarianceBilin_multivariateGaussian hPSD x y]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Continuous linear images of finite coordinate restrictions of `(φE, φA)` under an
`IndepCenteredGPPrior` are Gaussian (`ms.tex:1840–1848`). -/
theorem IndepCenteredGPPrior.hasGaussianLaw_linear {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {R : ℝ} {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (I J : Finset (Set.Icc (0 : ℝ) R))
    (L : ((I → ℝ) × (J → ℝ)) →L[ℝ] E) :
    HasGaussianLaw (fun ω ↦ L (I.restrict (φE · ω), J.restrict (φA · ω))) P := by
  have hE : HasGaussianLaw (fun ω ↦ I.restrict (φE · ω)) P := hGP.2.1.hasGaussianLaw I
  have hA : HasGaussianLaw (fun ω ↦ J.restrict (φA · ω)) P := hGP.2.2.1.hasGaussianLaw J
  have hInd : IndepFun (fun ω ↦ I.restrict (φE · ω)) (fun ω ↦ J.restrict (φA · ω)) P :=
    hGP.2.2.2.2.2.1.comp (Finset.measurable_restrict I) (Finset.measurable_restrict J)
  exact (hInd.hasGaussianLaw hE hA).map_fun L

/-- Deterministic translation preserves `HasGaussianLaw`. -/
theorem hasGaussianLaw_const_add {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {X : Ω → E} (c : E) (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω ↦ c + X ω) P where
  aemeasurable := (measurable_const_add c).comp_aemeasurable hX.aemeasurable
  isGaussian_map := by
    have _ : IsGaussian (P.map X) := hX.isGaussian_map
    change IsGaussian (P.map ((fun x ↦ c + x) ∘ X))
    rw [(AEMeasurable.map_map_of_aemeasurable (measurable_const_add c).aemeasurable
      hX.aemeasurable).symm]
    infer_instance

/-! ### Two-snapshot interaction-force covariance and joint Gaussian prior law -/

/-- Stacked two-snapshot interaction-force covariance matrix
$K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbf{Y}, \mathbf{Y}')$ on `SnapIdx N d ⊕ SnapIdx N d`
(`\label{lemma:prior}`, `ms.tex:1815–1830`). -/
noncomputable def twoSnapForceCov {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) :
    Matrix (SnapIdx N d ⊕ SnapIdx N d) (SnapIdx N d ⊕ SnapIdx N d) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y Y p.1 q.1 p.2 q.2)
    (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y Y' p.1 q.1 p.2 q.2)
    (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y' Y p.1 q.1 p.2 q.2)
    (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y' Y' p.1 q.1 p.2 q.2)

theorem twoSnapForceCov_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) :
    twoSnapForceCov R hR KE KA Y Y' =
      Matrix.fromBlocks
        (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y Y p.1 q.1 p.2 q.2)
        (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y Y' p.1 q.1 p.2 q.2)
        (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y' Y p.1 q.1 p.2 q.2)
        (Matrix.of fun p q ↦ snapForceCovBlock R hR KE KA Y' Y' p.1 q.1 p.2 q.2) := by rfl

@[simp]
theorem twoSnapForceCov_inl_inl {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (p q : SnapIdx N d) :
    twoSnapForceCov R hR KE KA Y Y' (Sum.inl p) (Sum.inl q) =
      snapForceCovBlock R hR KE KA Y Y p.1 q.1 p.2 q.2 := by rfl

@[simp]
theorem twoSnapForceCov_inl_inr {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (p q : SnapIdx N d) :
    twoSnapForceCov R hR KE KA Y Y' (Sum.inl p) (Sum.inr q) =
      snapForceCovBlock R hR KE KA Y Y' p.1 q.1 p.2 q.2 := by rfl

@[simp]
theorem twoSnapForceCov_inr_inl {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (p q : SnapIdx N d) :
    twoSnapForceCov R hR KE KA Y Y' (Sum.inr p) (Sum.inl q) =
      snapForceCovBlock R hR KE KA Y' Y p.1 q.1 p.2 q.2 := by rfl

@[simp]
theorem twoSnapForceCov_inr_inr {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (p q : SnapIdx N d) :
    twoSnapForceCov R hR KE KA Y Y' (Sum.inr p) (Sum.inr q) =
      snapForceCovBlock R hR KE KA Y' Y' p.1 q.1 p.2 q.2 := by rfl

private theorem memLp_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem interactionForceIcc_coord_eq {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) (i : Fin N) (a : Fin d) :
    interactionForceIcc R hR φE φA Y i a = (N : ℝ)⁻¹ * ∑ k : Fin N,
      (φE (pairDistIcc R hR Y.1 i k) * (Y.1 k a - Y.1 i a) +
        φA (pairDistIcc R hR Y.1 i k) * (Y.2 k a - Y.2 i a)) := by
  simp [interactionForceIcc_apply]

private theorem integral_interactionForceIcc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : StateConfig d N) (i : Fin N) (a : Fin d) :
    (∫ ω, interactionForceIcc R hR (φE · ω) (φA · ω) Y i a ∂P) = 0 := by
  simp_rw [interactionForceIcc_coord_eq]
  have hSumInt : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ φE (pairDistIcc R hR Y.1 i k) ω * (Y.1 k a - Y.1 i a) +
        φA (pairDistIcc R hR Y.1 i k) ω * (Y.2 k a - Y.2 i a)) P := fun k _ ↦
    ((hGP.integrable_phiE _).mul_const _).add ((hGP.integrable_phiA _).mul_const _)
  rw [integral_const_mul, integral_finsetSum Finset.univ hSumInt]
  simp only [mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hIntE : Integrable (fun ω ↦ φE (pairDistIcc R hR Y.1 i k) ω * (Y.1 k a - Y.1 i a)) P :=
    (hGP.integrable_phiE _).mul_const _
  have hIntA : Integrable (fun ω ↦ φA (pairDistIcc R hR Y.1 i k) ω * (Y.2 k a - Y.2 i a)) P :=
    (hGP.integrable_phiA _).mul_const _
  rw [integral_add hIntE hIntA, integral_mul_const, integral_mul_const,
    hGP.2.2.2.2.2.2.1, hGP.2.2.2.2.2.2.2.1]
  ring

private theorem memLp_interactionForceIcc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : StateConfig d N) (i : Fin N) (a : Fin d) :
    MemLp (fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) Y i a) 2 P := by
  simp_rw [interactionForceIcc_coord_eq]
  exact MemLp.const_mul (memLp_finsetSum Finset.univ fun k _ ↦
    ((hGP.memLp_phiE _).mul_const _).add ((hGP.memLp_phiA _).mul_const _)) _

/-- Exact componentwise covariance of the interaction force field under `IndepCenteredGPPrior`
(`\label{lemma:prior}`, `ms.tex:1829–1830`). -/
theorem cov_interactionForceIcc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y Y' : StateConfig d N) (i j : Fin N) (a b : Fin d) :
    cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) Y i a,
        fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) Y' j b; P] =
      snapForceCovBlock R hR KE KA Y Y' i j a b := by
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  simp_rw [interactionForceIcc_coord_eq]
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have hTermX : ∀ k : Fin N, MemLp (fun ω ↦
      φE (pairDistIcc R hR Y.1 i k) ω * (Y.1 k a - Y.1 i a) +
        φA (pairDistIcc R hR Y.1 i k) ω * (Y.2 k a - Y.2 i a)) 2 P := fun k ↦
    ((hGP.memLp_phiE _).mul_const _).add ((hGP.memLp_phiA _).mul_const _)
  have hTermY : ∀ k' : Fin N, MemLp (fun ω ↦
      φE (pairDistIcc R hR Y'.1 j k') ω * (Y'.1 k' b - Y'.1 j b) +
        φA (pairDistIcc R hR Y'.1 j k') ω * (Y'.2 k' b - Y'.2 j b)) 2 P := fun k' ↦
    ((hGP.memLp_phiE _).mul_const _).add ((hGP.memLp_phiA _).mul_const _)
  rw [covariance_fun_sum_fun_sum hTermX hTermY, snapForceCovBlock_apply, ← mul_assoc, ← mul_inv,
    ← sq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  let r₁ := pairDistIcc R hR Y.1 i k
  let r₂ := pairDistIcc R hR Y'.1 j k'
  have hE₁ : MemLp (fun ω ↦ φE r₁ ω * (Y.1 k a - Y.1 i a)) 2 P := (hGP.memLp_phiE r₁).mul_const _
  have hA₁ : MemLp (fun ω ↦ φA r₁ ω * (Y.2 k a - Y.2 i a)) 2 P := (hGP.memLp_phiA r₁).mul_const _
  have hE₂ : MemLp (fun ω ↦ φE r₂ ω * (Y'.1 k' b - Y'.1 j b)) 2 P :=
    (hGP.memLp_phiE r₂).mul_const _
  have hA₂ : MemLp (fun ω ↦ φA r₂ ω * (Y'.2 k' b - Y'.2 j b)) 2 P :=
    (hGP.memLp_phiA r₂).mul_const _
  change cov[(fun ω ↦ φE r₁ ω * (Y.1 k a - Y.1 i a)) + (fun ω ↦ φA r₁ ω * (Y.2 k a - Y.2 i a)),
      (fun ω ↦ φE r₂ ω * (Y'.1 k' b - Y'.1 j b)) + (fun ω ↦ φA r₂ ω * (Y'.2 k' b - Y'.2 j b)); P] =
    _
  rw [covariance_add_left hE₁ hA₁ (hE₂.add hA₂), covariance_add_right hE₁ hE₂ hA₂,
    covariance_add_right hA₁ hE₂ hA₂]
  simp only [covariance_mul_const_left, covariance_mul_const_right]
  have hAE : cov[φA r₁, φE r₂; P] = 0 := by
    rw [covariance_comm]; exact hGP.cov_phiE_phiA r₂ r₁
  rw [hGP.2.2.2.2.2.2.2.2.1 r₁ r₂, hGP.2.2.2.2.2.2.2.2.2 r₁ r₂, hGP.cov_phiE_phiA r₁ r₂, hAE]
  ring

private theorem exists_linear_restrict_interactionForceIcc {α : Type*} [Finite α]
    {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (Y : α → StateConfig d N) :
    ∃ (I : Finset (Set.Icc (0 : ℝ) R))
      (L : ((I → ℝ) × (I → ℝ)) →L[ℝ] EuclideanSpace ℝ (α × SnapIdx N d)),
      ∀ (φE φA : Set.Icc (0 : ℝ) R → ℝ),
        L (I.restrict φE, I.restrict φA) =
          WithLp.toLp 2 fun q : α × SnapIdx N d ↦
            interactionForceIcc R hR φE φA (Y q.1) q.2.1 q.2.2 := by
  classical
  let _ := Fintype.ofFinite α
  let I : Finset (Set.Icc (0 : ℝ) R) :=
    Finset.univ.image fun p : α × Fin N × Fin N ↦ pairDistIcc R hR (Y p.1).1 p.2.1 p.2.2
  have hMem : ∀ (s : α) (i k : Fin N), pairDistIcc R hR (Y s).1 i k ∈ I := fun s i k ↦
    Finset.mem_image.mpr ⟨(s, i, k), Finset.mem_univ _, rfl⟩
  let Llin : ((I → ℝ) × (I → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (α × SnapIdx N d) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun q : α × SnapIdx N d ↦
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (u.1 ⟨pairDistIcc R hR (Y q.1).1 q.2.1 k, hMem q.1 q.2.1 k⟩ *
              ((Y q.1).1 k q.2.2 - (Y q.1).1 q.2.1 q.2.2) +
            u.2 ⟨pairDistIcc R hR (Y q.1).1 q.2.1 k, hMem q.1 q.2.1 k⟩ *
              ((Y q.1).2 k q.2.2 - (Y q.1).2 q.2.1 q.2.2))
      map_add' := fun u v ↦ by
        ext q
        simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
      map_smul' := fun c u ↦ by
        ext q
        simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  refine ⟨I, Llin.toContinuousLinearMap, fun φE φA ↦ ?_⟩
  ext ⟨s, i, a⟩
  simp [Llin, interactionForceIcc_apply]

/-- Two-snapshot joint Gaussian prior distribution (`\label{lemma:prior}`,
`ms.tex:1809–1832`): for any phase-space snapshots $\mathbf{Y}, \mathbf{Y}'$, the stacked
observation vector $(\mathbf{m}\mathbf{Z}, \mathbf{m}\mathbf{Z}')$ follows
$\mathcal{N}((F_{\boldsymbol{\alpha}}(\mathbf{Y}), F_{\boldsymbol{\alpha}}(\mathbf{Y}')),
K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbf{Y}, \mathbf{Y}'))$. -/
theorem hasLaw_twoSnap_secondOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N) (Y Y' : StateConfig d N) (mMass : ℝ)
    {Z Z' : Ω → PosConfig d N}
    (hZ : ∀ ω, mMass • Z ω = secondOrderRHS Fα R hR (φE · ω) (φA · ω) Y)
    (hZ' : ∀ ω, mMass • Z' ω = secondOrderRHS Fα R hR (φE · ω) (φA · ω) Y') :
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := SnapIdx N d) (κ := SnapIdx N d)).symm
        (vecSnap (mMass • Z ω), vecSnap (mMass • Z' ω)))
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd (ι := SnapIdx N d) (κ := SnapIdx N d)).symm
          (vecSnap (Fα Y), vecSnap (Fα Y')))
        (twoSnapForceCov R hR KE KA Y Y')) P := by
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  let Yfam : Bool → StateConfig d N := fun b ↦ if b then Y' else Y
  obtain ⟨I, L, hL⟩ := exists_linear_restrict_interactionForceIcc R hR Yfam
  let M_reidxLin : EuclideanSpace ℝ (Bool × SnapIdx N d) →ₗ[ℝ]
      EuclideanSpace ℝ (SnapIdx N d ⊕ SnapIdx N d) :=
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim (fun p ↦ v (false, p)) (fun p ↦ v (true, p)))
      map_add' := fun u v ↦ by ext (_ | _) <;> rfl
      map_smul' := fun c u ↦ by ext (_ | _) <;> rfl }
  have hF_gauss : HasGaussianLaw
      (fun ω ↦ M_reidxLin.toContinuousLinearMap (L (I.restrict (φE · ω), I.restrict (φA · ω)))) P :=
    (hGP.hasGaussianLaw_linear I I L).map_fun M_reidxLin.toContinuousLinearMap
  let μ := (EuclideanSpace.sumEquivProd (ι := SnapIdx N d) (κ := SnapIdx N d)).symm
    (vecSnap (Fα Y), vecSnap (Fα Y'))
  let X_obs := fun ω ↦ (EuclideanSpace.sumEquivProd (ι := SnapIdx N d) (κ := SnapIdx N d)).symm
    (vecSnap (mMass • Z ω), vecSnap (mMass • Z' ω))
  have hCoordInl : ∀ p : SnapIdx N d, (fun ω ↦ X_obs ω (Sum.inl p)) =
      fun ω ↦ Fα Y p.1 p.2 + interactionForceIcc R hR (φE · ω) (φA · ω) Y p.1 p.2 := by
    rintro ⟨i, a⟩
    funext ω
    simpa [X_obs, vecSnap_apply, secondOrderRHS_apply] using
      congr_arg (fun v : PosConfig d N ↦ v i a) (hZ ω)
  have hCoordInr : ∀ p : SnapIdx N d, (fun ω ↦ X_obs ω (Sum.inr p)) =
      fun ω ↦ Fα Y' p.1 p.2 + interactionForceIcc R hR (φE · ω) (φA · ω) Y' p.1 p.2 := by
    rintro ⟨i, a⟩
    funext ω
    simpa [X_obs, vecSnap_apply, secondOrderRHS_apply] using
      congr_arg (fun v : PosConfig d N ↦ v i a) (hZ' ω)
  have hX_eq : X_obs = fun ω ↦ μ +
      M_reidxLin.toContinuousLinearMap (L (I.restrict (φE · ω), I.restrict (φA · ω))) := by
    funext ω
    ext (⟨i, a⟩ | ⟨i, a⟩)
    · have h1 := congr_arg (fun v : PosConfig d N ↦ v i a) (hZ ω)
      have h2 := congr_arg (fun v : EuclideanSpace ℝ (Bool × SnapIdx N d) ↦ v (false, (i, a)))
        (hL (φE · ω) (φA · ω))
      simp only [Yfam] at h2
      simpa [X_obs, μ, M_reidxLin, secondOrderRHS_apply, vecSnap_apply, h2] using h1
    · have h1 := congr_arg (fun v : PosConfig d N ↦ v i a) (hZ' ω)
      have h2 := congr_arg (fun v : EuclideanSpace ℝ (Bool × SnapIdx N d) ↦ v (true, (i, a)))
        (hL (φE · ω) (φA · ω))
      simp only [Yfam] at h2
      simpa [X_obs, μ, M_reidxLin, secondOrderRHS_apply, vecSnap_apply, h2] using h1
  have hX_gauss : HasGaussianLaw X_obs P := hX_eq ▸ hasGaussianLaw_const_add μ hF_gauss
  refine (hasLaw_multivariateGaussian_of_hasGaussianLaw hX_gauss ?_ ?_).2
  · rintro (⟨i, a⟩ | ⟨i, a⟩)
    · rw [hCoordInl (i, a), integral_add (integrable_const _)
        ((memLp_interactionForceIcc_apply hR hGP Y i a).integrable one_le_two),
        integral_const, integral_interactionForceIcc_apply hR hGP Y i a]
      simp [vecSnap_apply]
    · rw [hCoordInr (i, a), integral_add (integrable_const _)
        ((memLp_interactionForceIcc_apply hR hGP Y' i a).integrable one_le_two),
        integral_const, integral_interactionForceIcc_apply hR hGP Y' i a]
      simp [vecSnap_apply]
  · rintro (p | p) (q | q)
    · rw [hCoordInl p, hCoordInl q, covariance_const_add_left
        ((memLp_interactionForceIcc_apply hR hGP Y p.1 p.2).integrable one_le_two),
        covariance_const_add_right
        ((memLp_interactionForceIcc_apply hR hGP Y q.1 q.2).integrable one_le_two),
        cov_interactionForceIcc_apply hR hGP, twoSnapForceCov_inl_inl]
    · rw [hCoordInl p, hCoordInr q, covariance_const_add_left
        ((memLp_interactionForceIcc_apply hR hGP Y p.1 p.2).integrable one_le_two),
        covariance_const_add_right
        ((memLp_interactionForceIcc_apply hR hGP Y' q.1 q.2).integrable one_le_two),
        cov_interactionForceIcc_apply hR hGP, twoSnapForceCov_inl_inr]
    · rw [hCoordInr p, hCoordInl q, covariance_const_add_left
        ((memLp_interactionForceIcc_apply hR hGP Y' p.1 p.2).integrable one_le_two),
        covariance_const_add_right
        ((memLp_interactionForceIcc_apply hR hGP Y q.1 q.2).integrable one_le_two),
        cov_interactionForceIcc_apply hR hGP, twoSnapForceCov_inr_inl]
    · rw [hCoordInr p, hCoordInr q, covariance_const_add_left
        ((memLp_interactionForceIcc_apply hR hGP Y' p.1 p.2).integrable one_le_two),
        covariance_const_add_right
        ((memLp_interactionForceIcc_apply hR hGP Y' q.1 q.2).integrable one_le_two),
        cov_interactionForceIcc_apply hR hGP, twoSnapForceCov_inr_inr]

/-- Trajectory-indexed version of `\label{lemma:prior}` (`\label{eqZdist2}`, `ms.tex:1813–1824`)
along a trajectory $t \mapsto \mathbf{Y}(t)$ for any $t, t' \in [0, T]$. -/
theorem hasLaw_twoSnap_secondOrder_traj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} {R T : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N) (Ytraj : ℝ → StateConfig d N) (mMass : ℝ)
    {Ztraj : ℝ → Ω → PosConfig d N}
    (hZtraj : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ ω,
      mMass • Ztraj s ω = secondOrderRHS Fα R hR (φE · ω) (φA · ω) (Ytraj s))
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (ht' : t' ∈ Set.Icc (0 : ℝ) T) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := SnapIdx N d) (κ := SnapIdx N d)).symm
        (vecSnap (mMass • Ztraj t ω), vecSnap (mMass • Ztraj t' ω)))
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd (ι := SnapIdx N d) (κ := SnapIdx N d)).symm
          (vecSnap (Fα (Ytraj t)), vecSnap (Fα (Ytraj t'))))
        (twoSnapForceCov R hR KE KA (Ytraj t) (Ytraj t'))) P :=
  hasLaw_twoSnap_secondOrder hR hGP Fα (Ytraj t) (Ytraj t') mMass (hZtraj t ht) (hZtraj t' ht')

/-! ### Noisy trajectory marginal Gaussian law and negative log marginal likelihood -/

/-- Noisy trajectory force covariance matrix
$K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M) + \sigma^2 I_{dNML}$
(`ms.tex:666`). -/
noncomputable def noisyForceCovMatrix {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ) :
    Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ :=
  forceCovMatrix R hR KE KA Y + (σ ^ 2) • 1

theorem noisyForceCovMatrix_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ) :
    noisyForceCovMatrix R hR KE KA Y σ = forceCovMatrix R hR KE KA Y + (σ ^ 2) • 1 := by rfl

@[simp]
theorem noisyForceCovMatrix_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (row col : TrajIdx M L N d) :
    noisyForceCovMatrix R hR KE KA Y σ row col =
      (forceCovMatrix R hR KE KA Y + (σ ^ 2) • 1) row col := by rfl

theorem posDef_noisyForceCovMatrix {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0) :
    (noisyForceCovMatrix R hR KE KA Y σ).PosDef :=
  posDef_forceCovMatrix_add_smul_one R hR hKE hKA Y (sq_pos_of_ne_zero hσ)

/-- Expansion of `ProbabilityTheory.mvnNegLogLik` on `TrajIdx M L N d` matching the explicit
dimensional negative log marginal likelihood (`\label{eq:likelihood}`,
`ms.tex:674–675`, `1908–1911`). -/
theorem mvnNegLogLik_noisyTraj_eq {M L N d : ℕ}
    (μ : EuclideanSpace ℝ (TrajIdx M L N d))
    (Smat : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ)
    (z : EuclideanSpace ℝ (TrajIdx M L N d)) :
    ProbabilityTheory.mvnNegLogLik μ Smat z =
      (1 / 2 : ℝ) * ⟪z - μ, Smat⁻¹.toEuclideanLin (z - μ)⟫ +
        (1 / 2 : ℝ) * Real.log Smat.det +
        ((d * N * M * L : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) := by
  rw [ProbabilityTheory.mvnNegLogLik_def]
  have hCard : (Fintype.card (TrajIdx M L N d) : ℝ) = ((d * N * M * L : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  rw [hCard]
  ring

private theorem posSemidef_sq_smul_one {ι : Type*} [Finite ι] [DecidableEq ι] (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext p q; by_cases hpq : p = q <;> simp [hpq, eq_comm]
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    exact mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))

/-- Joint Gaussian law of the vectorized noise vector `vecTraj (ε · · ω)` assembled from i.i.d.
$\mathcal{N}(0, \sigma^2 I_{dN})$ snapshot noise (`ms.tex:660–662`). -/
theorem hasLaw_vecTraj_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {ε : Fin M → Fin L → Ω → PosConfig d N} {σ : ℝ}
    (hProb : IsProbabilityMeasure P)
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P) :
    HasLaw (fun ω ↦ vecTraj (fun m l ↦ ε m l ω))
      (multivariateGaussian 0 ((σ ^ 2) • 1)) P := by
  have _ : IsProbabilityMeasure P := hProb
  have hPi : HasGaussianLaw (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P :=
    hε_iIndep.hasGaussianLaw fun p ↦ (hε_law p.1 p.2).hasGaussianLaw
  let LflatLin : ((Fin M × Fin L) → EuclideanSpace ℝ (SnapIdx N d)) →ₗ[ℝ]
      EuclideanSpace ℝ (TrajIdx M L N d) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun idx : TrajIdx M L N d ↦
        u (idx.1, idx.2.1) (idx.2.2.1, idx.2.2.2)
      map_add' := fun u v ↦ by ext idx; rfl
      map_smul' := fun c u ↦ by ext idx; rfl }
  have hGauss : HasGaussianLaw (fun ω ↦ vecTraj (fun m l ↦ ε m l ω)) P := by
    convert hPi.map_fun LflatLin.toContinuousLinearMap using 1
    ext ω ⟨m, l, i, a⟩
    simp [LflatLin, vecTraj_apply, vecSnap_apply]
  have hPSD_snap := posSemidef_sq_smul_one (ι := SnapIdx N d) σ
  refine (hasLaw_multivariateGaussian_of_hasGaussianLaw hGauss ?_ ?_).2
  · rintro ⟨m, l, i, a⟩
    have hProj : Measurable (fun z : EuclideanSpace ℝ (SnapIdx N d) ↦ z (i, a)) := by fun_prop
    have hComp : (fun ω ↦ vecTraj (fun m' l' ↦ ε m' l' ω) (m, l, i, a)) =
        (fun z : EuclideanSpace ℝ (SnapIdx N d) ↦ z (i, a)) ∘ (fun ω ↦ vecSnap (ε m l ω)) := by
      ext ω; simp [vecTraj_apply, vecSnap_apply]
    rw [hComp, (hε_law m l).integral_comp hProj.aestronglyMeasurable,
      TauCeti.Probability.integral_eval_multivariateGaussian]
    simp
  · rintro ⟨m, l, i, a⟩ ⟨m', l', j, b⟩
    simp only [vecTraj_apply]
    have hProj₁ : Measurable (fun z : EuclideanSpace ℝ (SnapIdx N d) ↦ z (i, a)) := by fun_prop
    have hProj₂ : Measurable (fun z : EuclideanSpace ℝ (SnapIdx N d) ↦ z (j, b)) := by fun_prop
    by_cases hml : (m, l) = (m', l')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hml
      have hCov := (hε_law m l).covariance_fun_comp hProj₁.aemeasurable hProj₂.aemeasurable
      simpa [vecSnap_apply, covariance_eval_multivariateGaussian hPSD_snap, Matrix.smul_apply,
        Matrix.one_apply, Prod.mk.injEq] using hCov
    · have hEq₁ : ((fun z : EuclideanSpace ℝ (SnapIdx N d) ↦ z (i, a)) ∘
          fun ω ↦ vecSnap (ε m l ω)) = fun ω ↦ ε m l ω i a :=
        funext fun ω ↦ vecSnap_apply (ε m l ω) i a
      have hEq₂ : ((fun z : EuclideanSpace ℝ (SnapIdx N d) ↦ z (j, b)) ∘
          fun ω ↦ vecSnap (ε m' l' ω)) = fun ω ↦ ε m' l' ω j b :=
        funext fun ω ↦ vecSnap_apply (ε m' l' ω) j b
      have hIndCoord : IndepFun (fun ω ↦ ε m l ω i a) (fun ω ↦ ε m' l' ω j b) P := by
        simpa only [hEq₁, hEq₂] using (hε_iIndep.indepFun hml).comp hProj₁ hProj₂
      have hMem₁ : MemLp (fun ω ↦ ε m l ω i a) 2 P := by
        simpa only [Function.comp_def, EuclideanSpace.coe_proj, vecSnap_apply] using
          (((hε_law m l).hasGaussianLaw).map (EuclideanSpace.proj (i, a))).memLp_two
      have hMem₂ : MemLp (fun ω ↦ ε m' l' ω j b) 2 P := by
        simpa only [Function.comp_def, EuclideanSpace.coe_proj, vecSnap_apply] using
          (((hε_law m' l').hasGaussianLaw).map (EuclideanSpace.proj (j, b))).memLp_two
      rw [hIndCoord.covariance_eq_zero hMem₁ hMem₂]
      have hNe : (m, l, i, a) ≠ (m', l', j, b) := fun h ↦ hml (by cases h; rfl)
      simp [hNe]

/-- Marginal Gaussian law of noisy second-order trajectory observations (`ms.tex:665–667`,
`ms.tex:1917–1919`). -/
theorem hasLaw_noisyTraj_secondOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) (σ mMass : ℝ)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω) :
    HasLaw (fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω))
      (multivariateGaussian (vecTraj fun m l ↦ Fα (Y m l))
        (noisyForceCovMatrix R hR KE KA Y σ)) P := by
  have hProb : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  obtain ⟨I, L_fam, hL_fam⟩ :=
    exists_linear_restrict_interactionForceIcc R hR (fun p : Fin M × Fin L ↦ Y p.1 p.2)
  let M_trajLin : EuclideanSpace ℝ ((Fin M × Fin L) × SnapIdx N d) →ₗ[ℝ]
      EuclideanSpace ℝ (TrajIdx M L N d) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun idx : TrajIdx M L N d ↦
        v ((idx.1, idx.2.1), (idx.2.2.1, idx.2.2.2))
      map_add' := fun u v ↦ by ext idx; rfl
      map_smul' := fun c u ↦ by ext idx; rfl }
  let F_vec := fun ω ↦ vecTraj (fun m l ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l))
  let E_vec := fun ω ↦ vecTraj (fun m l ↦ ε m l ω)
  have hF_eq : F_vec = fun ω ↦
      M_trajLin.toContinuousLinearMap (L_fam (I.restrict (φE · ω), I.restrict (φA · ω))) := by
    funext ω; ext ⟨m, l, i, a⟩
    have h1 := congr_arg
      (fun v : EuclideanSpace ℝ ((Fin M × Fin L) × SnapIdx N d) ↦ v ((m, l), (i, a)))
      (hL_fam (φE · ω) (φA · ω))
    simpa [F_vec, M_trajLin, vecTraj_apply] using h1.symm
  have hF_gauss : HasGaussianLaw F_vec P :=
    hF_eq ▸ (hGP.hasGaussianLaw_linear I I L_fam).map_fun M_trajLin.toContinuousLinearMap
  have hE_law := hasLaw_vecTraj_noise hProb hε_law hε_iIndep
  have hE_gauss : HasGaussianLaw E_vec P := hE_law.hasGaussianLaw
  have hFE_indep : IndepFun F_vec E_vec P := by
    let gF : ((Set.Icc (0 : ℝ) R → ℝ) × (Set.Icc (0 : ℝ) R → ℝ)) →
        EuclideanSpace ℝ (TrajIdx M L N d) :=
      fun pq ↦ M_trajLin.toContinuousLinearMap (L_fam (I.restrict pq.1, I.restrict pq.2))
    let Lflat : ((Fin M × Fin L) → EuclideanSpace ℝ (SnapIdx N d)) →ₗ[ℝ]
        EuclideanSpace ℝ (TrajIdx M L N d) :=
      { toFun := fun u ↦ WithLp.toLp 2 fun idx : TrajIdx M L N d ↦
          u (idx.1, idx.2.1) (idx.2.2.1, idx.2.2.2)
        map_add' := fun u v ↦ by ext idx; rfl
        map_smul' := fun c u ↦ by ext idx; rfl }
    have hgF : Measurable gF :=
      M_trajLin.toContinuousLinearMap.continuous.measurable.comp
        (L_fam.continuous.measurable.comp
          (((Finset.measurable_restrict I).comp measurable_fst).prodMk
            ((Finset.measurable_restrict I).comp measurable_snd)))
    convert hIndep.comp hgF Lflat.toContinuousLinearMap.continuous.measurable using 1
    · exact hF_eq
    · ext ω ⟨m, l, i, a⟩; simp [E_vec, Lflat, vecTraj_apply, vecSnap_apply]
  have hSum_gauss : HasGaussianLaw (fun ω ↦ F_vec ω + E_vec ω) P :=
    iIndepFun.hasGaussianLaw_fun_add hF_gauss hE_gauss hFE_indep
  let μ := vecTraj fun m l ↦ Fα (Y m l)
  let Z_vec := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
  have hZ_eq : Z_vec = fun ω ↦ μ + (F_vec ω + E_vec ω) := by
    funext ω; ext ⟨m, l, i, a⟩
    have h1 := congr_arg (fun v : PosConfig d N ↦ v i a) (hZ m l ω)
    simpa [Z_vec, μ, F_vec, E_vec, vecTraj_apply, add_assoc] using h1
  have hZ_gauss : HasGaussianLaw Z_vec P := hZ_eq ▸ hasGaussianLaw_const_add μ hSum_gauss
  have hPSD_traj := posSemidef_sq_smul_one (ι := TrajIdx M L N d) σ
  have hMemF : ∀ q : TrajIdx M L N d, MemLp (fun ω ↦ F_vec ω q) 2 P := fun q ↦
    (hF_gauss.map_fun (EuclideanSpace.proj q)).memLp_two
  have hMemE : ∀ q : TrajIdx M L N d, MemLp (fun ω ↦ E_vec ω q) 2 P := fun q ↦
    (hE_gauss.map_fun (EuclideanSpace.proj q)).memLp_two
  have hIntSum : ∀ q : TrajIdx M L N d, Integrable (fun ω ↦ F_vec ω q + E_vec ω q) P := fun q ↦
    ((hMemF q).add (hMemE q)).integrable one_le_two
  refine (hasLaw_multivariateGaussian_of_hasGaussianLaw hZ_gauss ?_ ?_).2
  · intro q
    rcases q with ⟨m, l, i, a⟩
    have hCoord : (fun ω ↦ Z_vec ω (m, l, i, a)) =
        fun ω ↦ μ (m, l, i, a) + (F_vec ω (m, l, i, a) + E_vec ω (m, l, i, a)) :=
      funext fun ω ↦ by rw [hZ_eq]; rfl
    have hIntF : Integrable (fun ω ↦ F_vec ω (m, l, i, a)) P :=
      (hMemF (m, l, i, a)).integrable one_le_two
    have hIntE_mem : Integrable (fun ω ↦ E_vec ω (m, l, i, a)) P :=
      (hMemE (m, l, i, a)).integrable one_le_two
    have hIntE : ∫ ω, E_vec ω (m, l, i, a) ∂P = 0 := by
      have hProj : Measurable (fun z : EuclideanSpace ℝ (TrajIdx M L N d) ↦ z (m, l, i, a)) := by
        fun_prop
      change ∫ ω, ((fun z : EuclideanSpace ℝ (TrajIdx M L N d) ↦ z (m, l, i, a)) ∘ E_vec) ω ∂P = 0
      rw [hE_law.integral_comp hProj.aestronglyMeasurable,
        TauCeti.Probability.integral_eval_multivariateGaussian]
      simp
    have hIntF_val : ∫ ω, F_vec ω (m, l, i, a) ∂P = 0 := by
      simpa [F_vec, vecTraj_apply] using integral_interactionForceIcc_apply hR hGP (Y m l) i a
    rw [hCoord, integral_add (integrable_const _) (hIntSum (m, l, i, a)),
      integral_add hIntF hIntE_mem, integral_const, hIntF_val, hIntE]
    simp [μ, vecTraj_apply]
  · intro idx idx'
    have hCoord : ∀ q : TrajIdx M L N d, (fun ω ↦ Z_vec ω q) =
        fun ω ↦ μ q + (F_vec ω q + E_vec ω q) := fun q ↦ funext fun ω ↦ by rw [hZ_eq]; rfl
    rw [hCoord idx, hCoord idx', covariance_const_add_left (hIntSum idx),
      covariance_const_add_right (hIntSum idx')]
    change cov[(fun ω ↦ F_vec ω idx) + (fun ω ↦ E_vec ω idx),
        (fun ω ↦ F_vec ω idx') + (fun ω ↦ E_vec ω idx'); P] = _
    rw [covariance_add_left (hMemF idx) (hMemE idx) ((hMemF idx').add (hMemE idx')),
      covariance_add_right (hMemF idx) (hMemF idx') (hMemE idx'),
      covariance_add_right (hMemE idx) (hMemF idx') (hMemE idx')]
    have hProjIdx : Measurable (fun z : EuclideanSpace ℝ (TrajIdx M L N d) ↦ z idx) := by fun_prop
    have hProjIdx' : Measurable (fun z : EuclideanSpace ℝ (TrajIdx M L N d) ↦ z idx') := by
      fun_prop
    have hCross₁ : cov[fun ω ↦ F_vec ω idx, fun ω ↦ E_vec ω idx'; P] = 0 :=
      (hFE_indep.comp hProjIdx hProjIdx').covariance_eq_zero (hMemF idx) (hMemE idx')
    have hCross₂ : cov[fun ω ↦ E_vec ω idx, fun ω ↦ F_vec ω idx'; P] = 0 :=
      (hFE_indep.symm.comp hProjIdx hProjIdx').covariance_eq_zero (hMemE idx) (hMemF idx')
    have hCovE : cov[fun ω ↦ E_vec ω idx, fun ω ↦ E_vec ω idx'; P] =
        ((σ ^ 2) • (1 : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ)) idx idx' := by
      simpa [covariance_eval_multivariateGaussian hPSD_traj] using
        hE_law.covariance_fun_comp hProjIdx.aemeasurable hProjIdx'.aemeasurable
    rcases idx with ⟨m, l, i, a⟩
    rcases idx' with ⟨m', l', j, b⟩
    have hCovF : cov[fun ω ↦ F_vec ω (m, l, i, a), fun ω ↦ F_vec ω (m', l', j, b); P] =
        forceCovMatrix R hR KE KA Y (m, l, i, a) (m', l', j, b) := by
      simpa [F_vec, vecTraj_apply, forceCovMatrix_apply] using
        cov_interactionForceIcc_apply hR hGP (Y m l) (Y m' l') i j a b
    rw [hCovF, hCross₁, hCross₂, hCovE]
    simp [noisyForceCovMatrix_apply]

/-- Unit-mass (`mMass = 1`) specialization of `hasLaw_noisyTraj_secondOrder` matching
`ms.tex:1904`. -/
theorem hasLaw_noisyTraj_secondOrder_unitMass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω) :
    HasLaw (fun ω ↦ vecTraj (fun m l ↦ Z m l ω))
      (multivariateGaussian (vecTraj fun m l ↦ Fα (Y m l))
        (noisyForceCovMatrix R hR KE KA Y σ)) P := by
  simpa only [one_smul] using
    hasLaw_noisyTraj_secondOrder hR hGP Fα Y σ 1 hε_law hε_iIndep hIndep
      (fun m l ω ↦ by simpa only [one_smul] using hZ m l ω)

/-- Negative log marginal likelihood theorem (`\label{prop: liklihood}`, `ms.tex:673–676`,
`1899–1921`): for positive-semidefinite prior
kernels $K^E, K^A$ and $\sigma \ne 0$, the noisy trajectory observation vector admits a Lebesgue
density agreeing almost everywhere with `multivariateGaussianPDF`, whose negative log equals
`ProbabilityTheory.mvnNegLogLik`. -/
theorem neg_log_pdf_noisyTraj_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0) (mMass : ℝ)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω) :
    HasPDF (fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)) P ∧
      (pdf (fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)) P =ᵐ[volume]
        TauCeti.Probability.multivariateGaussianPDF (vecTraj fun m l ↦ Fα (Y m l))
          (noisyForceCovMatrix R hR KE KA Y σ)) ∧
      ∀ z : EuclideanSpace ℝ (TrajIdx M L N d),
        -Real.log (TauCeti.Probability.multivariateGaussianPDFReal
            (vecTraj fun m l ↦ Fα (Y m l))
            (noisyForceCovMatrix R hR KE KA Y σ) z) =
          ProbabilityTheory.mvnNegLogLik (vecTraj fun m l ↦ Fα (Y m l))
            (noisyForceCovMatrix R hR KE KA Y σ) z := by
  have hPD := posDef_noisyForceCovMatrix R hR hKE hKA Y hσ
  have hLaw := hasLaw_noisyTraj_secondOrder hR hGP Fα Y σ mMass hε_law hε_iIndep hIndep hZ
  refine ⟨TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussian hPD hLaw,
    TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian hPD hLaw,
    fun z ↦ ?_⟩
  rw [ProbabilityTheory.log_multivariateGaussianPDFReal_eq_neg_mvnNegLogLik _ hPD z, neg_neg]

/-! ### Partial derivatives of the log marginal likelihood and preconditioned log-determinant -/

/-- Precision-weighted residual vector
$\boldsymbol{\gamma} = \Sigma^{-1}(\mathbf{m}\mathbb{Z}_{\sigma^2, M} -
F_{\boldsymbol{\alpha}}(\mathbb{Y}_M))$ (`\label{prop: derivs}`, `ms.tex:1926`). -/
noncomputable def likelihoodGamma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Smat : Matrix ι ι ℝ) (residual : ι → ℝ) : ι → ℝ :=
  Smat⁻¹ *ᵥ residual

theorem likelihoodGamma_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Smat : Matrix ι ι ℝ) (residual : ι → ℝ) :
    likelihoodGamma Smat residual = Smat⁻¹ *ᵥ residual := by rfl

@[simp]
theorem likelihoodGamma_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Smat : Matrix ι ι ℝ) (residual : ι → ℝ) (i : ι) :
    likelihoodGamma Smat residual i = (Smat⁻¹ *ᵥ residual) i := by rfl

/-- Partial derivative of the log marginal likelihood with respect to a drift parameter $\alpha_i$
(`\label{prop: derivs}`, `ms.tex:1928–1929`). -/
theorem hasDerivAt_logMarginalLikelihood_alpha {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    (Fα : ℝ → StateConfig d N → PosConfig d N)
    (dFα : Fin M → Fin L → PosConfig d N) (α₀ : ℝ)
    (hFα : ∀ m l i a, HasDerivAt (fun α ↦ Fα α (Y m l) i a) (dFα m l i a) α₀)
    (z : EuclideanSpace ℝ (TrajIdx M L N d)) :
    HasDerivAt
      (fun α ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (vecTraj fun m l ↦ Fα α (Y m l))
        (noisyForceCovMatrix R hR KE KA Y σ) z))
      (likelihoodGamma (noisyForceCovMatrix R hR KE KA Y σ)
          (z - vecTraj fun m l ↦ Fα α₀ (Y m l)).ofLp ⬝ᵥ
        (vecTraj dFα).ofLp) α₀ := by
  let Smat := noisyForceCovMatrix R hR KE KA Y σ
  have hPD : Smat.PosDef := posDef_noisyForceCovMatrix R hR hKE hKA Y hσ
  have hInvSymm : ∀ p q : TrajIdx M L N d, Smat⁻¹ p q = Smat⁻¹ q p := fun p q ↦ by
    simpa using (hPD.inv.isHermitian.apply q p)
  let r : ℝ → TrajIdx M L N d → ℝ := fun α idx ↦
    z idx - Fα α (Y idx.1 idx.2.1) idx.2.2.1 idx.2.2.2
  have hr_deriv : ∀ idx : TrajIdx M L N d,
      HasDerivAt (fun α ↦ r α idx) (-(vecTraj dFα idx)) α₀ := by
    rintro ⟨m, l, i, a⟩
    simpa [r, vecTraj_apply] using (hFα m l i a).const_sub (z (m, l, i, a))
  have hFnEq : (fun α ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (vecTraj fun m l ↦ Fα α (Y m l)) Smat z)) =
      fun α ↦ -(1 / 2 : ℝ) * (∑ p : TrajIdx M L N d,
          ∑ q : TrajIdx M L N d, r α p * (Smat⁻¹ p q * r α q)) -
        ((1 / 2 : ℝ) * Real.log Smat.det +
          ((d * N * M * L : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi)) := by
    funext α
    have h1 := ProbabilityTheory.log_multivariateGaussianPDFReal_eq_neg_mvnNegLogLik
      (vecTraj fun m l ↦ Fα α (Y m l)) hPD z
    have hInner : ⟪z - vecTraj fun m l ↦ Fα α (Y m l),
        Smat⁻¹.toEuclideanLin (z - vecTraj fun m l ↦ Fα α (Y m l))⟫ =
        ∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d, r α p * (Smat⁻¹ p q * r α q) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun ⟨m, l, i, a⟩ _ ↦ ?_
      rw [mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨m', l', j, b⟩ _ ↦ ?_
      simp [PiLp.sub_apply, vecTraj_apply, r]
    rw [h1, mvnNegLogLik_noisyTraj_eq, hInner]
    ring
  rw [hFnEq]
  have hQuadDeriv : HasDerivAt
      (fun α ↦ ∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d, r α p * (Smat⁻¹ p q * r α q))
      (∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
        (-(vecTraj dFα p) * (Smat⁻¹ p q * r α₀ q) +
          r α₀ p * (Smat⁻¹ p q * -(vecTraj dFα q)))) α₀ :=
    HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦
      (hr_deriv p).mul ((hr_deriv q).const_mul (Smat⁻¹ p q))
  have hScaled := (hQuadDeriv.const_mul (-(1 / 2 : ℝ))).sub_const
    ((1 / 2 : ℝ) * Real.log Smat.det + ((d * N * M * L : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi))
  refine hScaled.congr_deriv ?_
  have hSymSum : (∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
      r α₀ p * (Smat⁻¹ p q * -(vecTraj dFα q))) =
      ∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
        -(vecTraj dFα p) * (Smat⁻¹ p q * r α₀ q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hInvSymm q p]
    ring
  have hRHS : likelihoodGamma Smat (z - vecTraj fun m l ↦ Fα α₀ (Y m l)).ofLp ⬝ᵥ
      (vecTraj dFα).ofLp =
      ∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
        Smat⁻¹ p q * r α₀ q * vecTraj dFα p := by
    simp only [likelihoodGamma_def, dotProduct, Matrix.mulVec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun ⟨m', l', j, b⟩ _ ↦ ?_
    simp only [PiLp.sub_apply, vecTraj_apply, r]
  have hAddSum : (∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
      (-(vecTraj dFα p) * (Smat⁻¹ p q * r α₀ q) +
        r α₀ p * (Smat⁻¹ p q * -(vecTraj dFα q)))) =
      (∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
        -(vecTraj dFα p) * (Smat⁻¹ p q * r α₀ q)) +
      (∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
        r α₀ p * (Smat⁻¹ p q * -(vecTraj dFα q))) := by
    simp only [Finset.sum_add_distrib]
  have hNegSum : (∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
      -(vecTraj dFα p) * (Smat⁻¹ p q * r α₀ q)) =
      -(∑ p : TrajIdx M L N d, ∑ q : TrajIdx M L N d,
        Smat⁻¹ p q * r α₀ q * vecTraj dFα p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hRHS, hAddSum, hSymSum, hNegSum]
  ring

private noncomputable def matrixPiCLE (ι : Type*) :
    Matrix ι ι ℝ ≃L[ℝ] (ι → ι → ℝ) :=
  { (Matrix.ofLinearEquiv ℝ).symm with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

private theorem hasDerivAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hUnit : IsUnit (A t₀).det) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A t₀)⁻¹ * A' * (A t₀)⁻¹) t₀ := by
  have hDet : HasDerivAt (fun t ↦ (A t).det) ((A t₀).det * Matrix.trace ((A t₀)⁻¹ * A')) t₀ :=
    (Matrix.hasFDerivAt_det hUnit).comp_hasDerivAt t₀ hA
  have hDetNe : (A t₀).det ≠ 0 := hUnit.ne_zero
  let eMat := matrixPiCLE ι
  have hA_entry : ∀ r c : ι, HasDerivAt (fun t ↦ A t r c) (A' r c) t₀ := fun r c ↦ by
    have hPi : HasDerivAt (fun t ↦ eMat (A t)) (eMat A') t₀ :=
      eMat.hasFDerivAt.comp_hasDerivAt t₀ hA
    exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hPi) r)) c
  have hAdjPi : DifferentiableAt ℝ (fun t (i j : ι) ↦ (A t).adjugate i j) t₀ := by
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    have hUpdPi : DifferentiableAt ℝ
        (fun t (r c : ι) ↦ (A t).updateRow j (Pi.single i 1) r c) t₀ := by
      refine differentiableAt_pi.mpr fun r ↦ differentiableAt_pi.mpr fun c ↦ ?_
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self]
      · simp only [Matrix.updateRow_ne hr]
        exact (hA_entry r c).differentiableAt
    have hUpd : DifferentiableAt ℝ (fun t ↦ (A t).updateRow j (Pi.single i 1)) t₀ :=
      eMat.symm.differentiableAt.comp t₀ hUpdPi
    have hEq : (fun t ↦ (A t).adjugate i j) =
        fun t ↦ ((A t).updateRow j (Pi.single i 1)).det :=
      funext fun t ↦ Matrix.adjugate_apply (A t) i j
    rw [hEq]
    exact (Matrix.differentiable_det _).comp t₀ hUpd
  have hAdjDiff : DifferentiableAt ℝ (fun t ↦ (A t).adjugate) t₀ :=
    eMat.symm.differentiableAt.comp t₀ hAdjPi
  have hInvEq : (fun t ↦ (A t)⁻¹) = fun t ↦ ((A t).det)⁻¹ • (A t).adjugate := by
    funext t; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hInvDiff : DifferentiableAt ℝ (fun t ↦ (A t)⁻¹) t₀ := by
    rw [hInvEq]; exact (hDet.differentiableAt.inv hDetNe).smul hAdjDiff
  let B := deriv (fun t ↦ (A t)⁻¹) t₀
  have hInvDeriv : HasDerivAt (fun t ↦ (A t)⁻¹) B t₀ := hInvDiff.hasDerivAt
  have hMulDeriv : HasDerivAt (fun t ↦ A t * (A t)⁻¹) (A' * (A t₀)⁻¹ + A t₀ * B) t₀ :=
    hA.mul hInvDeriv
  have hEvOne : (fun t ↦ A t * (A t)⁻¹) =ᶠ[𝓝 t₀] fun _ ↦ (1 : Matrix ι ι ℝ) := by
    filter_upwards [hDet.continuousAt.eventually_ne hDetNe] with t ht
    exact Matrix.mul_nonsing_inv (A t) (IsUnit.mk0 _ ht)
  have hZero : A' * (A t₀)⁻¹ + A t₀ * B = 0 :=
    hMulDeriv.unique ((hasDerivAt_const t₀ (1 : Matrix ι ι ℝ)).congr_of_eventuallyEq hEvOne)
  have hAB : A t₀ * B = -(A' * (A t₀)⁻¹) := eq_neg_of_add_eq_zero_right hZero
  have hB : B = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by
    calc
      B = ((A t₀)⁻¹ * A t₀) * B := by rw [Matrix.nonsing_inv_mul (A t₀) hUnit, Matrix.one_mul]
      _ = (A t₀)⁻¹ * (A t₀ * B) := Matrix.mul_assoc _ _ _
      _ = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by
        rw [hAB, Matrix.mul_neg, ← Matrix.neg_mul, Matrix.mul_assoc]
  rwa [hB] at hInvDeriv

private theorem hasDerivAt_logMarginalLikelihood_covCurve {M L N d : ℕ}
    (μ z : EuclideanSpace ℝ (TrajIdx M L N d))
    {Smat : ℝ → Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ}
    {dS : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ} {s₀ : ℝ}
    (hPD : (Smat s₀).PosDef)
    (hS : ∀ p q, HasDerivAt (fun s ↦ Smat s p q) (dS p q) s₀) :
    HasDerivAt
      (fun s ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ (Smat s) z))
      ((1 / 2 : ℝ) * Matrix.trace
        ((Matrix.vecMulVec (likelihoodGamma (Smat s₀) (z - μ).ofLp)
            (likelihoodGamma (Smat s₀) (z - μ).ofLp) - (Smat s₀)⁻¹) * dS)) s₀ := by
  let eMat := matrixPiCLE (TrajIdx M L N d)
  have hS_mat : HasDerivAt Smat dS s₀ :=
    eMat.symm.hasFDerivAt.comp_hasDerivAt s₀
      (hasDerivAt_pi.mpr fun p ↦ hasDerivAt_pi.mpr fun q ↦ hS p q)
  have hDetPos : 0 < (Smat s₀).det := hPD.det_pos
  have hUnit : IsUnit (Smat s₀).det := IsUnit.mk0 _ hDetPos.ne'
  have hDetDeriv : HasDerivAt (fun s ↦ (Smat s).det)
      ((Smat s₀).det * Matrix.trace ((Smat s₀)⁻¹ * dS)) s₀ :=
    (Matrix.hasFDerivAt_det hUnit).comp_hasDerivAt s₀ hS_mat
  have hLogDetDeriv : HasDerivAt (fun s ↦ Real.log (Smat s).det)
      (Matrix.trace ((Smat s₀)⁻¹ * dS)) s₀ :=
    (hDetDeriv.log hDetPos.ne').congr_deriv (mul_div_cancel_left₀ _ hDetPos.ne')
  have hInvDeriv : HasDerivAt (fun s ↦ (Smat s)⁻¹)
      (-(Smat s₀)⁻¹ * dS * (Smat s₀)⁻¹) s₀ :=
    hasDerivAt_matrix_inv hS_mat hUnit
  have hInvPi : HasDerivAt (fun s ↦ eMat ((Smat s)⁻¹))
      (eMat (-(Smat s₀)⁻¹ * dS * (Smat s₀)⁻¹)) s₀ :=
    eMat.hasFDerivAt.comp_hasDerivAt s₀ hInvDeriv
  let r := z - μ
  have hQuadEq : ∀ A : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ,
      ⟪r, A.toEuclideanLin r⟫ = ∑ p, ∑ q, r p * A p q * r q := fun A ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hQuadDeriv : HasDerivAt (fun s ↦ ⟪r, (Smat s)⁻¹.toEuclideanLin r⟫)
      (∑ p, ∑ q, r p * (-(Smat s₀)⁻¹ * dS * (Smat s₀)⁻¹) p q * r q) s₀ := by
    simp_rw [hQuadEq]
    refine HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ ?_
    have hEntry : HasDerivAt (fun s ↦ (Smat s)⁻¹ p q)
        ((-(Smat s₀)⁻¹ * dS * (Smat s₀)⁻¹) p q) s₀ :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hInvPi) p)) q
    simpa only [mul_assoc] using (hEntry.const_mul (r p)).mul_const (r q)
  have hEvEq : (fun s ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ (Smat s) z))
      =ᶠ[𝓝 s₀] fun s ↦ -(1 / 2 : ℝ) * ⟪r, (Smat s)⁻¹.toEuclideanLin r⟫ -
        (1 / 2 : ℝ) * Real.log (Smat s).det -
        ((d * N * M * L : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) := by
    filter_upwards [hDetDeriv.continuousAt.eventually (lt_mem_nhds hDetPos)] with s hs
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hPow1 : 0 < (2 * Real.pi) ^ (-(Fintype.card (TrajIdx M L N d) : ℝ) / 2) :=
      Real.rpow_pos_of_pos h2pi _
    have hPow2 : 0 < (Smat s).det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hs _
    have hExp : 0 < Real.exp (-⟪r, (Smat s)⁻¹.toEuclideanLin r⟫ / 2) := Real.exp_pos _
    have hDef := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def μ (Smat s)) z
    rw [hDef, Real.log_mul (mul_pos hPow1 hPow2).ne' hExp.ne',
      Real.log_mul hPow1.ne' hPow2.ne', Real.log_rpow h2pi, Real.log_rpow hs, Real.log_exp]
    have hCard : (Fintype.card (TrajIdx M L N d) : ℝ) = ((d * N * M * L : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    rw [hCard]
    ring
  have hCombDeriv := ((hQuadDeriv.const_mul (-(1 / 2 : ℝ))).sub
    (hLogDetDeriv.const_mul (1 / 2 : ℝ))).sub_const
      (((d * N * M * L : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi))
  refine (hCombDeriv.congr_of_eventuallyEq hEvEq).congr_deriv ?_
  let γ := likelihoodGamma (Smat s₀) r.ofLp
  have hInvTranspose : ((Smat s₀)⁻¹)ᵀ = (Smat s₀)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hPD.inv.isHermitian.eq
  have hQuadTrace : (∑ p, ∑ q, r p * (-(Smat s₀)⁻¹ * dS * (Smat s₀)⁻¹) p q * r q) =
      -Matrix.trace (Matrix.vecMulVec γ γ * dS) := by
    have hDot : (∑ p, ∑ q, r p * (-(Smat s₀)⁻¹ * dS * (Smat s₀)⁻¹) p q * r q) =
        -(r.ofLp ⬝ᵥ (((Smat s₀)⁻¹ * dS * (Smat s₀)⁻¹) *ᵥ r.ofLp)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.neg_mul, Matrix.neg_apply, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hDot]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hInvTranspose]
    change γ ⬝ᵥ (dS *ᵥ γ) = Matrix.trace (Matrix.vecMulVec γ γ * dS)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hQuadTrace, sub_mul, Matrix.trace_sub]
  ring

/-- Entrywise differentiability of the kernels $K^E_\theta, K^A_\theta$ implies entrywise
differentiability of `forceCovMatrix` with derivative `forceCovMatrix R hR dKE dKA Y`. -/
theorem hasDerivAt_forceCovMatrix_of_kernels {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : ℝ → Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {dKE dKA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ} {θ₀ : ℝ}
    (hKE_deriv : ∀ r r', HasDerivAt (fun θ ↦ KE θ r r') (dKE r r') θ₀)
    (hKA_deriv : ∀ r r', HasDerivAt (fun θ ↦ KA θ r r') (dKA r r') θ₀)
    (Y : Fin M → Fin L → StateConfig d N) (row col : TrajIdx M L N d) :
    HasDerivAt (fun θ ↦ forceCovMatrix R hR (KE θ) (KA θ) Y row col)
      (forceCovMatrix R hR dKE dKA Y row col) θ₀ := by
  simp only [forceCovMatrix_apply, snapForceCovBlock_apply]
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun k' _ ↦ ?_).const_mul (((N : ℝ) ^ 2)⁻¹)
  exact (((hKE_deriv _ _).mul_const _).mul_const _).add
    (((hKA_deriv _ _).mul_const _).mul_const _)

/-- Partial derivative of the log marginal likelihood with respect to a kernel hyperparameter
$\theta_j$ (`\label{prop: derivs}`, `ms.tex:1930–1931`). -/
theorem hasDerivAt_logMarginalLikelihood_theta {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : ℝ → Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (dKmat : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ) {θ₀ : ℝ}
    (hKE : Matrix.PosSemidef (KE θ₀)) (hKA : Matrix.PosSemidef (KA θ₀))
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    (hdK : ∀ row col, HasDerivAt (fun θ ↦ forceCovMatrix R hR (KE θ) (KA θ) Y row col)
      (dKmat row col) θ₀)
    (z : EuclideanSpace ℝ (TrajIdx M L N d)) :
    HasDerivAt
      (fun θ ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (vecTraj fun m l ↦ Fα (Y m l))
        (noisyForceCovMatrix R hR (KE θ) (KA θ) Y σ) z))
      ((1 / 2 : ℝ) * Matrix.trace
        ((Matrix.vecMulVec
            (likelihoodGamma (noisyForceCovMatrix R hR (KE θ₀) (KA θ₀) Y σ)
              (z - vecTraj fun m l ↦ Fα (Y m l)).ofLp)
            (likelihoodGamma (noisyForceCovMatrix R hR (KE θ₀) (KA θ₀) Y σ)
              (z - vecTraj fun m l ↦ Fα (Y m l)).ofLp) -
          (noisyForceCovMatrix R hR (KE θ₀) (KA θ₀) Y σ)⁻¹) * dKmat)) θ₀ := by
  refine hasDerivAt_logMarginalLikelihood_covCurve (vecTraj fun m l ↦ Fα (Y m l)) z
    (posDef_noisyForceCovMatrix R hR hKE hKA Y hσ) fun row col ↦ ?_
  simpa only [noisyForceCovMatrix_apply, Matrix.add_apply] using
    (hdK row col).add_const (((σ ^ 2) • (1 : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ)) row col)

/-- Partial derivative of the log marginal likelihood with respect to the noise scale $\sigma$
(`\label{prop: derivs}`, `ms.tex:1932–1933`). -/
theorem hasDerivAt_logMarginalLikelihood_sigma {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    (z : EuclideanSpace ℝ (TrajIdx M L N d)) :
    HasDerivAt
      (fun s ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (vecTraj fun m l ↦ Fα (Y m l))
        (noisyForceCovMatrix R hR KE KA Y s) z))
      (Matrix.trace
        (Matrix.vecMulVec
          (likelihoodGamma (noisyForceCovMatrix R hR KE KA Y σ)
            (z - vecTraj fun m l ↦ Fα (Y m l)).ofLp)
          (likelihoodGamma (noisyForceCovMatrix R hR KE KA Y σ)
            (z - vecTraj fun m l ↦ Fα (Y m l)).ofLp) -
          (noisyForceCovMatrix R hR KE KA Y σ)⁻¹) * σ) σ := by
  have hCurve := hasDerivAt_logMarginalLikelihood_covCurve (vecTraj fun m l ↦ Fα (Y m l)) z
    (Smat := fun s ↦ noisyForceCovMatrix R hR KE KA Y s)
    (dS := (2 * σ) • (1 : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ))
    (posDef_noisyForceCovMatrix R hR hKE hKA Y hσ)
    (fun row col ↦ by
      simp only [noisyForceCovMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hPow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
        simpa [pow_one] using hasDerivAt_pow 2 σ
      exact (hPow.mul_const _).const_add _)
  refine hCurve.congr_deriv ?_
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Preconditioned log-determinant decomposition (`ms.tex:879`):
$\log \det (K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M) + \sigma^2 I) =
\log \det P + \log \det (P^{-1/2}
(K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M) + \sigma^2 I) P^{-1/2})$. -/
theorem log_det_noisyForceCovMatrix_preconditioned {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    {Pmat : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ} (hP : Pmat.PosDef) :
    Real.log (noisyForceCovMatrix R hR KE KA Y σ).det =
      Real.log Pmat.det +
        Real.log ((CFC.sqrt Pmat)⁻¹ * noisyForceCovMatrix R hR KE KA Y σ *
          (CFC.sqrt Pmat)⁻¹).det := by
  let Smat := noisyForceCovMatrix R hR KE KA Y σ
  have hS : Smat.PosDef := posDef_noisyForceCovMatrix R hR hKE hKA Y hσ
  have hPpos : 0 < Pmat.det := hP.det_pos
  have hSpos : 0 < Smat.det := hS.det_pos
  have hSqrtMul : CFC.sqrt Pmat * CFC.sqrt Pmat = Pmat :=
    CFC.sqrt_mul_sqrt_self Pmat hP.posSemidef.nonneg
  have hDetSqrtMul : (CFC.sqrt Pmat).det * (CFC.sqrt Pmat).det = Pmat.det := by
    rw [← Matrix.det_mul, hSqrtMul]
  have hInvDet : ((CFC.sqrt Pmat)⁻¹).det = ((CFC.sqrt Pmat).det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hConjDet : ((CFC.sqrt Pmat)⁻¹ * Smat * (CFC.sqrt Pmat)⁻¹).det =
      Smat.det * (Pmat.det)⁻¹ := by
    rw [Matrix.det_mul, Matrix.det_mul, hInvDet]
    calc
      ((CFC.sqrt Pmat).det)⁻¹ * Smat.det * ((CFC.sqrt Pmat).det)⁻¹
        = Smat.det * (((CFC.sqrt Pmat).det)⁻¹ * ((CFC.sqrt Pmat).det)⁻¹) := by ring
      _ = Smat.det * (((CFC.sqrt Pmat).det * (CFC.sqrt Pmat).det)⁻¹) := by rw [mul_inv]
      _ = Smat.det * (Pmat.det)⁻¹ := by rw [hDetSqrtMul]
  have hConjPos : 0 < Smat.det * (Pmat.det)⁻¹ := mul_pos hSpos (inv_pos.mpr hPpos)
  rw [hConjDet, ← Real.log_mul hPpos.ne' hConjPos.ne', mul_comm Pmat.det, mul_assoc,
    inv_mul_cancel₀ hPpos.ne', mul_one]

/-! ### Closed-form predictive posterior mean and variance functionals -/

/-- Predictive posterior mean functional $\bar{\phi}^E(r^*)$ for the energy interaction kernel
(`\label{eq:estimated phi}`, `ms.tex:777`, `1955`). -/
noncomputable def posteriorMeanE {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) (rStar : Set.Icc (0 : ℝ) R) : ℝ :=
  forceCrossCovE R hR KE Y rStar ⬝ᵥ ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ residual)

theorem posteriorMeanE_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) :
    posteriorMeanE R hR KE KA Y σ residual = fun rStar ↦
      forceCrossCovE R hR KE Y rStar ⬝ᵥ
        ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ residual) := by rfl

@[simp]
theorem posteriorMeanE_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) (rStar : Set.Icc (0 : ℝ) R) :
    posteriorMeanE R hR KE KA Y σ residual rStar =
      forceCrossCovE R hR KE Y rStar ⬝ᵥ
        ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ residual) := by rfl

/-- Predictive posterior mean functional $\bar{\phi}^A(r^*)$ for the alignment interaction kernel
(`\label{eq:estimated phi}`, `ms.tex:777`, `1955`). -/
noncomputable def posteriorMeanA {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) (rStar : Set.Icc (0 : ℝ) R) : ℝ :=
  forceCrossCovA R hR KA Y rStar ⬝ᵥ ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ residual)

theorem posteriorMeanA_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) :
    posteriorMeanA R hR KE KA Y σ residual = fun rStar ↦
      forceCrossCovA R hR KA Y rStar ⬝ᵥ
        ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ residual) := by rfl

@[simp]
theorem posteriorMeanA_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) (rStar : Set.Icc (0 : ℝ) R) :
    posteriorMeanA R hR KE KA Y σ residual rStar =
      forceCrossCovA R hR KA Y rStar ⬝ᵥ
        ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ residual) := by rfl

/-- Predictive posterior variance functional $\mathrm{var}(\bar{\phi}^E(r^*))$ for the energy
interaction kernel (`\label{eq:estimated var phi}`,
`ms.tex:781`, `1957`). -/
noncomputable def posteriorVarE {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (rStar : Set.Icc (0 : ℝ) R) : ℝ :=
  KE rStar rStar -
    forceCrossCovE R hR KE Y rStar ⬝ᵥ
      ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ forceCrossCovE R hR KE Y rStar)

theorem posteriorVarE_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ) :
    posteriorVarE R hR KE KA Y σ = fun rStar ↦
      KE rStar rStar -
        forceCrossCovE R hR KE Y rStar ⬝ᵥ
          ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ forceCrossCovE R hR KE Y rStar) := by rfl

@[simp]
theorem posteriorVarE_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (rStar : Set.Icc (0 : ℝ) R) :
    posteriorVarE R hR KE KA Y σ rStar =
      KE rStar rStar -
        forceCrossCovE R hR KE Y rStar ⬝ᵥ
          ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ forceCrossCovE R hR KE Y rStar) := by rfl

/-- Predictive posterior variance functional $\mathrm{var}(\bar{\phi}^A(r^*))$ for the alignment
interaction kernel (`\label{eq:estimated var phi}`,
`ms.tex:781`, `1957`). -/
noncomputable def posteriorVarA {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (rStar : Set.Icc (0 : ℝ) R) : ℝ :=
  KA rStar rStar -
    forceCrossCovA R hR KA Y rStar ⬝ᵥ
      ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ forceCrossCovA R hR KA Y rStar)

theorem posteriorVarA_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ) :
    posteriorVarA R hR KE KA Y σ = fun rStar ↦
      KA rStar rStar -
        forceCrossCovA R hR KA Y rStar ⬝ᵥ
          ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ forceCrossCovA R hR KA Y rStar) := by rfl

@[simp]
theorem posteriorVarA_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (rStar : Set.Icc (0 : ℝ) R) :
    posteriorVarA R hR KE KA Y σ rStar =
      KA rStar rStar -
        forceCrossCovA R hR KA Y rStar ⬝ᵥ
          ((noisyForceCovMatrix R hR KE KA Y σ)⁻¹ *ᵥ forceCrossCovA R hR KA Y rStar) := by rfl

/-- Bridge expressing `posteriorMeanE` via `ProbabilityTheory.simpleKrigingPredMean`. -/
theorem posteriorMeanE_eq_simpleKrigingPredMean {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) (rStar : Set.Icc (0 : ℝ) R) :
    posteriorMeanE R hR KE KA Y σ residual rStar =
      ProbabilityTheory.simpleKrigingPredMean (noisyForceCovMatrix R hR KE KA Y σ)
        (Matrix.replicateRow (Fin 1) (forceCrossCovE R hR KE Y rStar)) residual 0 0 0 := by
  simp [posteriorMeanE_apply, ProbabilityTheory.simpleKrigingPredMean_apply, Matrix.mulVec,
    dotProduct]

/-- Bridge expressing `posteriorMeanA` via `ProbabilityTheory.simpleKrigingPredMean`. -/
theorem posteriorMeanA_eq_simpleKrigingPredMean {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) (rStar : Set.Icc (0 : ℝ) R) :
    posteriorMeanA R hR KE KA Y σ residual rStar =
      ProbabilityTheory.simpleKrigingPredMean (noisyForceCovMatrix R hR KE KA Y σ)
        (Matrix.replicateRow (Fin 1) (forceCrossCovA R hR KA Y rStar)) residual 0 0 0 := by
  simp [posteriorMeanA_apply, ProbabilityTheory.simpleKrigingPredMean_apply, Matrix.mulVec,
    dotProduct]

/-- Bridge expressing `posteriorVarE` via `ProbabilityTheory.simpleKrigingPredCov`. -/
theorem posteriorVarE_eq_simpleKrigingPredCov {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ) (rStar : Set.Icc (0 : ℝ) R) :
    posteriorVarE R hR KE KA Y σ rStar =
      ProbabilityTheory.simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ KE rStar rStar)
        (Matrix.replicateRow (Fin 1) (forceCrossCovE R hR KE Y rStar))
        (noisyForceCovMatrix R hR KE KA Y σ) 0 0 := by
  simp only [posteriorVarE_apply, ProbabilityTheory.simpleKrigingPredCov_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bridge expressing `posteriorVarA` via `ProbabilityTheory.simpleKrigingPredCov`. -/
theorem posteriorVarA_eq_simpleKrigingPredCov {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ) (rStar : Set.Icc (0 : ℝ) R) :
    posteriorVarA R hR KE KA Y σ rStar =
      ProbabilityTheory.simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ KA rStar rStar)
        (Matrix.replicateRow (Fin 1) (forceCrossCovA R hR KA Y rStar))
        (noisyForceCovMatrix R hR KE KA Y σ) 0 0 := by
  simp only [posteriorVarA_apply, ProbabilityTheory.simpleKrigingPredCov_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Papers.arxiv_2311_00902
