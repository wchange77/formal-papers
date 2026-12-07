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
public import Papers.arxiv_2311_00902.GaussianPrior
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Predictive Gaussian Posterior and Cholesky Learning Algorithm

This module formalizes the marginal and regular conditional distributions of partitioned jointly
Gaussian random vectors, the exact cross-covariance formulas between the second-order interaction
force field and the radial interaction kernels, the noiseless and noisy joint Gaussian laws for
trajectory residuals and point evaluations $\phi^E(r^*), \phi^A(r^*)$, Schur-complement
nonnegativity of the predictive posterior variances, the closed-form predictive Gaussian posterior
distributions and conditional expectations given noisy trajectory observations, and the exact
Cholesky solve identities for learning interaction kernels in `arXiv:2311.00902v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00902.hasLaw_fst_of_jointGaussian`,
  `Papers.arxiv_2311_00902.condDistrib_of_jointGaussian`: marginal and regular conditional
  distributions of partitioned jointly Gaussian random vectors.
* `Papers.arxiv_2311_00902.cov_interactionForceIcc_phiE`,
  `Papers.arxiv_2311_00902.cov_interactionForceIcc_phiE_erase`,
  `Papers.arxiv_2311_00902.cov_interactionForceIcc_phiA`,
  `Papers.arxiv_2311_00902.cov_interactionForceIcc_phiA_erase`: exact cross-covariance formulas
  between the interaction force field and $\phi^E(r^*), \phi^A(r^*)$ (`ms.tex:1979–1980`).
* `Papers.arxiv_2311_00902.hasLaw_force_and_phiE`,
  `Papers.arxiv_2311_00902.hasLaw_force_and_phiA`,
  `Papers.arxiv_2311_00902.hasLaw_residual_and_phiE`,
  `Papers.arxiv_2311_00902.hasLaw_residual_and_phiA`: joint Gaussian laws for noiseless forces
  and noisy trajectory residuals paired with $\phi^E(r^*), \phi^A(r^*)$
  (`ms.tex:760–769`, `1966–1975`, `1984–1993`).
* `Papers.arxiv_2311_00902.posteriorVarE_nonneg`,
  `Papers.arxiv_2311_00902.posteriorVarA_nonneg`,
  `Papers.arxiv_2311_00902.condDistrib_phiE_given_noisyTraj`,
  `Papers.arxiv_2311_00902.condDistrib_phiA_given_noisyTraj`,
  `Papers.arxiv_2311_00902.condDistrib_phiE_given_noisyTraj_unitMass`,
  `Papers.arxiv_2311_00902.condDistrib_phiA_given_noisyTraj_unitMass`,
  `Papers.arxiv_2311_00902.integral_condDistrib_phiE_given_noisyTraj`,
  `Papers.arxiv_2311_00902.integral_condDistrib_phiA_given_noisyTraj`,
  `Papers.arxiv_2311_00902.condExp_phiE_given_noisyTraj`,
  `Papers.arxiv_2311_00902.condExp_phiA_given_noisyTraj`: Schur-complement variance
  nonnegativity and predictive Gaussian posterior laws and conditional expectations.
* `Papers.arxiv_2311_00902.trajEquivFin`,
  `Papers.arxiv_2311_00902.noisyForceCholeskyFactor`,
  `Papers.arxiv_2311_00902.cholesky_posteriorMean_and_var_eq`,
  `Papers.arxiv_2311_00902.exists_cholesky_factor_noisyForceCovMatrix`: exact Cholesky posterior
  mean and variance identities and genuine lower-triangular positive-diagonal Cholesky factor.

## Source correspondence

* `ms.tex:758–809`.
* `ms.tex:1945–2001` (`\label{apd eq:estimated phi}`,
  `ms.tex:1979–1980`).
* `\label{lemma: conditioning Gaussian}` (`ms.tex:2400–2424`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00902

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix ENNReal

/-! ### Marginal and conditional distributions of jointly Gaussian random vectors -/

/-- Marginal distribution of the first block of a partitioned jointly Gaussian random vector
(`\label{lemma: conditioning Gaussian}`, `ms.tex:2400–2421`): if $(\mathbf{x}, \mathbf{y}) \sim
\mathcal{N}((\mu_{\mathbf{x}}, \mu_{\mathbf{y}}), \begin{bmatrix} A & C \\ C^\top & B
\end{bmatrix})$ with positive-semidefinite joint covariance, then $\mathbf{x} \sim
\mathcal{N}(\mu_{\mathbf{x}}, A)$. -/
theorem hasLaw_fst_of_jointGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    {μx : EuclideanSpace ℝ ι} {μy : EuclideanSpace ℝ κ}
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} {C : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks A C Cᵀ B).PosSemidef)
    (hXY : HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (X ω, Y ω))
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (μx, μy))
        (Matrix.fromBlocks A C Cᵀ B)) P) :
    HasLaw X (multivariateGaussian μx A) P := by
  let m := (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (μx, μy)
  let S := Matrix.fromBlocks A C Cᵀ B
  have hMap := TauCeti.Probability.map_comp_multivariateGaussian m hS (Sum.inl : ι → ι ⊕ κ)
  have hMean : (WithLp.toLp 2 fun i : ι ↦ m (Sum.inl i)) = μx := by ext i; rfl
  have hCov : S.submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  rw [hMean, hCov] at hMap
  have hProj : HasLaw
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ WithLp.toLp 2 fun i : ι ↦ z (Sum.inl i))
      (multivariateGaussian μx A) (multivariateGaussian m S) :=
    ⟨by fun_prop, hMap⟩
  convert hProj.comp hXY using 1
  ext ω i; rfl

/-- Regular conditional distribution of the first block given the second for a partitioned jointly
Gaussian random vector (`\label{lemma: conditioning Gaussian}`, `ms.tex:2400–2421`): when $B$ is
positive definite, $\mathbf{x} \mid \mathbf{y} \sim \mathcal{N}(\mu_{\mathbf{x}} +
C B^{-1}(\mathbf{y} - \mu_{\mathbf{y}}), A - C B^{-1} C^\top)$. -/
theorem condDistrib_of_jointGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    {μx : EuclideanSpace ℝ ι} {μy : EuclideanSpace ℝ κ}
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} {C : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks A C Cᵀ B).PosSemidef)
    (hB : B.PosDef)
    (hXY : HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (X ω, Y ω))
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (μx, μy))
        (Matrix.fromBlocks A C Cᵀ B)) P) :
    ProbabilityTheory.condDistrib X Y P =ᵐ[P.map Y] fun y ↦
      ProbabilityTheory.multivariateGaussian
        (μx + (C * B⁻¹).toEuclideanLin (y - μy))
        (A - C * B⁻¹ * Cᵀ) := by
  let Z := fun ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (X ω, Y ω)
  let m := (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (μx, μy)
  let S := Matrix.fromBlocks A C Cᵀ B
  have hS₂₂ : S.submatrix Sum.inr Sum.inr = B := by ext i j; rfl
  have hS₁₁ : S.submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  have hS₁₂ : S.submatrix Sum.inl Sum.inr = C := by ext i j; rfl
  have hS₂₁ : S.submatrix Sum.inr Sum.inl = Cᵀ := by ext i j; rfl
  have hPD₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hS₂₂ ▸ hB
  have hCond := TauCeti.Probability.condDistrib_multivariateGaussian Z m hXY hS
  have hFst : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) = X := by ext ω i; rfl
  have hSnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) = Y := by ext ω j; rfl
  rw [hFst, hSnd] at hCond
  filter_upwards [hCond] with y hy
  rw [hy, EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef m hPD₂₂,
    Matrix.gaussianCondCov_of_posDef hPD₂₂, hS₁₁, hS₁₂, hS₂₁, hS₂₂]
  have hm₁ : (EuclideanSpace.sumEquivProd m).1 = μx := by ext i; rfl
  have hm₂ : (EuclideanSpace.sumEquivProd m).2 = μy := by ext j; rfl
  rw [hm₁, hm₂]

/-! ### Cross-covariance identities between interaction forces and radial kernels -/

/-- Erased-sum form ($k \ne i$) of `forceCrossCovE` matching `ms.tex:1979`. -/
theorem forceCrossCovE_apply_erase {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    forceCrossCovE R hR KE Y rStar (m, l, i, a) = (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
      KE (pairDistIcc R hR (Y m l).1 i k) rStar * ((Y m l).1 k a - (Y m l).1 i a) := by
  rw [forceCrossCovE_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp

/-- Erased-sum form ($k \ne i$) of `forceCrossCovA` matching `ms.tex:1980`. -/
theorem forceCrossCovA_apply_erase {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    forceCrossCovA R hR KA Y rStar (m, l, i, a) = (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
      KA (pairDistIcc R hR (Y m l).1 i k) rStar * ((Y m l).2 k a - (Y m l).2 i a) := by
  rw [forceCrossCovA_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp

private theorem interactionForceIcc_coord {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) (i : Fin N) (a : Fin d) :
    interactionForceIcc R hR φE φA Y i a = (N : ℝ)⁻¹ * ∑ k : Fin N,
      (φE (pairDistIcc R hR Y.1 i k) * (Y.1 k a - Y.1 i a) +
        φA (pairDistIcc R hR Y.1 i k) * (Y.2 k a - Y.2 i a)) := by
  simp [interactionForceIcc_apply]

private theorem integral_interactionForceIcc_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : StateConfig d N) (i : Fin N) (a : Fin d) :
    (∫ ω, interactionForceIcc R hR (φE · ω) (φA · ω) Y i a ∂P) = 0 := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  simp_rw [interactionForceIcc_coord]
  have hSumInt : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ φE (pairDistIcc R hR Y.1 i k) ω * (Y.1 k a - Y.1 i a) +
        φA (pairDistIcc R hR Y.1 i k) ω * (Y.2 k a - Y.2 i a)) P := fun k _ ↦
    ((hGP.integrable_phiE _).mul_const _).add ((hGP.integrable_phiA _).mul_const _)
  rw [integral_const_mul, integral_finsetSum Finset.univ hSumInt]
  simp only [mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_add ((hGP.integrable_phiE _).mul_const _) ((hGP.integrable_phiA _).mul_const _),
    integral_mul_const, integral_mul_const, hIff.2.2.2.2.2.2.1, hIff.2.2.2.2.2.2.2.1]
  ring

private theorem cov_interactionForceIcc_scalar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : StateConfig d N) (i : Fin N) (a : Fin d)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) :
    cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) Y i a, ψ; P] =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (cov[φE (pairDistIcc R hR Y.1 i k), ψ; P] * (Y.1 k a - Y.1 i a) +
          cov[φA (pairDistIcc R hR Y.1 i k), ψ; P] * (Y.2 k a - Y.2 i a)) := by
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  simp_rw [interactionForceIcc_coord]
  rw [covariance_const_mul_left]
  have hTerm : ∀ k : Fin N, MemLp (fun ω ↦
      φE (pairDistIcc R hR Y.1 i k) ω * (Y.1 k a - Y.1 i a) +
        φA (pairDistIcc R hR Y.1 i k) ω * (Y.2 k a - Y.2 i a)) 2 P := fun k ↦
    ((hGP.memLp_phiE _).mul_const _).add ((hGP.memLp_phiA _).mul_const _)
  rw [covariance_fun_sum_left hTerm hψ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let r₁ := pairDistIcc R hR Y.1 i k
  change cov[(fun ω ↦ φE r₁ ω * (Y.1 k a - Y.1 i a)) +
      (fun ω ↦ φA r₁ ω * (Y.2 k a - Y.2 i a)), ψ; P] = _
  rw [covariance_add_left ((hGP.memLp_phiE r₁).mul_const _) ((hGP.memLp_phiA r₁).mul_const _) hψ,
    covariance_mul_const_left, covariance_mul_const_left]

/-- Cross-covariance between the $(m, l, i, a)$ coordinate of the interaction force field and
$\phi^E(r^*)$ under `IndepCenteredGPPrior` (`ms.tex:1979`). -/
theorem cov_interactionForceIcc_phiE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) i a, φE rStar; P] =
      forceCrossCovE R hR KE Y rStar (m, l, i, a) := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  rw [cov_interactionForceIcc_scalar hR hGP (Y m l) i a (hGP.memLp_phiE rStar),
    forceCrossCovE_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hAE : cov[φA (pairDistIcc R hR (Y m l).1 i k), φE rStar; P] = 0 := by
    rw [covariance_comm]; exact hGP.cov_phiE_phiA rStar _
  rw [hIff.2.2.2.2.2.2.2.2.1, hAE]
  ring

/-- Erased-sum form ($k \ne i$) of `cov_interactionForceIcc_phiE` matching `ms.tex:1979`. -/
theorem cov_interactionForceIcc_phiE_erase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) i a, φE rStar; P] =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
        KE (pairDistIcc R hR (Y m l).1 i k) rStar * ((Y m l).1 k a - (Y m l).1 i a) := by
  rw [cov_interactionForceIcc_phiE hR hGP, forceCrossCovE_apply_erase]

/-- Cross-covariance between the $(m, l, i, a)$ coordinate of the interaction force field and
$\phi^A(r^*)$ under `IndepCenteredGPPrior` (`ms.tex:1980`). -/
theorem cov_interactionForceIcc_phiA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) i a, φA rStar; P] =
      forceCrossCovA R hR KA Y rStar (m, l, i, a) := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  rw [cov_interactionForceIcc_scalar hR hGP (Y m l) i a (hGP.memLp_phiA rStar),
    forceCrossCovA_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hGP.cov_phiE_phiA, hIff.2.2.2.2.2.2.2.2.2]
  ring

/-- Erased-sum form ($k \ne i$) of `cov_interactionForceIcc_phiA` matching `ms.tex:1980`. -/
theorem cov_interactionForceIcc_phiA_erase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) i a, φA rStar; P] =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
        KA (pairDistIcc R hR (Y m l).1 i k) rStar * ((Y m l).2 k a - (Y m l).2 i a) := by
  rw [cov_interactionForceIcc_phiA hR hGP, forceCrossCovA_apply_erase]

/-! ### Joint Gaussian laws for trajectory residuals and kernel evaluations -/

private theorem exists_linear_restrict_force_and_eval {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (sel : ℝ × ℝ →ₗ[ℝ] ℝ) :
    ∃ (I : Finset (Set.Icc (0 : ℝ) R))
      (Lmap : ((I → ℝ) × (I → ℝ)) →L[ℝ] EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1)),
      ∀ (φE φA : Set.Icc (0 : ℝ) R → ℝ),
        Lmap (I.restrict φE, I.restrict φA) =
          (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
            (vecTraj (fun m l ↦ interactionForceIcc R hR φE φA (Y m l)),
              WithLp.toLp 2 fun _ : Fin 1 ↦ sel (φE rStar, φA rStar)) := by
  classical
  let I : Finset (Set.Icc (0 : ℝ) R) :=
    insert rStar (Finset.univ.image fun p : Fin M × Fin L × Fin N × Fin N ↦
      pairDistIcc R hR (Y p.1 p.2.1).1 p.2.2.1 p.2.2.2)
  have hrMem : rStar ∈ I := Finset.mem_insert_self _ _
  have hPairMem : ∀ (m : Fin M) (l : Fin L) (i k : Fin N),
      pairDistIcc R hR (Y m l).1 i k ∈ I := fun m l i k ↦
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(m, l, i, k), Finset.mem_univ _, rfl⟩)
  let Llin : ((I → ℝ) × (I → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) :=
    { toFun := fun u ↦ WithLp.toLp 2 (Sum.elim
        (fun idx : TrajIdx M L N d ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
          (u.1 ⟨pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 k,
              hPairMem idx.1 idx.2.1 idx.2.2.1 k⟩ *
            ((Y idx.1 idx.2.1).1 k idx.2.2.2 - (Y idx.1 idx.2.1).1 idx.2.2.1 idx.2.2.2) +
          u.2 ⟨pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 k,
              hPairMem idx.1 idx.2.1 idx.2.2.1 k⟩ *
            ((Y idx.1 idx.2.1).2 k idx.2.2.2 - (Y idx.1 idx.2.1).2 idx.2.2.1 idx.2.2.2)))
        (fun _ : Fin 1 ↦ sel (u.1 ⟨rStar, hrMem⟩, u.2 ⟨rStar, hrMem⟩)))
      map_add' := fun u v ↦ by
        ext (idx | _)
        · simp only [PiLp.add_apply, Sum.elim_inl, Prod.fst_add, Prod.snd_add, Pi.add_apply]
          rw [← mul_add, ← Finset.sum_add_distrib]
          exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
        · simp only [PiLp.add_apply, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Pi.add_apply]
          exact sel.map_add (u.1 ⟨rStar, hrMem⟩, u.2 ⟨rStar, hrMem⟩)
            (v.1 ⟨rStar, hrMem⟩, v.2 ⟨rStar, hrMem⟩)
      map_smul' := fun c u ↦ by
        ext (idx | _)
        · simp only [PiLp.smul_apply, Sum.elim_inl, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        · simp only [PiLp.smul_apply, Sum.elim_inr, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            RingHom.id_apply]
          exact sel.map_smul c (u.1 ⟨rStar, hrMem⟩, u.2 ⟨rStar, hrMem⟩) }
  refine ⟨I, Llin.toContinuousLinearMap, fun φE φA ↦ ?_⟩
  ext (⟨m, l, i, a⟩ | _)
  · simp [Llin, vecTraj_apply, interactionForceIcc_apply]
  · rfl

private theorem posSemidef_and_hasLaw_force_and_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (sel : ℝ × ℝ →ₗ[ℝ] ℝ) (ψ : Ω → ℝ) (crossCov : TrajIdx M L N d → ℝ) (kDiag : ℝ)
    (hψ : ∀ ω, ψ ω = sel (φE rStar ω, φA rStar ω))
    (hψ_int : ∫ ω, ψ ω ∂P = 0)
    (hψ_var : cov[ψ, ψ; P] = kDiag)
    (hCross : ∀ m l i a,
      cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) i a, ψ; P] =
        crossCov (m, l, i, a)) :
    let S := Matrix.fromBlocks
      (forceCovMatrix R hR KE KA Y)
      (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ crossCov idx)
      (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ crossCov idx)
      (Matrix.of fun (_ _ : Fin 1) ↦ kDiag)
    S.PosSemidef ∧
      HasLaw
        (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
          (vecTraj (fun m l ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l)),
            WithLp.toLp 2 fun _ : Fin 1 ↦ ψ ω))
        (multivariateGaussian 0 S) P := by
  intro S
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  obtain ⟨I, Lmap, hLmap⟩ := exists_linear_restrict_force_and_eval R hR Y rStar sel
  let W := fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
    (vecTraj (fun m l ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l)),
      WithLp.toLp 2 fun _ : Fin 1 ↦ ψ ω)
  have hW_eq : W = fun ω ↦ Lmap (I.restrict (φE · ω), I.restrict (φA · ω)) := by
    funext ω
    rw [hLmap (φE · ω) (φA · ω)]
    ext (idx | _)
    · rfl
    · exact hψ ω
  have hGauss : HasGaussianLaw W P := hW_eq ▸ hGP.hasGaussianLaw_linear I I Lmap
  refine hasLaw_multivariateGaussian_of_hasGaussianLaw hGauss ?_ ?_
  · rintro (⟨m, l, i, a⟩ | _)
    · simpa [W, vecTraj_apply] using integral_interactionForceIcc_coord hR hGP (Y m l) i a
    · simpa [W] using hψ_int
  · rintro (⟨m, l, i, a⟩ | _) (⟨m', l', j, b⟩ | _)
    · simpa [W, S, vecTraj_apply, forceCovMatrix_apply] using
        cov_interactionForceIcc_apply hR hGP (Y m l) (Y m' l') i j a b
    · simpa [W, S, vecTraj_apply] using hCross m l i a
    · rw [covariance_comm]
      simpa [W, S, vecTraj_apply] using hCross m' l' j b
    · simpa [W, S] using hψ_var

/-- Joint Gaussian prior distribution of $(\mathbf{f}_{\boldsymbol{\phi}}(\mathbb{Y}_M),
\phi^E(r^*))$ under `IndepCenteredGPPrior` (`ms.tex:1966–1975`). -/
theorem hasLaw_force_and_phiE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
        (vecTraj (fun m l ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l)),
          WithLp.toLp 2 fun _ : Fin 1 ↦ φE rStar ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks
          (forceCovMatrix R hR KE KA Y)
          (Matrix.of fun idx _ ↦ forceCrossCovE R hR KE Y rStar idx)
          (Matrix.of fun _ idx ↦ forceCrossCovE R hR KE Y rStar idx)
          (Matrix.of fun _ _ ↦ KE rStar rStar))) P := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  exact (posSemidef_and_hasLaw_force_and_eval hR hGP Y rStar (LinearMap.fst ℝ ℝ ℝ)
    (φE rStar) (forceCrossCovE R hR KE Y rStar) (KE rStar rStar)
    (fun _ ↦ rfl) (hIff.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.1 rStar rStar)
    (cov_interactionForceIcc_phiE hR hGP Y rStar)).2

/-- Joint Gaussian prior distribution of $(\mathbf{f}_{\boldsymbol{\phi}}(\mathbb{Y}_M),
\phi^A(r^*))$ under `IndepCenteredGPPrior` (`ms.tex:1966–1975`). -/
theorem hasLaw_force_and_phiA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
        (vecTraj (fun m l ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l)),
          WithLp.toLp 2 fun _ : Fin 1 ↦ φA rStar ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks
          (forceCovMatrix R hR KE KA Y)
          (Matrix.of fun idx _ ↦ forceCrossCovA R hR KA Y rStar idx)
          (Matrix.of fun _ idx ↦ forceCrossCovA R hR KA Y rStar idx)
          (Matrix.of fun _ _ ↦ KA rStar rStar))) P := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  exact (posSemidef_and_hasLaw_force_and_eval hR hGP Y rStar (LinearMap.snd ℝ ℝ ℝ)
    (φA rStar) (forceCrossCovA R hR KA Y rStar) (KA rStar rStar)
    (fun _ ↦ rfl) (hIff.2.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.2 rStar rStar)
    (cov_interactionForceIcc_phiA hR hGP Y rStar)).2

private theorem posSemidef_and_hasLaw_residual_and_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) (σ mMass : ℝ) (rStar : Set.Icc (0 : ℝ) R)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (sel : ℝ × ℝ →ₗ[ℝ] ℝ) (ψ : Ω → ℝ) (crossCov : TrajIdx M L N d → ℝ) (kDiag : ℝ)
    (hψ : ∀ ω, ψ ω = sel (φE rStar ω, φA rStar ω))
    (hψ_int : ∫ ω, ψ ω ∂P = 0)
    (hψ_var : cov[ψ, ψ; P] = kDiag)
    (hCross : ∀ m l i a,
      cov[fun ω ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) i a, ψ; P] =
        crossCov (m, l, i, a)) :
    let S := Matrix.fromBlocks
      (noisyForceCovMatrix R hR KE KA Y σ)
      (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ crossCov idx)
      (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ crossCov idx)
      (Matrix.of fun (_ _ : Fin 1) ↦ kDiag)
    (forceCovMatrix R hR KE KA Y).PosSemidef ∧ S.PosSemidef ∧
      HasLaw
        (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
          (vecTraj (fun m l ↦ mMass • Z m l ω) - vecTraj (fun m l ↦ Fα (Y m l)),
            WithLp.toLp 2 fun _ : Fin 1 ↦ ψ ω))
        (multivariateGaussian 0 S) P := by
  intro S
  have hProb : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  obtain ⟨hPriorPSD, hPriorLaw⟩ := posSemidef_and_hasLaw_force_and_eval hR hGP Y rStar sel ψ
    crossCov kDiag hψ hψ_int hψ_var hCross
  have hForcePSD : (forceCovMatrix R hR KE KA Y).PosSemidef := hPriorPSD.submatrix Sum.inl
  obtain ⟨I, Lmap, hLmap⟩ := exists_linear_restrict_force_and_eval R hR Y rStar sel
  let W_prior := fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
    (vecTraj (fun m l ↦ interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l)),
      WithLp.toLp 2 fun _ : Fin 1 ↦ ψ ω)
  have hW_prior_eq : W_prior = fun ω ↦ Lmap (I.restrict (φE · ω), I.restrict (φA · ω)) := by
    funext ω
    rw [hLmap (φE · ω) (φA · ω)]
    ext (idx | _)
    · rfl
    · exact hψ ω
  let E_vec := fun ω ↦ vecTraj (fun m l ↦ ε m l ω)
  have hE_law := hasLaw_vecTraj_noise hProb hε_law hε_iIndep
  let Mpad : Matrix (TrajIdx M L N d ⊕ Fin 1) (TrajIdx M L N d) ℝ :=
    Matrix.fromRows 1 0
  let W_noise := fun ω ↦ Mpad.toEuclideanLin (E_vec ω)
  let I_traj : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ := 1
  have hPSD_traj : ((σ ^ 2) • I_traj).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let D : Matrix (TrajIdx M L N d ⊕ Fin 1) (TrajIdx M L N d ⊕ Fin 1) ℝ :=
    Mpad * ((σ ^ 2) • I_traj) * Mpadᵀ
  have hD_PSD : D.PosSemidef := by
    simpa only [D, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPSD_traj.mul_mul_conjTranspose_same Mpad
  have hNoiseLaw : HasLaw W_noise (multivariateGaussian 0 D) P := by
    have hMap := TauCeti.Probability.map_affine_multivariateGaussian 0 hPSD_traj Mpad 0
    simp only [map_zero, add_zero] at hMap
    have hAff : HasLaw (fun x ↦ Mpad.toEuclideanLin x) (multivariateGaussian 0 D)
        (multivariateGaussian 0 ((σ ^ 2) • I_traj)) := ⟨by fun_prop, hMap⟩
    exact hAff.comp hE_law
  have hWN_indep : IndepFun W_prior W_noise P := by
    let gPrior : ((Set.Icc (0 : ℝ) R → ℝ) × (Set.Icc (0 : ℝ) R → ℝ)) →
        EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) :=
      fun pq ↦ Lmap (I.restrict pq.1, I.restrict pq.2)
    let Lflat : ((Fin M × Fin L) → EuclideanSpace ℝ (SnapIdx N d)) →ₗ[ℝ]
        EuclideanSpace ℝ (TrajIdx M L N d) :=
      { toFun := fun u ↦ WithLp.toLp 2 fun idx : TrajIdx M L N d ↦
          u (idx.1, idx.2.1) (idx.2.2.1, idx.2.2.2)
        map_add' := fun u v ↦ by ext idx; rfl
        map_smul' := fun c u ↦ by ext idx; rfl }
    have hgPrior : Measurable gPrior :=
      Lmap.continuous.measurable.comp
        (((Finset.measurable_restrict I).comp measurable_fst).prodMk
          ((Finset.measurable_restrict I).comp measurable_snd))
    have hgNoise : Measurable (Mpad.toEuclideanLin.toContinuousLinearMap ∘
        Lflat.toContinuousLinearMap) := by fun_prop
    convert hIndep.comp hgPrior hgNoise using 1
    · exact hW_prior_eq
    · ext ω u
      have hFlat : Lflat (fun p ↦ vecSnap (ε p.1 p.2 ω)) = E_vec ω := by
        ext ⟨m, l, i, a⟩; simp [Lflat, E_vec, vecTraj_apply, vecSnap_apply]
      simp [W_noise, hFlat]
  let W_res := fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
    (vecTraj (fun m l ↦ mMass • Z m l ω) - vecTraj (fun m l ↦ Fα (Y m l)),
      WithLp.toLp 2 fun _ : Fin 1 ↦ ψ ω)
  have hMpad_apply : ∀ e : EuclideanSpace ℝ (TrajIdx M L N d),
      (Mpad.toEuclideanLin e).ofLp = Sum.elim e.ofLp 0 := fun e ↦ by
    have h1 : (Mpad.toEuclideanLin e).ofLp = Mpad *ᵥ e.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Mpad e
    rw [h1, Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
  have hRes_eq : W_res = fun ω ↦ W_prior ω + W_noise ω := by
    funext ω
    ext (⟨m, l, i, a⟩ | k)
    · have h1 := congr_arg (fun v : PosConfig d N ↦ v i a) (hZ m l ω)
      have hNoise : (W_noise ω).ofLp (Sum.inl (m, l, i, a)) = ε m l ω i a := by
        change (Mpad.toEuclideanLin (E_vec ω)).ofLp (Sum.inl (m, l, i, a)) = _
        rw [hMpad_apply]; simp [E_vec, vecTraj_apply]
      have hPrior : (W_prior ω).ofLp (Sum.inl (m, l, i, a)) =
          interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) i a := by
        simp [W_prior, vecTraj_apply]
      have hLhs : (W_res ω).ofLp (Sum.inl (m, l, i, a)) =
          (mMass • Z m l ω) i a - Fα (Y m l) i a := by
        simp [W_res, vecTraj_apply]
      change (W_res ω).ofLp (Sum.inl (m, l, i, a)) =
        (W_prior ω).ofLp (Sum.inl (m, l, i, a)) + (W_noise ω).ofLp (Sum.inl (m, l, i, a))
      rw [hLhs, hPrior, hNoise]
      simp only [Pi.add_apply, PiLp.add_apply] at h1
      linarith
    · have hNoise : (W_noise ω).ofLp (Sum.inr k) = 0 := by
        change (Mpad.toEuclideanLin (E_vec ω)).ofLp (Sum.inr k) = 0
        rw [hMpad_apply]; rfl
      change ψ ω = ψ ω + (W_noise ω).ofLp (Sum.inr k)
      rw [hNoise, add_zero]
  have hRes_gauss : HasGaussianLaw W_res P :=
    hRes_eq ▸ iIndepFun.hasGaussianLaw_fun_add hPriorLaw.hasGaussianLaw
      hNoiseLaw.hasGaussianLaw hWN_indep
  have hMemP : ∀ u, MemLp (fun ω ↦ W_prior ω u) 2 P := fun u ↦
    (hPriorLaw.hasGaussianLaw.map_fun (EuclideanSpace.proj u)).memLp_two
  have hMemN : ∀ u, MemLp (fun ω ↦ W_noise ω u) 2 P := fun u ↦
    (hNoiseLaw.hasGaussianLaw.map_fun (EuclideanSpace.proj u)).memLp_two
  have hMain := hasLaw_multivariateGaussian_of_hasGaussianLaw (μ := 0) (S := S) hRes_gauss ?_ ?_
  · exact ⟨hForcePSD, hMain.1, hMain.2⟩
  · intro u
    have hPr : Measurable (fun z : EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) ↦ z u) := by
      fun_prop
    have hCoord : (fun ω ↦ W_res ω u) = fun ω ↦ W_prior ω u + W_noise ω u :=
      funext fun ω ↦ by rw [hRes_eq]; rfl
    have hIntP : ∫ ω, W_prior ω u ∂P = 0 := by
      change ∫ ω, ((fun z : EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) ↦ z u) ∘ W_prior) ω ∂P = 0
      rw [hPriorLaw.integral_comp hPr.aestronglyMeasurable,
        TauCeti.Probability.integral_eval_multivariateGaussian]
      simp
    have hIntN : ∫ ω, W_noise ω u ∂P = 0 := by
      change ∫ ω, ((fun z : EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) ↦ z u) ∘ W_noise) ω ∂P = 0
      rw [hNoiseLaw.integral_comp hPr.aestronglyMeasurable,
        TauCeti.Probability.integral_eval_multivariateGaussian]
      simp
    rw [hCoord, integral_add ((hMemP u).integrable one_le_two) ((hMemN u).integrable one_le_two),
      hIntP, hIntN]
    simp
  · intro u v
    have hPrU : Measurable (fun z : EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) ↦ z u) := by
      fun_prop
    have hPrV : Measurable (fun z : EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) ↦ z v) := by
      fun_prop
    have hCU : (fun ω ↦ W_res ω u) = fun ω ↦ W_prior ω u + W_noise ω u :=
      funext fun ω ↦ by rw [hRes_eq]; rfl
    have hCV : (fun ω ↦ W_res ω v) = fun ω ↦ W_prior ω v + W_noise ω v :=
      funext fun ω ↦ by rw [hRes_eq]; rfl
    rw [hCU, hCV]
    have hAddCov : cov[fun ω ↦ W_prior ω u + W_noise ω u,
        fun ω ↦ W_prior ω v + W_noise ω v; P] =
        (cov[fun ω ↦ W_prior ω u, fun ω ↦ W_prior ω v; P] +
          cov[fun ω ↦ W_prior ω u, fun ω ↦ W_noise ω v; P]) +
        (cov[fun ω ↦ W_noise ω u, fun ω ↦ W_prior ω v; P] +
          cov[fun ω ↦ W_noise ω u, fun ω ↦ W_noise ω v; P]) := by
      change cov[(fun ω ↦ W_prior ω u) + (fun ω ↦ W_noise ω u),
        (fun ω ↦ W_prior ω v) + (fun ω ↦ W_noise ω v); P] = _
      rw [covariance_add_left (hMemP u) (hMemN u) ((hMemP v).add (hMemN v)),
        covariance_add_right (hMemP u) (hMemP v) (hMemN v),
        covariance_add_right (hMemN u) (hMemP v) (hMemN v)]
    have hCross₁ : cov[fun ω ↦ W_prior ω u, fun ω ↦ W_noise ω v; P] = 0 :=
      (hWN_indep.comp hPrU hPrV).covariance_eq_zero (hMemP u) (hMemN v)
    have hCross₂ : cov[fun ω ↦ W_noise ω u, fun ω ↦ W_prior ω v; P] = 0 :=
      (hWN_indep.symm.comp hPrU hPrV).covariance_eq_zero (hMemN u) (hMemP v)
    have hCovP : cov[fun ω ↦ W_prior ω u, fun ω ↦ W_prior ω v; P] =
        (Matrix.fromBlocks (forceCovMatrix R hR KE KA Y)
          (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ crossCov idx)
          (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ crossCov idx)
          (Matrix.of fun (_ _ : Fin 1) ↦ kDiag)) u v :=
      (hPriorLaw.covariance_fun_comp hPrU.aemeasurable hPrV.aemeasurable).trans
        (covariance_eval_multivariateGaussian hPriorPSD u v)
    have hCovN : cov[fun ω ↦ W_noise ω u, fun ω ↦ W_noise ω v; P] = D u v :=
      (hNoiseLaw.covariance_fun_comp hPrU.aemeasurable hPrV.aemeasurable).trans
        (covariance_eval_multivariateGaussian hD_PSD u v)
    rw [hAddCov, hCross₁, hCross₂, hCovP, hCovN]
    rcases u with p | p <;> rcases v with q | q
    · by_cases hpq : p = q <;>
        simp [S, D, Mpad, I_traj, hpq, eq_comm, noisyForceCovMatrix_apply]
    · simp [S, D, Mpad, I_traj]
    · simp [S, D, Mpad, I_traj]
    · simp [S, D, Mpad, I_traj]

/-- Joint Gaussian law of the noisy trajectory residual $\mathbf{m}\mathbb{Z}_{\sigma^2, M} -
F_{\boldsymbol{\alpha}}(\mathbb{Y}_M)$ and $\phi^E(r^*)$ (`ms.tex:760–769`, `1984–1993`). -/
theorem hasLaw_residual_and_phiE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) (σ mMass : ℝ) (rStar : Set.Icc (0 : ℝ) R)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
        (vecTraj (fun m l ↦ mMass • Z m l ω) - vecTraj (fun m l ↦ Fα (Y m l)),
          WithLp.toLp 2 fun _ : Fin 1 ↦ φE rStar ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks
          (noisyForceCovMatrix R hR KE KA Y σ)
          (Matrix.of fun idx _ ↦ forceCrossCovE R hR KE Y rStar idx)
          (Matrix.of fun _ idx ↦ forceCrossCovE R hR KE Y rStar idx)
          (Matrix.of fun _ _ ↦ KE rStar rStar))) P := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  exact (posSemidef_and_hasLaw_residual_and_eval hR hGP Fα Y σ mMass rStar
    hε_law hε_iIndep hIndep hZ (LinearMap.fst ℝ ℝ ℝ) (φE rStar)
    (forceCrossCovE R hR KE Y rStar) (KE rStar rStar) (fun _ ↦ rfl)
    (hIff.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.1 rStar rStar)
    (cov_interactionForceIcc_phiE hR hGP Y rStar)).2.2

/-- Joint Gaussian law of the noisy trajectory residual $\mathbf{m}\mathbb{Z}_{\sigma^2, M} -
F_{\boldsymbol{\alpha}}(\mathbb{Y}_M)$ and $\phi^A(r^*)$ (`ms.tex:760–769`, `1984–1993`). -/
theorem hasLaw_residual_and_phiA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) (σ mMass : ℝ) (rStar : Set.Icc (0 : ℝ) R)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
        (vecTraj (fun m l ↦ mMass • Z m l ω) - vecTraj (fun m l ↦ Fα (Y m l)),
          WithLp.toLp 2 fun _ : Fin 1 ↦ φA rStar ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks
          (noisyForceCovMatrix R hR KE KA Y σ)
          (Matrix.of fun idx _ ↦ forceCrossCovA R hR KA Y rStar idx)
          (Matrix.of fun _ idx ↦ forceCrossCovA R hR KA Y rStar idx)
          (Matrix.of fun _ _ ↦ KA rStar rStar))) P := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  exact (posSemidef_and_hasLaw_residual_and_eval hR hGP Fα Y σ mMass rStar
    hε_law hε_iIndep hIndep hZ (LinearMap.snd ℝ ℝ ℝ) (φA rStar)
    (forceCrossCovA R hR KA Y rStar) (KA rStar rStar) (fun _ ↦ rfl)
    (hIff.2.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.2 rStar rStar)
    (cov_interactionForceIcc_phiA hR hGP Y rStar)).2.2

/-! ### Schur-complement variance nonnegativity and predictive Gaussian posteriors -/

private theorem schur_diag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (c : ι → ℝ) (k : ℝ) :
    (Matrix.of (fun _ _ : Fin 1 ↦ k) -
      Matrix.of (fun (_ : Fin 1) (idx : ι) ↦ c idx) * B⁻¹ *
        (Matrix.of (fun (_ : Fin 1) (idx : ι) ↦ c idx))ᵀ) 0 0 =
      k - c ⬝ᵥ (B⁻¹ *ᵥ c) := by
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private theorem posSemidef_schur_fin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {c : ι → ℝ} {k : ℝ}
    (hJoint : (Matrix.fromBlocks B (Matrix.of fun (idx : ι) (_ : Fin 1) ↦ c idx)
      (Matrix.of fun (_ : Fin 1) (idx : ι) ↦ c idx) (Matrix.of fun (_ _ : Fin 1) ↦ k)).PosSemidef)
    (hB : B.PosDef) :
    (Matrix.of (fun _ _ : Fin 1 ↦ k) -
      Matrix.of (fun (_ : Fin 1) (idx : ι) ↦ c idx) * B⁻¹ *
        (Matrix.of (fun (_ : Fin 1) (idx : ι) ↦ c idx))ᵀ).PosSemidef := by
  let C : Matrix (Fin 1) ι ℝ := Matrix.of fun _ idx ↦ c idx
  let S_swap : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ k) C Cᵀ B
  have hSwapEq : S_swap = (Matrix.fromBlocks B (Matrix.of fun (idx : ι) (_ : Fin 1) ↦ c idx)
      (Matrix.of fun (_ : Fin 1) (idx : ι) ↦ c idx)
      (Matrix.of fun (_ _ : Fin 1) ↦ k)).submatrix Sum.swap Sum.swap := by
    ext (_ | _) (_ | _) <;> rfl
  have hSwapPSD : S_swap.PosSemidef := hSwapEq ▸ hJoint.submatrix Sum.swap
  have hS₂₂ : S_swap.submatrix Sum.inr Sum.inr = B := by ext i j; rfl
  have hCondPSD : S_swap.gaussianCondCov.PosSemidef := hSwapPSD.gaussianCondCov
  have hCondEq : S_swap.gaussianCondCov =
      Matrix.of (fun _ _ : Fin 1 ↦ k) - C * B⁻¹ * Cᵀ := by
    rw [Matrix.gaussianCondCov_of_posDef (hS₂₂ ▸ hB), hS₂₂]
    rfl
  rwa [hCondEq] at hCondPSD

private theorem posSemidef_noisyJoint_of_prior {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ) (rStar : Set.Icc (0 : ℝ) R) :
    (Matrix.fromBlocks (noisyForceCovMatrix R hR KE KA Y σ)
        (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ forceCrossCovE R hR KE Y rStar idx)
        (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ forceCrossCovE R hR KE Y rStar idx)
        (Matrix.of fun (_ _ : Fin 1) ↦ KE rStar rStar)).PosSemidef ∧
      (Matrix.fromBlocks (noisyForceCovMatrix R hR KE KA Y σ)
        (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ forceCrossCovA R hR KA Y rStar idx)
        (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ forceCrossCovA R hR KA Y rStar idx)
        (Matrix.of fun (_ _ : Fin 1) ↦ KA rStar rStar)).PosSemidef := by
  obtain ⟨Ω, _, _, P, φE, φA, hGP⟩ := exists_indepCenteredGPPrior hR hKE hKA
  have hIff := indepCenteredGPPrior_iff.mp hGP
  have hPriorE := (posSemidef_and_hasLaw_force_and_eval hR hGP Y rStar (LinearMap.fst ℝ ℝ ℝ)
    (φE rStar) (forceCrossCovE R hR KE Y rStar) (KE rStar rStar)
    (fun _ ↦ rfl) (hIff.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.1 rStar rStar)
    (cov_interactionForceIcc_phiE hR hGP Y rStar)).1
  have hPriorA := (posSemidef_and_hasLaw_force_and_eval hR hGP Y rStar (LinearMap.snd ℝ ℝ ℝ)
    (φA rStar) (forceCrossCovA R hR KA Y rStar) (KA rStar rStar)
    (fun _ ↦ rfl) (hIff.2.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.2 rStar rStar)
    (cov_interactionForceIcc_phiA hR hGP Y rStar)).1
  let D : Matrix (TrajIdx M L N d ⊕ Fin 1) (TrajIdx M L N d ⊕ Fin 1) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ : TrajIdx M L N d ↦ σ ^ 2) (fun _ : Fin 1 ↦ (0 : ℝ)))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun x ↦ by
    cases x <;> simp [sq_nonneg]
  have hAdd : ∀ (c : TrajIdx M L N d → ℝ) (k : ℝ),
      Matrix.fromBlocks (forceCovMatrix R hR KE KA Y)
          (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ c idx)
          (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ c idx)
          (Matrix.of fun (_ _ : Fin 1) ↦ k) + D =
        Matrix.fromBlocks (noisyForceCovMatrix R hR KE KA Y σ)
          (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ c idx)
          (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ c idx)
          (Matrix.of fun (_ _ : Fin 1) ↦ k) := fun c k ↦ by
    ext (p | p) (q | q)
    · by_cases hpq : p = q <;> simp [D, hpq, noisyForceCovMatrix_apply]
    · simp [D]
    · simp [D]
    · by_cases hpq : p = q <;> simp [D, hpq]
  exact ⟨hAdd _ _ ▸ hPriorE.add hD, hAdd _ _ ▸ hPriorA.add hD⟩

/-- Nonnegativity of the predictive posterior variance `posteriorVarE` for positive-semidefinite
kernels $K^E, K^A$ and $\sigma \ne 0$ via the Schur complement. -/
theorem posteriorVarE_nonneg {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    (rStar : Set.Icc (0 : ℝ) R) :
    0 ≤ posteriorVarE R hR KE KA Y σ rStar := by
  have hJoint := (posSemidef_noisyJoint_of_prior hR hKE hKA Y σ rStar).1
  have hB := posDef_noisyForceCovMatrix R hR hKE hKA Y hσ
  have hDiag := (posSemidef_schur_fin_one hJoint hB).diag_nonneg (i := 0)
  rwa [schur_diag_eq, ← posteriorVarE_apply] at hDiag

/-- Nonnegativity of the predictive posterior variance `posteriorVarA` for positive-semidefinite
kernels $K^E, K^A$ and $\sigma \ne 0$ via the Schur complement. -/
theorem posteriorVarA_nonneg {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    (rStar : Set.Icc (0 : ℝ) R) :
    0 ≤ posteriorVarA R hR KE KA Y σ rStar := by
  have hJoint := (posSemidef_noisyJoint_of_prior hR hKE hKA Y σ rStar).2
  have hB := posDef_noisyForceCovMatrix R hR hKE hKA Y hσ
  have hDiag := (posSemidef_schur_fin_one hJoint hB).diag_nonneg (i := 0)
  rwa [schur_diag_eq, ← posteriorVarA_apply] at hDiag

private theorem condDistrib_scalar_given_noisyTraj {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0) (mMass : ℝ)
    (Z : Fin M → Fin L → Ω → PosConfig d N)
    (ψ : Ω → ℝ) (crossCov : TrajIdx M L N d → ℝ) (kDiag : ℝ)
    (hForcePSD : (forceCovMatrix R hR KE KA Y).PosSemidef)
    (hJointPSD : (Matrix.fromBlocks
      (noisyForceCovMatrix R hR KE KA Y σ)
      (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ crossCov idx)
      (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ crossCov idx)
      (Matrix.of fun (_ _ : Fin 1) ↦ kDiag)).PosSemidef)
    (hResLaw : HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := TrajIdx M L N d) (κ := Fin 1)).symm
        (vecTraj (fun m l ↦ mMass • Z m l ω) - vecTraj (fun m l ↦ Fα (Y m l)),
          WithLp.toLp 2 fun _ : Fin 1 ↦ ψ ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks
          (noisyForceCovMatrix R hR KE KA Y σ)
          (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ crossCov idx)
          (Matrix.of fun (_ : Fin 1) (idx : TrajIdx M L N d) ↦ crossCov idx)
          (Matrix.of fun (_ _ : Fin 1) ↦ kDiag))) P) :
    let Zscaled := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
    let B := noisyForceCovMatrix R hR KE KA Y σ
    ProbabilityTheory.condDistrib ψ Zscaled P =ᵐ[P.map Zscaled] fun z ↦
      ProbabilityTheory.gaussianReal
        (crossCov ⬝ᵥ (B⁻¹ *ᵥ fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx))
        (Real.toNNReal (kDiag - crossCov ⬝ᵥ (B⁻¹ *ᵥ crossCov))) := by
  intro Zscaled B
  let μ := vecTraj fun m l ↦ Fα (Y m l)
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ kDiag
  let C : Matrix (Fin 1) (TrajIdx M L N d) ℝ := Matrix.of fun _ idx ↦ crossCov idx
  let S := Matrix.fromBlocks B
    (Matrix.of fun (idx : TrajIdx M L N d) (_ : Fin 1) ↦ crossCov idx) C A
  let S_swap := Matrix.fromBlocks A C Cᵀ B
  have hB : B.PosDef := by
    have hEq : B = forceCovMatrix R hR KE KA Y + (σ ^ 2) • 1 :=
      noisyForceCovMatrix_def R hR KE KA Y σ
    rw [hEq]
    exact Matrix.PosDef.posSemidef_add hForcePSD (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ))
  have hSwapEq : S_swap = S.submatrix Sum.swap Sum.swap := by
    ext (_ | _) (_ | _) <;> rfl
  have hSwapPSD : S_swap.PosSemidef := hSwapEq ▸ hJointPSD.submatrix Sum.swap
  let Lswap : Matrix (Fin 1 ⊕ TrajIdx M L N d) (TrajIdx M L N d ⊕ Fin 1) ℝ :=
    (1 : Matrix (TrajIdx M L N d ⊕ Fin 1) (TrajIdx M L N d ⊕ Fin 1) ℝ).submatrix Sum.swap id
  let cShift := (EuclideanSpace.sumEquivProd (ι := Fin 1) (κ := TrajIdx M L N d)).symm (0, μ)
  have hLswap_apply : ∀ x : EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1),
      Lswap.toEuclideanLin x = WithLp.toLp 2 fun u ↦ x (Sum.swap u) := fun x ↦ by
    ext u; simp [Lswap, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hLswap_cov : Lswap * S * Lswapᵀ = S_swap := by
    rw [hSwapEq]; ext u v; simp [Lswap, Matrix.mul_apply, Matrix.one_apply]
  have hMapAff := TauCeti.Probability.map_affine_multivariateGaussian 0 hJointPSD Lswap cShift
  simp only [map_zero, zero_add] at hMapAff
  rw [hLswap_cov] at hMapAff
  let X₁ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ ψ ω
  have hAffLaw : HasLaw
      (fun x : EuclideanSpace ℝ (TrajIdx M L N d ⊕ Fin 1) ↦ Lswap.toEuclideanLin x + cShift)
      (multivariateGaussian cShift S_swap) (multivariateGaussian 0 S) :=
    ⟨by fun_prop, hMapAff⟩
  have hXZLaw : HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd (ι := Fin 1) (κ := TrajIdx M L N d)).symm
        (X₁ ω, Zscaled ω))
      (multivariateGaussian cShift S_swap) P := by
    convert hAffLaw.comp hResLaw using 1
    ext ω (k | idx)
    · simp [hLswap_apply, cShift, X₁]
    · simp [hLswap_apply, cShift, Zscaled, μ]
  have hCondVec := condDistrib_of_jointGaussian hSwapPSD hB hXZLaw
  have hX₁_meas : AEMeasurable X₁ P :=
    (hasLaw_fst_of_jointGaussian hSwapPSD hXZLaw).aemeasurable
  have hZ_meas : AEMeasurable Zscaled P := by
    have hSndMeas : Measurable
        (fun w : EuclideanSpace ℝ (Fin 1 ⊕ TrajIdx M L N d) ↦
          (EuclideanSpace.sumEquivProd w).2) := by fun_prop
    exact hSndMeas.comp_aemeasurable hXZLaw.aemeasurable
  let ev₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u 0
  have hev₀ : Measurable ev₀ := by fun_prop
  have hComp := ProbabilityTheory.condDistrib_comp hZ_meas hX₁_meas hev₀
  have hEvEq : ev₀ ∘ X₁ = ψ := rfl
  rw [hEvEq] at hComp
  have hSchurPSD : (A - C * B⁻¹ * Cᵀ).PosSemidef := posSemidef_schur_fin_one hJointPSD hB
  filter_upwards [hComp, hCondVec] with z hz₁ hz₂
  rw [hz₁, ProbabilityTheory.Kernel.map_apply _ hev₀, hz₂,
    (ProbabilityTheory.measurePreserving_eval_multivariateGaussian hSchurPSD (i := 0)).map_eq]
  congr 1
  · have hLin :
        (((C * B⁻¹).toEuclideanLin (z - μ)).ofLp) = (C * B⁻¹) *ᵥ (z - μ).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (C * B⁻¹) (z - μ)
    change ((0 : EuclideanSpace ℝ (Fin 1)) + (C * B⁻¹).toEuclideanLin (z - μ)).ofLp 0 = _
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply, zero_add, hLin,
      ← Matrix.mulVec_mulVec]
    rfl
  · exact congr_arg Real.toNNReal (schur_diag_eq B crossCov kDiag)

/-- Predictive Gaussian posterior distribution of $\phi^E(r^*)$ given noisy second-order
trajectory observations (`\label{eq:estimated phi}`, `ms.tex:772–783`,
`1948–2001`). -/
theorem condDistrib_phiE_given_noisyTraj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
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
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zscaled := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
    ProbabilityTheory.condDistrib (φE rStar) Zscaled P =ᵐ[P.map Zscaled] fun z ↦
      ProbabilityTheory.gaussianReal
        (posteriorMeanE R hR KE KA Y σ
          (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar)
        (Real.toNNReal (posteriorVarE R hR KE KA Y σ rStar)) := by
  intro Zscaled
  simp_rw [posteriorMeanE_apply, posteriorVarE_apply]
  have hIff := indepCenteredGPPrior_iff.mp hGP
  obtain ⟨hForcePSD, hJointPSD, hResLaw⟩ :=
    posSemidef_and_hasLaw_residual_and_eval hR hGP Fα Y σ mMass rStar
      hε_law hε_iIndep hIndep hZ (LinearMap.fst ℝ ℝ ℝ) (φE rStar)
      (forceCrossCovE R hR KE Y rStar) (KE rStar rStar) (fun _ ↦ rfl)
      (hIff.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.1 rStar rStar)
      (cov_interactionForceIcc_phiE hR hGP Y rStar)
  exact condDistrib_scalar_given_noisyTraj P hR Fα Y hσ mMass Z (φE rStar)
    (forceCrossCovE R hR KE Y rStar) (KE rStar rStar) hForcePSD hJointPSD hResLaw

/-- Predictive Gaussian posterior distribution of $\phi^A(r^*)$ given noisy second-order
trajectory observations (`\label{eq:estimated phi}`, `ms.tex:772–783`,
`1948–2001`). -/
theorem condDistrib_phiA_given_noisyTraj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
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
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zscaled := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
    ProbabilityTheory.condDistrib (φA rStar) Zscaled P =ᵐ[P.map Zscaled] fun z ↦
      ProbabilityTheory.gaussianReal
        (posteriorMeanA R hR KE KA Y σ
          (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar)
        (Real.toNNReal (posteriorVarA R hR KE KA Y σ rStar)) := by
  intro Zscaled
  simp_rw [posteriorMeanA_apply, posteriorVarA_apply]
  have hIff := indepCenteredGPPrior_iff.mp hGP
  obtain ⟨hForcePSD, hJointPSD, hResLaw⟩ :=
    posSemidef_and_hasLaw_residual_and_eval hR hGP Fα Y σ mMass rStar
      hε_law hε_iIndep hIndep hZ (LinearMap.snd ℝ ℝ ℝ) (φA rStar)
      (forceCrossCovA R hR KA Y rStar) (KA rStar rStar) (fun _ ↦ rfl)
      (hIff.2.2.2.2.2.2.2.1 rStar) (hIff.2.2.2.2.2.2.2.2.2 rStar rStar)
      (cov_interactionForceIcc_phiA hR hGP Y rStar)
  exact condDistrib_scalar_given_noisyTraj P hR Fα Y hσ mMass Z (φA rStar)
    (forceCrossCovA R hR KA Y rStar) (KA rStar rStar) hForcePSD hJointPSD hResLaw

/-- Unit-mass (`mMass = 1`) specialization of `condDistrib_phiE_given_noisyTraj` conditioning
directly on `fun ω ↦ vecTraj (Z · · ω)`. -/
theorem condDistrib_phiE_given_noisyTraj_unitMass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zvec := fun ω ↦ vecTraj (fun m l ↦ Z m l ω)
    ProbabilityTheory.condDistrib (φE rStar) Zvec P =ᵐ[P.map Zvec] fun z ↦
      ProbabilityTheory.gaussianReal
        (posteriorMeanE R hR KE KA Y σ
          (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar)
        (Real.toNNReal (posteriorVarE R hR KE KA Y σ rStar)) := by
  simpa only [one_smul] using
    condDistrib_phiE_given_noisyTraj hR hGP Fα Y hσ 1 hε_law hε_iIndep hIndep
      (fun m l ω ↦ by simpa only [one_smul] using hZ m l ω) rStar

/-- Unit-mass (`mMass = 1`) specialization of `condDistrib_phiA_given_noisyTraj` conditioning
directly on `fun ω ↦ vecTraj (Z · · ω)`. -/
theorem condDistrib_phiA_given_noisyTraj_unitMass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zvec := fun ω ↦ vecTraj (fun m l ↦ Z m l ω)
    ProbabilityTheory.condDistrib (φA rStar) Zvec P =ᵐ[P.map Zvec] fun z ↦
      ProbabilityTheory.gaussianReal
        (posteriorMeanA R hR KE KA Y σ
          (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar)
        (Real.toNNReal (posteriorVarA R hR KE KA Y σ rStar)) := by
  simpa only [one_smul] using
    condDistrib_phiA_given_noisyTraj hR hGP Fα Y hσ 1 hε_law hε_iIndep hIndep
      (fun m l ω ↦ by simpa only [one_smul] using hZ m l ω) rStar

/-- Almost-everywhere posterior mean identity for the regular conditional distribution of
$\phi^E(r^*)$ given noisy trajectory observations. -/
theorem integral_condDistrib_phiE_given_noisyTraj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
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
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zscaled := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
    ∀ᵐ z ∂P.map Zscaled,
      (∫ x, x ∂ProbabilityTheory.condDistrib (φE rStar) Zscaled P z) =
        posteriorMeanE R hR KE KA Y σ
          (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar := by
  filter_upwards [condDistrib_phiE_given_noisyTraj hR hGP Fα Y hσ mMass hε_law hε_iIndep hIndep
    hZ rStar] with z hz
  rw [hz, integral_id_gaussianReal]

/-- Almost-everywhere posterior mean identity for the regular conditional distribution of
$\phi^A(r^*)$ given noisy trajectory observations. -/
theorem integral_condDistrib_phiA_given_noisyTraj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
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
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zscaled := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
    ∀ᵐ z ∂P.map Zscaled,
      (∫ x, x ∂ProbabilityTheory.condDistrib (φA rStar) Zscaled P z) =
        posteriorMeanA R hR KE KA Y σ
          (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar := by
  filter_upwards [condDistrib_phiA_given_noisyTraj hR hGP Fα Y hσ mMass hε_law hε_iIndep hIndep
    hZ rStar] with z hz
  rw [hz, integral_id_gaussianReal]

private theorem measurable_vecTraj_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) (mMass : ℝ)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_meas : ∀ m l, Measurable (fun ω ↦ vecSnap (ε m l ω)))
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω) :
    Measurable (fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)) := by
  have hIff := indepCenteredGPPrior_iff.mp hGP
  refine (EuclideanSpace.equiv (TrajIdx M L N d) ℝ).symm.continuous.measurable.comp ?_
  rw [measurable_pi_iff]
  rintro ⟨m, l, i, a⟩
  have hEq : (fun ω ↦ (vecTraj (fun m' l' ↦ mMass • Z m' l' ω)).ofLp (m, l, i, a)) =
      fun ω ↦ Fα (Y m l) i a +
        (N : ℝ)⁻¹ * (∑ k : Fin N,
          (φE (pairDistIcc R hR (Y m l).1 i k) ω * ((Y m l).1 k a - (Y m l).1 i a) +
            φA (pairDistIcc R hR (Y m l).1 i k) ω * ((Y m l).2 k a - (Y m l).2 i a))) +
        (vecSnap (ε m l ω)).ofLp (i, a) := by
    funext ω
    have h1 := congr_arg (fun v : PosConfig d N ↦ v i a) (hZ m l ω)
    simpa [vecTraj_apply, vecSnap_apply, interactionForceIcc_apply] using h1
  rw [hEq]
  have hMeasSum : Measurable fun ω ↦ ∑ k : Fin N,
      (φE (pairDistIcc R hR (Y m l).1 i k) ω * ((Y m l).1 k a - (Y m l).1 i a) +
        φA (pairDistIcc R hR (Y m l).1 i k) ω * ((Y m l).2 k a - (Y m l).2 i a)) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      ((hIff.2.2.2.1 _).mul_const _).add ((hIff.2.2.2.2.1 _).mul_const _)
  have hSnapMeas : Measurable
      (fun v : EuclideanSpace ℝ (SnapIdx N d) ↦ v.ofLp (i, a)) := by fun_prop
  exact (measurable_const.add (hMeasSum.const_mul _)).add (hSnapMeas.comp (hε_meas m l))

/-- Conditional expectation identity $P[\phi^E(r^*) \mid \mathbf{m}\mathbb{Z}_{\sigma^2, M}] =
\bar{\phi}^E(r^*)$ almost everywhere.
-/
theorem condExp_phiE_given_noisyTraj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0) (mMass : ℝ)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_meas : ∀ m l, Measurable (fun ω ↦ vecSnap (ε m l ω)))
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zscaled := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
    P[φE rStar | MeasurableSpace.comap Zscaled inferInstance] =ᵐ[P] fun ω ↦
      posteriorMeanE R hR KE KA Y σ
        (fun idx ↦ Zscaled ω idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar := by
  intro Zscaled
  have hMeasZ : Measurable Zscaled := measurable_vecTraj_scaled hR hGP Fα Y mMass hε_meas hZ
  have hCondExp := ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hMeasZ
    (hGP.integrable_phiE rStar)
  have hInt := ae_of_ae_map hMeasZ.aemeasurable
    (integral_condDistrib_phiE_given_noisyTraj hR hGP Fα Y hσ mMass hε_law hε_iIndep hIndep
      hZ rStar)
  exact hCondExp.trans hInt

/-- Conditional expectation identity $P[\phi^A(r^*) \mid \mathbf{m}\mathbb{Z}_{\sigma^2, M}] =
\bar{\phi}^A(r^*)$ almost everywhere.
-/
theorem condExp_phiA_given_noisyTraj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M L N d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    {φE φA : Set.Icc (0 : ℝ) R → Ω → ℝ}
    (hGP : IndepCenteredGPPrior P R KE KA φE φA)
    (Fα : StateConfig d N → PosConfig d N)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0) (mMass : ℝ)
    {ε Z : Fin M → Fin L → Ω → PosConfig d N}
    (hε_meas : ∀ m l, Measurable (fun ω ↦ vecSnap (ε m l ω)))
    (hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P)
    (hε_iIndep : iIndepFun (fun (p : Fin M × Fin L) ω ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin M × Fin L) ↦ vecSnap (ε p.1 p.2 ω)) P)
    (hZ : ∀ m l ω, mMass • Z m l ω =
      Fα (Y m l) + interactionForceIcc R hR (φE · ω) (φA · ω) (Y m l) + ε m l ω)
    (rStar : Set.Icc (0 : ℝ) R) :
    let Zscaled := fun ω ↦ vecTraj (fun m l ↦ mMass • Z m l ω)
    P[φA rStar | MeasurableSpace.comap Zscaled inferInstance] =ᵐ[P] fun ω ↦
      posteriorMeanA R hR KE KA Y σ
        (fun idx ↦ Zscaled ω idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar := by
  intro Zscaled
  have hMeasZ : Measurable Zscaled := measurable_vecTraj_scaled hR hGP Fα Y mMass hε_meas hZ
  have hCondExp := ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hMeasZ
    (hGP.integrable_phiA rStar)
  have hInt := ae_of_ae_map hMeasZ.aemeasurable
    (integral_condDistrib_phiA_given_noisyTraj hR hGP Fα Y hσ mMass hε_law hε_iIndep hIndep
      hZ rStar)
  exact hCondExp.trans hInt

/-! ### Exact Cholesky posterior mean and variance equivalence -/

/-- Canonical row-major bijection between `TrajIdx M L N d` and `Fin (M * (L * (N * d)))`. -/
def trajEquivFin (M L N d : ℕ) : TrajIdx M L N d ≃ Fin (M * (L * (N * d))) :=
  (Equiv.prodCongr (.refl (Fin M))
    ((Equiv.prodCongr (.refl (Fin L)) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- Genuine lower-triangular Cholesky factor with strictly positive diagonal for
`noisyForceCovMatrix R hR KE KA Y σ` via `TauCeti.cholesky` (`\label{Algorithm:learning}`,
`ms.tex:794`). -/
noncomputable def noisyForceCholeskyFactor {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0) :
    TauCeti.PosDiagLowerTriangular (M * (L * (N * d))) :=
  let e := trajEquivFin M L N d
  let Sfin := (noisyForceCovMatrix R hR KE KA Y σ).reindex e e
  let hSfin : Sfin.PosDef :=
    (posDef_noisyForceCovMatrix R hR hKE hKA Y hσ).submatrix e.symm.injective
  TauCeti.cholesky ⟨⟨Sfin, Matrix.isHermitian_iff_isSelfAdjoint.1 hSfin.1⟩, hSfin⟩

/-- Existence of a genuine lower-triangular Cholesky factor `Lchol` (along `trajEquivFin`) with
strictly positive diagonal entries satisfying `Lchol * Lcholᵀ = noisyForceCovMatrix R hR KE KA Y σ`
whenever $K^E, K^A$ are positive semidefinite and $\sigma \ne 0$ (`\label{Algorithm:learning}`,
`ms.tex:794`). -/
theorem exists_cholesky_factor_noisyForceCovMatrix {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ Lchol : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ,
      (Lchol.reindex (trajEquivFin M L N d) (trajEquivFin M L N d)).IsLowerTriangular ∧
        (∀ {i j : TrajIdx M L N d},
          trajEquivFin M L N d i < trajEquivFin M L N d j → Lchol i j = 0) ∧
        (∀ idx, 0 < Lchol idx idx) ∧
        IsUnit Lchol.det ∧
        Lchol * Lcholᵀ = noisyForceCovMatrix R hR KE KA Y σ := by
  let e := trajEquivFin M L N d
  let C := noisyForceCholeskyFactor R hR hKE hKA Y hσ
  let Lchol : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ := C.1.reindex e.symm e.symm
  have hReidx : Lchol.reindex e e = C.1 := by
    ext a b; simp [Lchol, Matrix.reindex_apply]
  refine ⟨Lchol, hReidx ▸ C.2.1, fun {i j} hij ↦ ?_, fun idx ↦ ?_, ?_, ?_⟩
  · change C.1 (e i) (e j) = 0
    exact C.2.1 hij
  · change 0 < C.1 (e idx) (e idx)
    exact C.2.2 (e idx)
  · rw [show Lchol.det = C.1.det from Matrix.det_reindex_self e.symm C.1,
      isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular C.1 C.2.1]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (C.2.2 i).ne'
  · ext i j
    rw [Matrix.mul_apply]
    have hEntry : (∑ k : TrajIdx M L N d, Lchol i k * Lcholᵀ k j) =
        ∑ k' : Fin (M * (L * (N * d))), C.1 (e i) k' * C.1ᵀ k' (e j) :=
      (Finset.sum_congr rfl fun k _ ↦ rfl).trans
        (e.sum_comp fun k' ↦ C.1 (e i) k' * C.1ᵀ k' (e j))
    rw [hEntry, ← Matrix.mul_apply]
    have hSfin : ((noisyForceCovMatrix R hR KE KA Y σ).reindex e e).PosDef :=
      (posDef_noisyForceCovMatrix R hR hKE hKA Y hσ).submatrix e.symm.injective
    let A : TauCeti.PosDefMatrix (M * (L * (N * d))) :=
      ⟨⟨(noisyForceCovMatrix R hR KE KA Y σ).reindex e e,
        Matrix.isHermitian_iff_isSelfAdjoint.1 hSfin.1⟩, hSfin⟩
    have hMul := congr_fun (congr_fun (TauCeti.cholesky_mul_transpose A) (e i)) (e j)
    change (C.1 * C.1ᵀ) (e i) (e j) = noisyForceCovMatrix R hR KE KA Y σ i j
    change (TauCeti.cholesky A).1 * ((TauCeti.cholesky A).1)ᵀ |> fun M ↦ M (e i) (e j) =
      ((noisyForceCovMatrix R hR KE KA Y σ).reindex e e) (e i) (e j) at hMul
    rw [show C = TauCeti.cholesky A from rfl, hMul]
    simp [Matrix.reindex_apply]

/-- Exact algebraic equivalence between the triangular/Cholesky linear solves in
`\label{Algorithm:learning}` (`ms.tex:794–804`) and the closed-form predictive posterior mean and
variance functionals. -/
theorem cholesky_posteriorMean_and_var_eq {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (σ : ℝ)
    (residual : TrajIdx M L N d → ℝ) (rStar : Set.Icc (0 : ℝ) R)
    {Lchol : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ}
    (hL_unit : IsUnit Lchol.det)
    (hL_fac : Lchol * Lcholᵀ = noisyForceCovMatrix R hR KE KA Y σ) :
    let γ := (Lcholᵀ)⁻¹ *ᵥ (Lchol⁻¹ *ᵥ residual)
    let vE := Lchol⁻¹ *ᵥ forceCrossCovE R hR KE Y rStar
    let vA := Lchol⁻¹ *ᵥ forceCrossCovA R hR KA Y rStar
    (forceCrossCovE R hR KE Y rStar ⬝ᵥ γ = posteriorMeanE R hR KE KA Y σ residual rStar) ∧
      (forceCrossCovA R hR KA Y rStar ⬝ᵥ γ = posteriorMeanA R hR KE KA Y σ residual rStar) ∧
      (KE rStar rStar - vE ⬝ᵥ vE = posteriorVarE R hR KE KA Y σ rStar) ∧
      (KA rStar rStar - vA ⬝ᵥ vA = posteriorVarA R hR KE KA Y σ rStar) := by
  intro γ vE vA
  let Smat := noisyForceCovMatrix R hR KE KA Y σ
  have hLt_unit : IsUnit (Lcholᵀ).det := by rwa [Matrix.det_transpose]
  have hS_unit : IsUnit Smat.det := by
    change IsUnit (noisyForceCovMatrix R hR KE KA Y σ).det
    rw [← hL_fac, Matrix.det_mul]
    exact hL_unit.mul hLt_unit
  have hInvProd : Smat⁻¹ = (Lcholᵀ)⁻¹ * Lchol⁻¹ := by
    have hLeft : ((Lcholᵀ)⁻¹ * Lchol⁻¹) * Smat = 1 := by
      change ((Lcholᵀ)⁻¹ * Lchol⁻¹) * (noisyForceCovMatrix R hR KE KA Y σ) = 1
      rw [← hL_fac]
      calc
        ((Lcholᵀ)⁻¹ * Lchol⁻¹) * (Lchol * Lcholᵀ)
          = (Lcholᵀ)⁻¹ * ((Lchol⁻¹ * Lchol) * Lcholᵀ) := by simp [Matrix.mul_assoc]
        _ = (Lcholᵀ)⁻¹ * Lcholᵀ := by rw [Matrix.nonsing_inv_mul Lchol hL_unit, Matrix.one_mul]
        _ = 1 := Matrix.nonsing_inv_mul (Lcholᵀ) hLt_unit
    calc
      Smat⁻¹ = 1 * Smat⁻¹ := (Matrix.one_mul _).symm
      _ = (((Lcholᵀ)⁻¹ * Lchol⁻¹) * Smat) * Smat⁻¹ := by rw [hLeft]
      _ = ((Lcholᵀ)⁻¹ * Lchol⁻¹) * (Smat * Smat⁻¹) := Matrix.mul_assoc _ _ _
      _ = (Lcholᵀ)⁻¹ * Lchol⁻¹ := by rw [Matrix.mul_nonsing_inv Smat hS_unit, Matrix.mul_one]
  have hInvTr : (Lchol⁻¹)ᵀ = (Lcholᵀ)⁻¹ := by
    have hRight : (Lchol⁻¹)ᵀ * Lcholᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Lchol hL_unit, Matrix.transpose_one]
    calc
      (Lchol⁻¹)ᵀ = (Lchol⁻¹)ᵀ * (Lcholᵀ * (Lcholᵀ)⁻¹) := by
        rw [Matrix.mul_nonsing_inv (Lcholᵀ) hLt_unit, Matrix.mul_one]
      _ = ((Lchol⁻¹)ᵀ * Lcholᵀ) * (Lcholᵀ)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (Lcholᵀ)⁻¹ := by rw [hRight, Matrix.one_mul]
  have hγ : γ = Smat⁻¹ *ᵥ residual := by
    change (Lcholᵀ)⁻¹ *ᵥ (Lchol⁻¹ *ᵥ residual) = Smat⁻¹ *ᵥ residual
    rw [Matrix.mulVec_mulVec, hInvProd]
  have hDotSq : ∀ c : TrajIdx M L N d → ℝ,
      (Lchol⁻¹ *ᵥ c) ⬝ᵥ (Lchol⁻¹ *ᵥ c) = c ⬝ᵥ (Smat⁻¹ *ᵥ c) := fun c ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hInvTr, Matrix.mulVec_mulVec,
      hInvProd, dotProduct_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posteriorMeanE_apply, hγ]
  · rw [posteriorMeanA_apply, hγ]
  · rw [posteriorVarE_apply]
    exact congr_arg (fun t ↦ KE rStar rStar - t) (hDotSq _)
  · rw [posteriorVarA_apply]
    exact congr_arg (fun t ↦ KA rStar rStar - t) (hDotSq _)

end Papers.arxiv_2311_00902
