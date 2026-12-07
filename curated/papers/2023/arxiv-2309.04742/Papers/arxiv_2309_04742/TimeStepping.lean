module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import Papers.arxiv_2309_04742.DynamicalSystems
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# Deterministic Noise Motivation and Tamed Time-Stepping Algorithms

Distributional equivalence of stochastic and deterministic ensemble spread for Gaussian laws and
tamed numerical time-stepping schemes for Diksha Bhandari, Jakiw Pidstrigach, and Sebastian Reich,
*Affine Invariant ensemble transform methods to improve predictive uncertainty in neural networks*
(`arXiv:2309.04742v1`, Sections 3.1 and 4), formalized under standard Lean axioms:

1. **Deterministic noise motivation (`Section 3.1`, Proposition 1)**: spatial divergence via
   `EuclideanSpace.divergence`, Fréchet derivative and gradient of
   `TauCeti.Probability.multivariateGaussianPDFReal`, covariance-score cancellation, and
   `fokkerPlanckRHS_eq_deterministicNoiseContinuityRHS`.
2. **Algorithm 1 (`Section 4.1`)**: strict positive definiteness and invertibility of
   `homotopyStepDenom`, tamed step matrix `homotopyStepMatrix`, particle update
   `homotopyTamedStep`, mean and deviation updates `homotopyMeanStep` and `homotopyDevStep` with
   exact equivalence theorems, diagonal approximation `homotopyDiagStepMatrix`, and
   `homotopyAlgorithm`.
3. **Algorithm 2 (`Section 4.2`)**: exact Trotter splitting
   `aldiParticleRHS_eq_homotopy_add_remainder`, positive definiteness and invertibility of
   `aldiStepDenom`, second half-step `aldiSecondHalfStep` with mean and deviation formulas,
   diagonal approximation `aldiDiagStepMatrix`, and full Trotter step `aldiTrotterStep`.

## Source correspondence & formalization notes

- `journal.tex` (`arXiv:2309.04742v1`): Section 3.1 (lines
  506–551, Proposition `\ref{prop:motivation_deterministic_noise}`), Section 4.1 (lines 719–786,
  Algorithm `\ref{table:algorithm_homotopy}`), Section 4.2 (lines 790–849, Algorithm
  `\ref{table:algorithm_aldi}`).
- In `\label{equ:deterministic_noise_pde}` (line 527), the compiled source omits the factor `1/2`
  coming from `\frac{1}{2}(\eta_s - m_s)` in `\label{equ:deterministic_noise}` (line 515) and
  derived on line 548 of the proof; `deterministicNoiseContinuityRHS` includes `1/2` (see
  `Papers/arxiv_2309_04742/Errata.lean` and `Papers/arxiv_2309_04742/README.md`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2309_04742

/-! ### 1. Euclidean Divergence and Deterministic Noise Motivation (`Section 3.1`) -/

section DeterministicNoiseMotivation

variable {D : ℕ}

private lemma divergence_sub_const (m x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace.divergence (fun y ↦ y - m) x = (D : ℝ) := by
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) x := (hasFDerivAt_id x).sub_const m
  rw [EuclideanSpace.divergence_eq_linearMap_trace, hf.fderiv, ContinuousLinearMap.coe_id,
    LinearMap.trace_id, finrank_euclideanSpace_fin]

private lemma divergence_smul_vec {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    {W : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (hρ : DifferentiableAt ℝ ρ x) (hW : DifferentiableAt ℝ W x) :
    EuclideanSpace.divergence (fun y ↦ ρ y • W y) x =
      ρ x * EuclideanSpace.divergence W x + ⟪gradient ρ x, W x⟫ := by
  change EuclideanSpace.divergence (ρ • W) x =
    ρ x * EuclideanSpace.divergence W x + ⟪gradient ρ x, W x⟫
  have hf : fderiv ℝ (ρ • W) x = ρ x • fderiv ℝ W x + (fderiv ℝ ρ x).smulRight (W x) :=
    (hρ.hasFDerivAt.smul hW.hasFDerivAt).fderiv
  have hL : (ρ x • fderiv ℝ W x + (fderiv ℝ ρ x).smulRight (W x)).toLinearMap =
      ρ x • (fderiv ℝ W x).toLinearMap + (fderiv ℝ ρ x).toLinearMap.smulRight (W x) := by
    ext v i; simp
  rw [EuclideanSpace.divergence_eq_linearMap_trace, EuclideanSpace.divergence_eq_linearMap_trace,
    hf, hL, map_add, map_smul, smul_eq_mul, LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe, ← inner_gradient_left]

private lemma divergence_smul_sub {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (m : EuclideanSpace ℝ (Fin D)) {x : EuclideanSpace ℝ (Fin D)}
    (hρ : DifferentiableAt ℝ ρ x) :
    EuclideanSpace.divergence (fun y ↦ ρ y • (y - m)) x =
      (D : ℝ) * ρ x + ⟪gradient ρ x, x - m⟫ := by
  rw [divergence_smul_vec hρ (differentiableAt_fun_id.sub_const m), divergence_sub_const,
    mul_comm]

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin D)) : ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j]; ring

private lemma toEuclideanLin_mul' {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma hasFDerivAt_mahalanobis (m : EuclideanSpace ℝ (Fin D))
    {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ⟪y - m, A.toEuclideanLin (y - m)⟫)
      (2 • innerSL ℝ (A.toEuclideanLin (x - m))) x := by
  let L : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) x := (hasFDerivAt_id x).sub_const m
  have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ L (y - m)) L x :=
    (L.hasFDerivAt.comp x hf1).congr_fderiv (ContinuousLinearMap.comp_id L)
  refine (hf1.inner (𝕜 := ℝ) hf2).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply, L,
    LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_symm hA (x - m) v, real_inner_comm v (A.toEuclideanLin (x - m)),
    two_smul]

private lemma differentiable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) :
    Differentiable ℝ (TauCeti.Probability.multivariateGaussianPDFReal m P) := by
  let L : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    P⁻¹.toEuclideanLin.toContinuousLinearMap
  have hsub : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y - m) :=
    differentiable_id.sub_const m
  have hquad : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ ⟪y - m, L (y - m)⟫) :=
    Differentiable.inner (𝕜 := ℝ) hsub (L.differentiable.comp hsub)
  have hfn : TauCeti.Probability.multivariateGaussianPDFReal m P = fun y ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin D) : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) *
        Real.exp ((-1 / 2 : ℝ) * ⟪y - m, L (y - m)⟫) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    ext y; congr 2; dsimp [L]; ring
  rw [hfn]
  exact (Real.differentiable_exp.comp (hquad.const_mul (-1 / 2 : ℝ))).const_mul _

/-- Exact Fréchet derivative of `multivariateGaussianPDFReal m P` when `P.PosDef`. -/
theorem hasFDerivAt_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin D))
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (TauCeti.Probability.multivariateGaussianPDFReal m P)
      (innerSL ℝ
        (-(TauCeti.Probability.multivariateGaussianPDFReal m P x) •
          P⁻¹.toEuclideanLin (x - m))) x := by
  have hPinv_symm : P⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hP.isHermitian.isSymm.eq]
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin D) : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)
  let w : EuclideanSpace ℝ (Fin D) := P⁻¹.toEuclideanLin (x - m)
  let u : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ -⟪y - m, P⁻¹.toEuclideanLin (y - m)⟫ / 2
  have hu_eq : u = fun y ↦ (-1 / 2 : ℝ) * ⟪y - m, P⁻¹.toEuclideanLin (y - m)⟫ := by
    ext y; dsimp [u]; ring
  have hu : HasFDerivAt u (innerSL ℝ (-w)) x := by
    rw [hu_eq]
    refine ((hasFDerivAt_mahalanobis m hPinv_symm x).const_mul (-1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, inner_neg_left, smul_eq_mul, w]
    ring
  have hmul : HasFDerivAt (fun y ↦ c * Real.exp (u y))
      (c • (Real.exp (u x) • innerSL ℝ (-w))) x :=
    ((Real.hasDerivAt_exp (u x)).comp_hasFDerivAt x hu).const_mul c
  have hfn : (fun y ↦ c * Real.exp (u y)) =
      TauCeti.Probability.multivariateGaussianPDFReal m P := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  have hρx : c * Real.exp (u x) = TauCeti.Probability.multivariateGaussianPDFReal m P x := by
    rw [← hfn]
  simp only [smul_apply, innerSL_apply_apply, inner_neg_left, inner_smul_left, conj_trivial,
    smul_eq_mul, w, ← hρx]
  ring

/-- Exact gradient `∇μ(x) = -μ(x) P⁻¹(x - m)` of the Gaussian density (`P.PosDef`). -/
theorem hasGradientAt_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin D))
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt (TauCeti.Probability.multivariateGaussianPDFReal m P)
      (-(TauCeti.Probability.multivariateGaussianPDFReal m P x) •
        P⁻¹.toEuclideanLin (x - m)) x := by
  rw [hasGradientAt_iff_isLittleO]
  exact (hasFDerivAt_multivariateGaussianPDFReal m hP x).isLittleO

/-- Pointwise gradient formula for `multivariateGaussianPDFReal m P` when `P.PosDef`. -/
theorem gradient_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin D))
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin D)) :
    gradient (TauCeti.Probability.multivariateGaussianPDFReal m P) x =
      -(TauCeti.Probability.multivariateGaussianPDFReal m P x) •
        P⁻¹.toEuclideanLin (x - m) :=
  (hasGradientAt_multivariateGaussianPDFReal m hP x).gradient

private lemma toEuclideanLin_gradient_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ (Fin D)) {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin D)) :
    P.toEuclideanLin (gradient (TauCeti.Probability.multivariateGaussianPDFReal m P) x) =
      -(TauCeti.Probability.multivariateGaussianPDFReal m P x) • (x - m) := by
  have hmul : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  rw [gradient_multivariateGaussianPDFReal m hP x, map_smul, ← LinearMap.comp_apply,
    ← toEuclideanLin_mul', hmul, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Scaled covariance-score identity `(1 / 2) • P (∇μ(x)) = -(1 / 2) • μ(x) • (x - m)`. -/
theorem half_smul_toEuclideanLin_gradient_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ (Fin D)) {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin D)) :
    (1 / 2 : ℝ) •
        P.toEuclideanLin (gradient (TauCeti.Probability.multivariateGaussianPDFReal m P) x) =
      -(1 / 2 : ℝ) • (TauCeti.Probability.multivariateGaussianPDFReal m P x) • (x - m) := by
  rw [toEuclideanLin_gradient_multivariateGaussianPDFReal m hP x, smul_smul, smul_smul]
  congr 1; ring

/-- Divergence identity `(1 / 2) div(P ∇μ)(x) = -(1 / 2) div(μ (· - m))(x)` for `P.PosDef`. -/
theorem half_mul_divergence_toEuclideanLin_gradient_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ (Fin D)) {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin D)) :
    (1 / 2 : ℝ) * EuclideanSpace.divergence
        (fun y ↦
          P.toEuclideanLin (gradient (TauCeti.Probability.multivariateGaussianPDFReal m P) y))
        x =
      -(1 / 2 : ℝ) * EuclideanSpace.divergence
        (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal m P y • (y - m)) x := by
  have hfn :
      (fun y ↦
        P.toEuclideanLin (gradient (TauCeti.Probability.multivariateGaussianPDFReal m P) y)) =
      fun y ↦ -(TauCeti.Probability.multivariateGaussianPDFReal m P y • (y - m)) := by
    ext y i; rw [toEuclideanLin_gradient_multivariateGaussianPDFReal m hP y, neg_smul]
  rw [hfn, EuclideanSpace.divergence_neg]; ring

/-- Closed-form divergence at the mean: `div(μ (· - m))(m) = D * μ(m)`. -/
@[simp]
theorem divergence_gaussianPDFReal_mul_sub_self (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace.divergence
        (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal m P y • (y - m)) m =
      (D : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal m P m := by
  rw [divergence_smul_sub m (differentiable_multivariateGaussianPDFReal m P m), sub_self,
    inner_zero_right, add_zero]

/-- Spatial Fokker–Planck right-hand side `-div(ρ b) + (1 / 2) div(P ∇ρ)`
(`equ:stochastic_noise_pde`). -/
def fokkerPlanckRHS (P : Matrix (Fin D) (Fin D) ℝ)
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x +
    (1 / 2 : ℝ) * EuclideanSpace.divergence (fun y ↦ P.toEuclideanLin (gradient ρ y)) x

theorem fokkerPlanckRHS_def (P : Matrix (Fin D) (Fin D) ℝ)
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    fokkerPlanckRHS P b ρ = fun x ↦ -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x +
      (1 / 2 : ℝ) * EuclideanSpace.divergence (fun y ↦ P.toEuclideanLin (gradient ρ y)) x := (rfl)

@[simp]
theorem fokkerPlanckRHS_apply (P : Matrix (Fin D) (Fin D) ℝ)
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckRHS P b ρ x = -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x +
      (1 / 2 : ℝ) * EuclideanSpace.divergence (fun y ↦ P.toEuclideanLin (gradient ρ y)) x := (rfl)

/-- Spatial continuity-equation right-hand side `-div(ρ b) - (1 / 2) div(ρ (· - m))` for the
deterministic-noise ODE (`equ:deterministic_noise`, `equ:deterministic_noise_pde`). -/
def deterministicNoiseContinuityRHS (m : EuclideanSpace ℝ (Fin D))
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x -
    (1 / 2 : ℝ) * EuclideanSpace.divergence (fun y ↦ ρ y • (y - m)) x

theorem deterministicNoiseContinuityRHS_def (m : EuclideanSpace ℝ (Fin D))
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    deterministicNoiseContinuityRHS m b ρ = fun x ↦
      -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x -
        (1 / 2 : ℝ) * EuclideanSpace.divergence (fun y ↦ ρ y • (y - m)) x := (rfl)

@[simp]
theorem deterministicNoiseContinuityRHS_apply (m : EuclideanSpace ℝ (Fin D))
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    deterministicNoiseContinuityRHS m b ρ x =
      -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x -
        (1 / 2 : ℝ) * EuclideanSpace.divergence (fun y ↦ ρ y • (y - m)) x := (rfl)

/-- **Proposition 1 (`prop:motivation_deterministic_noise`)**: for every non-degenerate Gaussian
density `μ = N(m, P)` (`P.PosDef`) and every drift field `b`, the Fokker–Planck right-hand side
(`equ:stochastic_noise_pde`) equals the deterministic-noise continuity right-hand side
(`equ:deterministic_noise_pde`). -/
theorem fokkerPlanckRHS_eq_deterministicNoiseContinuityRHS
    (m : EuclideanSpace ℝ (Fin D)) {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef)
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckRHS P b (TauCeti.Probability.multivariateGaussianPDFReal m P) x =
      deterministicNoiseContinuityRHS m b
        (TauCeti.Probability.multivariateGaussianPDFReal m P) x := by
  rw [fokkerPlanckRHS_apply, deterministicNoiseContinuityRHS_apply,
    half_mul_divergence_toEuclideanLin_gradient_multivariateGaussianPDFReal m hP x]
  ring

end DeterministicNoiseMotivation

/-! ### 2. Algorithm 1: Homotopy Moment-Matching Tamed Discretization (`Section 4.1`) -/

section HomotopyTimeStepping

variable {D N J : ℕ}

private lemma toEuclideanLin_ensDev_apply {m k l : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (θ : Fin l → EuclideanSpace ℝ (Fin k)) (j : Fin l) (i : Fin m) :
    (A.toEuclideanLin (θ j - empMean θ)) i = (A * ensDev θ) i j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, ensDev_apply]

/-- Denominator matrix `Δs • (Φᵀ P_θ Φ) + μ_θ[R]` in the tamed step matrix `M_k` (`eqn:K`). -/
def homotopyStepDenom (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin N) (Fin N) ℝ :=
  Δs • (Φᵀ * empCov θ * Φ) + measureExpMat (empMeasure θ) (logisticWeightMat Φ)

theorem homotopyStepDenom_def (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyStepDenom Δs Φ θ =
      Δs • (Φᵀ * empCov θ * Φ) + measureExpMat (empMeasure θ) (logisticWeightMat Φ) := (rfl)

/-- For any nonempty ensemble (`0 < J`), `μ_θ[R]` is strictly positive definite. -/
theorem posDef_measureExpMat_empMeasure_logisticWeightMat (hJ : 0 < J)
    (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (measureExpMat (empMeasure θ) (logisticWeightMat Φ)).PosDef := by
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have hdiag : measureExpMat (empMeasure θ) (logisticWeightMat Φ) =
      Matrix.diagonal fun n ↦
        ((J : ℝ)⁻¹) * ∑ j : Fin J, logisticProb Φ (θ j) n * (1 - logisticProb Φ (θ j) n) := by
    rw [measureExpMat_empMeasure]; ext i k
    by_cases hik : i = k
    · subst hik; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, logisticWeightMat_apply_ne Φ _ hik, hik]
  rw [hdiag]
  refine Matrix.PosDef.diagonal fun n ↦ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hJ)) ?_
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  rw [logisticProb_apply]; exact sigmoid_mul_one_sub_pos _

/-- For `0 < J` and `0 ≤ Δs`, `homotopyStepDenom Δs Φ θ` is strictly positive definite. -/
theorem posDef_homotopyStepDenom (hJ : 0 < J) {Δs : ℝ} (hΔs : 0 ≤ Δs)
    (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (homotopyStepDenom Δs Φ θ).PosDef := by
  rw [homotopyStepDenom_def, add_comm]
  have hPSD : (Φᵀ * empCov θ * Φ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_empCov θ).conjTranspose_mul_mul_same Φ
  exact (posDef_measureExpMat_empMeasure_logisticWeightMat hJ Φ θ).add_posSemidef (hPSD.smul hΔs)

/-- Non-singularity guard (`eqn:K`): `homotopyStepDenom` is invertible for `0 < J`, `0 ≤ Δs`. -/
theorem isUnit_homotopyStepDenom (hJ : 0 < J) {Δs : ℝ} (hΔs : 0 ≤ Δs)
    (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    IsUnit (homotopyStepDenom Δs Φ θ) :=
  (posDef_homotopyStepDenom hJ hΔs Φ θ).isUnit

/-- Every diagonal entry of `homotopyStepDenom` is strictly positive (`0 < J`, `0 ≤ Δs`). -/
theorem homotopyStepDenom_diag_pos (hJ : 0 < J) {Δs : ℝ} (hΔs : 0 ≤ Δs)
    (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    0 < homotopyStepDenom Δs Φ θ n n :=
  (posDef_homotopyStepDenom hJ hΔs Φ θ).diag_pos

/-- Tamed step matrix `M_k = (Δs Φᵀ P_k Φ + μ_k[R])⁻¹` (`eqn:K`). -/
def homotopyStepMatrix (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin N) (Fin N) ℝ :=
  (homotopyStepDenom Δs Φ θ)⁻¹

theorem homotopyStepMatrix_def (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyStepMatrix Δs Φ θ = (homotopyStepDenom Δs Φ θ)⁻¹ := (rfl)

/-- Single tamed step `θ_{k+1}^j` for the homotopy IPS (`eqn:hom_theta_stepping`). -/
def homotopyTamedStep (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) : EuclideanSpace ℝ (Fin D) :=
  θ j - (Δs / 2) • (empCov θ).toEuclideanLin
    (Φ.toEuclideanLin
      ((homotopyStepMatrix Δs Φ θ).toEuclideanLin (Φᵀ.toEuclideanLin (θ j - empMean θ)) +
        (2 : ℝ) • (measureExp (empMeasure θ) (logisticProb Φ) - d)))

theorem homotopyTamedStep_def (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyTamedStep Δs Φ d θ = fun j ↦
      θ j - (Δs / 2) • (empCov θ).toEuclideanLin
        (Φ.toEuclideanLin
          ((homotopyStepMatrix Δs Φ θ).toEuclideanLin (Φᵀ.toEuclideanLin (θ j - empMean θ)) +
            (2 : ℝ) • (measureExp (empMeasure θ) (logisticProb Φ) - d))) := (rfl)

@[simp]
theorem homotopyTamedStep_apply (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    homotopyTamedStep Δs Φ d θ j =
      θ j - (Δs / 2) • (empCov θ).toEuclideanLin
        (Φ.toEuclideanLin
          ((homotopyStepMatrix Δs Φ θ).toEuclideanLin (Φᵀ.toEuclideanLin (θ j - empMean θ)) +
            (2 : ℝ) • (measureExp (empMeasure θ) (logisticProb Φ) - d))) := (rfl)

@[simp]
theorem homotopyTamedStep_zero (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyTamedStep 0 Φ d θ = θ := by
  ext j i; simp [homotopyTamedStep_apply]

/-- Mean update `m_{k+1} = m_k - Δs P_k Φ (μ_k[y] - d)` (`eqn:sec_mean_stepping`). -/
def homotopyMeanStep (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  empMean θ - Δs • (empCov θ).toEuclideanLin
    (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d))

theorem homotopyMeanStep_def (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyMeanStep Δs Φ d θ = empMean θ - Δs • (empCov θ).toEuclideanLin
      (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d)) := (rfl)

/-- Ensemble deviation update `Θ_{k+1} = Θ_k - (Δs / 2) P_k Φ M_k Φᵀ Θ_k`
(`eqn:sec_dev_stepping`). -/
def homotopyDevStep (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin J) ℝ :=
  ensDev θ - (Δs / 2) • (empCov θ * Φ * homotopyStepMatrix Δs Φ θ * Φᵀ * ensDev θ)

theorem homotopyDevStep_def (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyDevStep Δs Φ θ =
      ensDev θ - (Δs / 2) • (empCov θ * Φ * homotopyStepMatrix Δs Φ θ * Φᵀ * ensDev θ) := (rfl)

@[simp]
theorem homotopyDevStep_apply (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (i : Fin D) (j : Fin J) :
    homotopyDevStep Δs Φ θ i j = ensDev θ i j -
      (Δs / 2) * (empCov θ * Φ * homotopyStepMatrix Δs Φ θ * Φᵀ * ensDev θ) i j := by
  simp [homotopyDevStep_def]

private lemma homotopyTamedStep_eq_sub (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    homotopyTamedStep Δs Φ d θ j =
      θ j - (Δs / 2) • (empCov θ * Φ * homotopyStepMatrix Δs Φ θ * Φᵀ).toEuclideanLin
          (θ j - empMean θ) -
        Δs • (empCov θ).toEuclideanLin
          (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d)) := by
  rw [homotopyTamedStep_apply, toEuclideanLin_mul', toEuclideanLin_mul', toEuclideanLin_mul']
  simp only [LinearMap.comp_apply, map_add, map_smul, smul_add, smul_smul]
  rw [show (Δs / 2) * 2 = Δs by ring]; abel

/-- Exact mean evolution of `homotopyTamedStep` (`table:algorithm_homotopy`): for `0 < J`,
`empMean (homotopyTamedStep Δs Φ d θ) = homotopyMeanStep Δs Φ d θ`. -/
theorem empMean_homotopyTamedStep (hJ : 0 < J) (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empMean (homotopyTamedStep Δs Φ d θ) = homotopyMeanStep Δs Φ d θ := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hsum :
      ∑ j : Fin J,
        (Δs / 2) • (empCov θ * Φ * homotopyStepMatrix Δs Φ θ * Φᵀ).toEuclideanLin
          (θ j - empMean θ) = 0 := by
    rw [← Finset.smul_sum, ← map_sum, sum_sub_empMean_eq_zero hJ, map_zero, smul_zero]
  rw [empMean_eq_smul_sum, homotopyMeanStep_def]
  simp_rw [homotopyTamedStep_eq_sub, Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_sub, ← empMean_eq_smul_sum, smul_smul, inv_mul_cancel₀ hJ0, one_smul]

/-- Exact deviation evolution of `homotopyTamedStep` (`table:algorithm_homotopy`): for `0 < J`,
`ensDev (homotopyTamedStep Δs Φ d θ) = homotopyDevStep Δs Φ θ`. -/
theorem ensDev_homotopyTamedStep (hJ : 0 < J) (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ensDev (homotopyTamedStep Δs Φ d θ) = homotopyDevStep Δs Φ θ := by
  ext i j
  rw [ensDev_apply, empMean_homotopyTamedStep hJ, homotopyTamedStep_eq_sub, homotopyMeanStep_def,
    homotopyDevStep_apply]
  have hcancel : ∀ a b c v : EuclideanSpace ℝ (Fin D), a - b - v - (c - v) = (a - c) - b :=
    fun _ _ _ _ ↦ by abel
  rw [hcancel, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← ensDev_apply,
    toEuclideanLin_ensDev_apply]

/-- Exact equivalence of Algorithm 1 steps (ii)–(iii) with (`eqn:hom_theta_stepping`). -/
theorem homotopyTamedStep_eq_mean_add_dev (hJ : 0 < J) (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    homotopyTamedStep Δs Φ d θ j =
      homotopyMeanStep Δs Φ d θ + WithLp.toLp 2 (fun i ↦ homotopyDevStep Δs Φ θ i j) := by
  rw [← empMean_homotopyTamedStep hJ Δs Φ d θ, ← ensDev_homotopyTamedStep hJ Δs Φ d θ]
  ext i; simp [ensDev_apply]

/-- Diagonal preconditioner inverting only the diagonal of `homotopyStepDenom`
(Section 4.1 remark). -/
def homotopyDiagStepMatrix (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun n ↦ (homotopyStepDenom Δs Φ θ n n)⁻¹)

theorem homotopyDiagStepMatrix_def (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyDiagStepMatrix Δs Φ θ =
      Matrix.diagonal (fun n ↦ (homotopyStepDenom Δs Φ θ n n)⁻¹) := (rfl)

/-- Positive definiteness of `homotopyDiagStepMatrix` when `0 < J` and `0 ≤ Δs`. -/
theorem posDef_homotopyDiagStepMatrix (hJ : 0 < J) {Δs : ℝ} (hΔs : 0 ≤ Δs)
    (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (homotopyDiagStepMatrix Δs Φ θ).PosDef :=
  Matrix.PosDef.diagonal fun n ↦ inv_pos.mpr (homotopyStepDenom_diag_pos hJ hΔs Φ θ n)

/-- `K`-step iteration of Algorithm 1 (`table:algorithm_homotopy`). -/
def homotopyAlgorithm (K : ℕ) (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) :
    Fin J → EuclideanSpace ℝ (Fin D) :=
  (homotopyTamedStep Δs Φ d)^[K] θ₀

theorem homotopyAlgorithm_def (K : ℕ) (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyAlgorithm K Δs Φ d θ₀ = (homotopyTamedStep Δs Φ d)^[K] θ₀ := (rfl)

@[simp]
theorem homotopyAlgorithm_zero (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyAlgorithm 0 Δs Φ d θ₀ = θ₀ := (rfl)

/-- Loop step recurrence `θ_{k+1} = homotopyTamedStep Δs Φ d θ_k` of `homotopyAlgorithm`. -/
theorem homotopyAlgorithm_succ (k : ℕ) (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyAlgorithm (k + 1) Δs Φ d θ₀ =
      homotopyTamedStep Δs Φ d (homotopyAlgorithm k Δs Φ d θ₀) :=
  Function.iterate_succ_apply' (homotopyTamedStep Δs Φ d) k θ₀

end HomotopyTimeStepping

/-! ### 3. Algorithm 2: Deterministic Second-Order Sampler Trotter Splitting (`Section 4.2`) -/

section AldiTrotterSplitting

variable {D N J : ℕ}

/-- Remainder ODE vector field `-(1/2) P_θ P_prior⁻¹(θ^j + m_θ - 2 m_prior) + (1/2)(θ^j - m_θ)`
in the Trotter splitting of `equ:aldiode` (`eqn:aldiode_split`). -/
def aldiRemainderRHS (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) : EuclideanSpace ℝ (Fin D) :=
  -(1 / 2 : ℝ) • (empCov θ).toEuclideanLin
      (P_prior⁻¹.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior)) +
    (1 / 2 : ℝ) • (θ j - empMean θ)

theorem aldiRemainderRHS_def (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiRemainderRHS m_prior P_prior θ = fun j ↦
      -(1 / 2 : ℝ) • (empCov θ).toEuclideanLin
          (P_prior⁻¹.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior)) +
        (1 / 2 : ℝ) • (θ j - empMean θ) := (rfl)

@[simp]
theorem aldiRemainderRHS_apply (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiRemainderRHS m_prior P_prior θ j =
      -(1 / 2 : ℝ) • (empCov θ).toEuclideanLin
          (P_prior⁻¹.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior)) +
        (1 / 2 : ℝ) • (θ j - empMean θ) := (rfl)

/-- Exact Trotter decomposition of the deterministic second-order IPS drift (`equ:aldiode`) into
the homotopy drift (`equ:homotopy_ode`) plus the remainder (`eqn:aldiode_split`). -/
theorem aldiParticleRHS_eq_homotopy_add_remainder (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiParticleRHS Φ d m_prior P_prior θ j =
      homotopyParticleRHS Φ d θ j + aldiRemainderRHS m_prior P_prior θ j := by
  rw [aldiParticleRHS_eq hJ, homotopyParticleRHS_eq hJ, aldiRemainderRHS_apply, map_add, smul_add]
  abel

/-- Denominator matrix `Δs • P_θ + P_prior` in the second half-step (`eqn:aldi_stepping`). -/
def aldiStepDenom (Δs : ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Δs • empCov θ + P_prior

theorem aldiStepDenom_def (Δs : ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiStepDenom Δs P_prior θ = Δs • empCov θ + P_prior := (rfl)

/-- For positive-definite `P_prior` and `0 ≤ Δs`, `aldiStepDenom Δs P_prior θ` is strictly
positive definite. -/
theorem posDef_aldiStepDenom {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    {Δs : ℝ} (hΔs : 0 ≤ Δs) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (aldiStepDenom Δs P_prior θ).PosDef := by
  rw [aldiStepDenom_def, add_comm]
  exact hPprior.add_posSemidef ((posSemidef_empCov θ).smul hΔs)

/-- Non-singularity guard for `eqn:aldi_stepping`: `aldiStepDenom` is invertible when
`P_prior.PosDef` and `0 ≤ Δs`. -/
theorem isUnit_aldiStepDenom {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    {Δs : ℝ} (hΔs : 0 ≤ Δs) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    IsUnit (aldiStepDenom Δs P_prior θ) :=
  (posDef_aldiStepDenom hPprior hΔs θ).isUnit

/-- Diagonal preconditioner inverting only the diagonal of `aldiStepDenom`
(Section 4.2 remark). -/
def aldiDiagStepMatrix (Δs : ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (fun i ↦ (aldiStepDenom Δs P_prior θ i i)⁻¹)

theorem aldiDiagStepMatrix_def (Δs : ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiDiagStepMatrix Δs P_prior θ =
      Matrix.diagonal (fun i ↦ (aldiStepDenom Δs P_prior θ i i)⁻¹) := (rfl)

/-- Positive definiteness of `aldiDiagStepMatrix` when `P_prior.PosDef` and `0 ≤ Δs`. -/
theorem posDef_aldiDiagStepMatrix {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) {Δs : ℝ} (hΔs : 0 ≤ Δs)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (aldiDiagStepMatrix Δs P_prior θ).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ inv_pos.mpr (posDef_aldiStepDenom hPprior hΔs θ).diag_pos

/-- Tamed second half-step discretizing `eqn:aldiode_split` (`eqn:aldi_stepping`). -/
def aldiSecondHalfStep (Δs : ℝ) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D))
    (j : Fin J) : EuclideanSpace ℝ (Fin D) :=
  θ j - (Δs / 2) • (empCov θ).toEuclideanLin
      ((aldiStepDenom Δs P_prior θ)⁻¹.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior)) +
    (Δs / 2) • (θ j - empMean θ)

theorem aldiSecondHalfStep_def (Δs : ℝ) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiSecondHalfStep Δs m_prior P_prior θ = fun j ↦
      θ j - (Δs / 2) • (empCov θ).toEuclideanLin
          ((aldiStepDenom Δs P_prior θ)⁻¹.toEuclideanLin
            (θ j + empMean θ - (2 : ℝ) • m_prior)) +
        (Δs / 2) • (θ j - empMean θ) := (rfl)

@[simp]
theorem aldiSecondHalfStep_apply (Δs : ℝ) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiSecondHalfStep Δs m_prior P_prior θ j =
      θ j - (Δs / 2) • (empCov θ).toEuclideanLin
          ((aldiStepDenom Δs P_prior θ)⁻¹.toEuclideanLin
            (θ j + empMean θ - (2 : ℝ) • m_prior)) +
        (Δs / 2) • (θ j - empMean θ) := (rfl)

@[simp]
theorem aldiSecondHalfStep_zero (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiSecondHalfStep 0 m_prior P_prior θ = θ := by
  ext j i; simp [aldiSecondHalfStep_apply]

private lemma aldiSecondHalfStep_eq_sub (Δs : ℝ) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiSecondHalfStep Δs m_prior P_prior θ j =
      θ j - (Δs / 2) • (empCov θ * (aldiStepDenom Δs P_prior θ)⁻¹).toEuclideanLin
          (θ j - empMean θ) +
        (Δs / 2) • (θ j - empMean θ) -
        Δs • (empCov θ).toEuclideanLin
          ((aldiStepDenom Δs P_prior θ)⁻¹.toEuclideanLin (empMean θ - m_prior)) := by
  rw [aldiSecondHalfStep_apply, toEuclideanLin_mul', LinearMap.comp_apply]
  have hsplit : θ j + empMean θ - (2 : ℝ) • m_prior =
      (θ j - empMean θ) + (2 : ℝ) • (empMean θ - m_prior) := by rw [two_smul, two_smul]; abel
  rw [hsplit, map_add, map_smul, map_add, map_smul, smul_add, smul_smul,
    show (Δs / 2) * 2 = Δs by ring]
  abel

/-- Empirical mean evolution across `aldiSecondHalfStep` when `0 < J`. -/
theorem empMean_aldiSecondHalfStep (hJ : 0 < J) (Δs : ℝ) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empMean (aldiSecondHalfStep Δs m_prior P_prior θ) =
      empMean θ - Δs • (empCov θ).toEuclideanLin
        ((aldiStepDenom Δs P_prior θ)⁻¹.toEuclideanLin (empMean θ - m_prior)) := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hsum1 :
      ∑ j : Fin J,
        (Δs / 2) • (empCov θ * (aldiStepDenom Δs P_prior θ)⁻¹).toEuclideanLin
          (θ j - empMean θ) = 0 := by
    rw [← Finset.smul_sum, ← map_sum, sum_sub_empMean_eq_zero hJ, map_zero, smul_zero]
  have hsum2 : ∑ j : Fin J, (Δs / 2) • (θ j - empMean θ) = 0 := by
    rw [← Finset.smul_sum, sum_sub_empMean_eq_zero hJ, smul_zero]
  rw [empMean_eq_smul_sum]
  simp_rw [aldiSecondHalfStep_eq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hsum1, hsum2, sub_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_sub, ← empMean_eq_smul_sum, smul_smul, inv_mul_cancel₀ hJ0, one_smul]

/-- Ensemble deviation evolution across `aldiSecondHalfStep` when `0 < J`. -/
theorem ensDev_aldiSecondHalfStep (hJ : 0 < J) (Δs : ℝ) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ensDev (aldiSecondHalfStep Δs m_prior P_prior θ) =
      ensDev θ - (Δs / 2) • (empCov θ * (aldiStepDenom Δs P_prior θ)⁻¹ * ensDev θ) +
        (Δs / 2) • ensDev θ := by
  ext i j
  rw [ensDev_apply, empMean_aldiSecondHalfStep hJ, aldiSecondHalfStep_eq_sub]
  have hcancel : ∀ a b c u v : EuclideanSpace ℝ (Fin D),
      a - b + c - v - (u - v) = (a - u) - b + c := fun _ _ _ _ _ ↦ by abel
  rw [hcancel, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    ← ensDev_apply, toEuclideanLin_ensDev_apply]

/-- Full Trotter-splitting step of Algorithm 2 (`table:algorithm_aldi`): first half-step via
`homotopyTamedStep`, followed by second half-step via `aldiSecondHalfStep`. -/
def aldiTrotterStep (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Fin J → EuclideanSpace ℝ (Fin D) :=
  aldiSecondHalfStep Δs m_prior P_prior (homotopyTamedStep Δs Φ d θ)

theorem aldiTrotterStep_def (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiTrotterStep Δs Φ d m_prior P_prior θ =
      aldiSecondHalfStep Δs m_prior P_prior (homotopyTamedStep Δs Φ d θ) := (rfl)

@[simp]
theorem aldiTrotterStep_apply (Δs : ℝ) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiTrotterStep Δs Φ d m_prior P_prior θ j =
      aldiSecondHalfStep Δs m_prior P_prior (homotopyTamedStep Δs Φ d θ) j := (rfl)

@[simp]
theorem aldiTrotterStep_zero (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiTrotterStep 0 Φ d m_prior P_prior θ = θ := by
  rw [aldiTrotterStep_def, homotopyTamedStep_zero, aldiSecondHalfStep_zero]

end AldiTrotterSplitting

end Papers.arxiv_2309_04742
