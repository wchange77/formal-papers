module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Michael Ghil, "A multi-model
   ensemble Kalman filter for data assimilation and forecasting", arXiv:2202.02272 (v1),
   https://arxiv.org/abs/2202.02272, DOI: https://doi.org/10.1029/2022MS003123. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2202_02272.Defs

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Model Observation Operators, Desroziers Estimation, Smoothing, and Spectral Floors

Innovation-based model error covariance estimation, exponential temporal smoothing, and
eigenvalue-floored Frobenius projection for `arXiv:2202.02272v1` (Section 2.1.2 and Appendix B):

1. **Repaired model observation operator and factor-order counterexample**: using `Matrix.pinv`
   (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), reference-model specialization
   `modelObsOperator 1 H = H`, exact model-space observation and innovation consistency
   `modelObsOperator G H * G = H` and
   `innovationVec (modelObsOperator G H) y (G *ᵥ x) = innovationVec H y x`, and a concrete `Fin 2`
   counterexample `exists_literal_model_obs_counterexample` refuting the literal factor order
   `G^\dagger H`.
2. **Desroziers innovation covariance identity and invertible-`H` model error estimator**:
   zero-mean innovation identity `vecMean μ d = 0`, innovation covariance identity
   `vecCov μ d = H * Pf * Hᵀ + R` and entrywise second-moment identity on a probability space,
   invertible-observation estimator `modelErrorEstInvertible`, exact deterministic recovery, and
   single-realization unbiasedness for empirical outer products `empInnovCov` and ensemble
   predictability covariances `ensembleCovarianceMatrix`.
3. **Temporal exponential smoothing and eigenvalue-floored Frobenius projection**: recursive
   smoother `expSmoothSeq`, symmetry and positive-semidefinite preservation, closed-form geometric
   expansion, constant-target exponential error decay and convergence, small-`δ` positive
   semidefinite retention under bounded indefinite perturbations, quadratic lead-time scaling
   `leadTimeInitCov`, and the Frobenius-nearest eigenvalue-floored projection `spectralFloor` with
   spectral diagonalization `max (λ_i) ε`, explicit eigenvalue lower-bound equivalence
   `(B - ε • 1).PosSemidef ↔ ∀ i, ε ≤ hB.eigenvalues i`, and strict Frobenius uniqueness.

Rank-deficient Frobenius least-squares estimation and the two-model Gaussian joint witness
continue in `Papers.arxiv_2202_02272.RankDeficientModelError`.

## Main declarations

* `Papers.arxiv_2202_02272.modelObsOperator_one`,
  `Papers.arxiv_2202_02272.modelObsOperator_mul_of_injective`,
  `Papers.arxiv_2202_02272.innovationVec_modelObsOperator_of_injective`,
  `Papers.arxiv_2202_02272.exists_literal_model_obs_counterexample`.
* `Papers.arxiv_2202_02272.desroziers_vecMean_eq_zero`,
  `Papers.arxiv_2202_02272.desroziers_vecCov_eq`,
  `Papers.arxiv_2202_02272.desroziers_second_moment_apply`,
  `Papers.arxiv_2202_02272.empInnovCov`,
  `Papers.arxiv_2202_02272.modelErrorEstInvertible`,
  `Papers.arxiv_2202_02272.modelErrorEstInvertible_exact_recovery`,
  `Papers.arxiv_2202_02272.modelErrorEstInvertible_single_realization_unbiased`,
  `Papers.arxiv_2202_02272.modelErrorEstInvertible_ensemble_unbiased`.
* `Papers.arxiv_2202_02272.expSmoothSeq`,
  `Papers.arxiv_2202_02272.expSmoothSeq_eq_geom_sum`,
  `Papers.arxiv_2202_02272.tendsto_expSmoothSeq_const`,
  `Papers.arxiv_2202_02272.posSemidef_expSmooth_of_margin`,
  `Papers.arxiv_2202_02272.leadTimeInitCov`,
  `Papers.arxiv_2202_02272.spectralFloor`,
  `Papers.arxiv_2202_02272.posSemidef_sub_smul_one_iff_eigenvalues`,
  `Papers.arxiv_2202_02272.spectralFloor_eq_conjStarAlgAut`,
  `Papers.arxiv_2202_02272.frobenius_norm_sub_spectralFloor_le_of_eigenvalues`,
  `Papers.arxiv_2202_02272.frobenius_norm_sub_spectralFloor_eq_iff_eigenvalues`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`):
  * Section 2.1.2,  (lines 312–319).
  * Appendix B, , , ,
    (lines 1031–1056) and Section B.1 (lines 1057–1066).

## Formalization Notes

* In  (line 315), the literal display writes $\mathbf{H}_m = \mathbf{G}_m^\dagger
  \mathbf{H}$, whose dimensions fail to match when $n_m \ne p$ and which fails $\mathbf{H}_m
  \mathbf{G}_m = \mathbf{H}$ even on $2 \times 2$ injective operators when $\mathbf{G}_m$ and
  $\mathbf{H}$ do not commute (`exists_literal_model_obs_counterexample`). The repaired definition
  `modelObsOperator G H = H * G.pinv` satisfies `modelObsOperator G H * G = H` whenever `G.mulVec`
  is injective (`modelObsOperator_mul_of_injective`), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_02272

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix Topology

/-! ### 1. Repaired model observation operator and factor-order counterexample -/

section ModelObservationOperator

/-- For the reference model (`G = 1`), the repaired model observation operator equals `H`. -/
@[simp]
theorem modelObsOperator_one {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    (H : Matrix ny nx ℝ) :
    modelObsOperator (1 : Matrix nx nx ℝ) H = H := by
  rw [modelObsOperator_def, Matrix.pinv_one, Matrix.mul_one]

/-- When `G` has injective `mulVec`, right-composing `modelObsOperator G H` with `G` recovers the
reference observation operator `H`. -/
theorem modelObsOperator_mul_of_injective {nx nm ny : Type*} [Fintype nx] [Fintype nm]
    {G : Matrix nm nx ℝ} (H : Matrix ny nx ℝ) (hG : Function.Injective G.mulVec) :
    modelObsOperator G H * G = H := by
  classical
  have hdet : IsUnit (Gᴴ * G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective G).mpr hG)
  rw [modelObsOperator_def, Matrix.mul_assoc, Matrix.pinv_eq_of_mulVec_injective hG,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- When `G` has injective `mulVec`, applying `modelObsOperator G H` to a projected state `G *ᵥ x`
agrees with `H *ᵥ x`. -/
theorem modelObsOperator_mulVec_of_injective {nx nm ny : Type*} [Fintype nx] [Fintype nm]
    {G : Matrix nm nx ℝ} (H : Matrix ny nx ℝ) (hG : Function.Injective G.mulVec) (x : nx → ℝ) :
    modelObsOperator G H *ᵥ (G *ᵥ x) = H *ᵥ x := by
  rw [Matrix.mulVec_mulVec, modelObsOperator_mul_of_injective H hG]

/-- Exact innovation consistency for an injective model-space mapping `G`: evaluating the model
innovation on `G *ᵥ x` under `modelObsOperator G H` reproduces the reference innovation
`innovationVec H y x`. -/
theorem innovationVec_modelObsOperator_of_injective {nx nm ny : Type*} [Fintype nx] [Fintype nm]
    {G : Matrix nm nx ℝ} (H : Matrix ny nx ℝ) (hG : Function.Injective G.mulVec)
    (y : ny → ℝ) (x : nx → ℝ) :
    innovationVec (modelObsOperator G H) y (G *ᵥ x) = innovationVec H y x := by
  rw [innovationVec_def, innovationVec_def, modelObsOperator_mulVec_of_injective H hG]

/-- Concrete `Fin 2` counterexample showing that the literal unreversed product `G.pinv * H`
fails `(G.pinv * H) * G = H` and distorts the innovation vector even when `G` is invertible (hence
injective). -/
theorem exists_literal_model_obs_counterexample :
    ∃ (G H : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ),
      Function.Injective G.mulVec ∧
      (G.pinv * H) * G ≠ H ∧
      innovationVec (G.pinv * H) y (G *ᵥ x) ≠ innovationVec H y x := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Ginv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1]
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := ![0, 0]
  have hGGinv : G * Ginv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Ginv]
  have hGinvG : Ginv * G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Ginv]
  have hUnit : IsUnit G := ⟨⟨G, Ginv, hGGinv, hGinvG⟩, rfl⟩
  have hG_inj : Function.Injective G.mulVec := by
    intro u v huv
    calc
      u = (Ginv * G) *ᵥ u := by rw [hGinvG, Matrix.one_mulVec]
      _ = Ginv *ᵥ (G *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = Ginv *ᵥ (G *ᵥ v) := by rw [huv]
      _ = (Ginv * G) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
      _ = v := by rw [hGinvG, Matrix.one_mulVec]
  have hMP : G.pinv = Ginv := by
    rw [hUnit.pinv_eq_inv]
    exact Matrix.inv_eq_left_inv hGinvG
  refine ⟨G, H, x, y, hG_inj, ?_, ?_⟩
  · intro hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    rw [hMP] at h01
    simp [G, Ginv, H, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hInnov
    have h0 := congr_fun hInnov 0
    rw [innovationVec_apply, innovationVec_apply, hMP] at h0
    simp [G, Ginv, H, x, y, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h0

end ModelObservationOperator

/-! ### 2. Desroziers innovation covariance identity and invertible-`H` estimator -/

section DesroziersAndInvertibleEstimator

/-- Pointwise decomposition of the innovation vector $\mathbf{d} = \mathbf{y} -
\mathbf{H}\mathbf{x}^{\mathrm{f}} = \mathbf{H}\mathbf{e}^{\mathrm{f}} + \boldsymbol{\varepsilon}$
when $\mathbf{y} = \mathbf{H}\mathbf{x}^{\mathrm{t}} + \boldsymbol{\varepsilon}$ and
$\mathbf{x}^{\mathrm{f}} = \mathbf{x}^{\mathrm{t}} - \mathbf{e}^{\mathrm{f}}$. -/
theorem innovationVec_eq_mulVec_add {nx ny : Type*} [Fintype nx]
    (H : Matrix ny nx ℝ) {y ε : ny → ℝ} {xt xf ef : nx → ℝ}
    (hy : y = H *ᵥ xt + ε) (hxf : xf = xt - ef) :
    innovationVec H y xf = H *ᵥ ef + ε := by
  rw [innovationVec_def, hy, hxf, Matrix.mulVec_sub]
  abel

/-- Square-integrability of the innovation vector under square-integrable forecast and observation
errors. -/
theorem memLp_innovationVec {Ω nx ny : Type*} [MeasurableSpace Ω] [Fintype nx]
    {μ : Measure Ω} (H : Matrix ny nx ℝ)
    {y ε : Ω → ny → ℝ} {xt xf ef : Ω → nx → ℝ}
    (hy : ∀ ω, y ω = H *ᵥ xt ω + ε ω) (hxf : ∀ ω, xf ω = xt ω - ef ω)
    (hef : ∀ i, MemLp (fun ω ↦ ef ω i) 2 μ) (hε : ∀ j, MemLp (fun ω ↦ ε ω j) 2 μ) (j : ny) :
    MemLp (fun ω ↦ innovationVec H (y ω) (xf ω) j) 2 μ := by
  have hEq : (fun ω ↦ innovationVec H (y ω) (xf ω) j) =
      fun ω ↦ (H *ᵥ ef ω) j + ε ω j := by
    ext ω
    rw [innovationVec_eq_mulVec_add H (hy ω) (hxf ω), Pi.add_apply]
  rw [hEq]
  exact (memLp_mulVec H hef j).add (hε j)

/-- Zero-mean property of the innovation vector $\mathbb{E}[\mathbf{d}] = \mathbf{0}$ when the
forecast error and observation noise have zero mean. -/
theorem desroziers_vecMean_eq_zero {Ω nx ny : Type*} [MeasurableSpace Ω] [Fintype nx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : Matrix ny nx ℝ)
    {y ε : Ω → ny → ℝ} {xt xf ef : Ω → nx → ℝ}
    (hy : ∀ ω, y ω = H *ᵥ xt ω + ε ω) (hxf : ∀ ω, xf ω = xt ω - ef ω)
    (hef_lp : ∀ i, MemLp (fun ω ↦ ef ω i) 2 μ) (hε_lp : ∀ j, MemLp (fun ω ↦ ε ω j) 2 μ)
    (hef_mean : vecMean μ ef = 0) (hε_mean : vecMean μ ε = 0) :
    vecMean μ (fun ω ↦ innovationVec H (y ω) (xf ω)) = 0 := by
  have hEq : (fun ω ↦ innovationVec H (y ω) (xf ω)) = fun ω ↦ H *ᵥ ef ω + ε ω :=
    funext fun ω ↦ innovationVec_eq_mulVec_add H (hy ω) (hxf ω)
  have hef_int : ∀ i, Integrable (fun ω ↦ ef ω i) μ :=
    fun i ↦ (hef_lp i).integrable one_le_two
  have hHef_int : ∀ j, Integrable (fun ω ↦ (H *ᵥ ef ω) j) μ :=
    fun j ↦ (memLp_mulVec H hef_lp j).integrable one_le_two
  have hε_int : ∀ j, Integrable (fun ω ↦ ε ω j) μ :=
    fun j ↦ (hε_lp j).integrable one_le_two
  rw [hEq, vecMean_add hHef_int hε_int, vecMean_mulVec H hef_int, hef_mean, hε_mean,
    Matrix.mulVec_zero, add_zero]

/-- Desroziers innovation covariance identity $\mathrm{Cov}(\mathbf{d}) =
\mathbf{H}\mathbf{P}^{\mathrm{f}}\mathbf{H}^\top + \mathbf{R}$ for uncorrelated forecast and
observation errors. -/
theorem desroziers_vecCov_eq {Ω nx ny : Type*} [MeasurableSpace Ω] [Fintype nx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : Matrix ny nx ℝ)
    {Pf : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    {y ε : Ω → ny → ℝ} {xt xf ef : Ω → nx → ℝ}
    (hy : ∀ ω, y ω = H *ᵥ xt ω + ε ω) (hxf : ∀ ω, xf ω = xt ω - ef ω)
    (hef_lp : ∀ i, MemLp (fun ω ↦ ef ω i) 2 μ) (hε_lp : ∀ j, MemLp (fun ω ↦ ε ω j) 2 μ)
    (huncorr : IsVecUncorrelated μ ef ε) (hPf : vecCov μ ef = Pf) (hR : vecCov μ ε = R) :
    vecCov μ (fun ω ↦ innovationVec H (y ω) (xf ω)) = H * Pf * Hᵀ + R := by
  have hEq : (fun ω ↦ innovationVec H (y ω) (xf ω)) = fun ω ↦ H *ᵥ ef ω + ε ω :=
    funext fun ω ↦ innovationVec_eq_mulVec_add H (hy ω) (hxf ω)
  have hHuncorr : IsVecUncorrelated μ (fun ω ↦ H *ᵥ ef ω) ε :=
    isVecUncorrelated_mulVec_left hef_lp hε_lp huncorr H
  rw [hEq, vecCov_add_of_isVecUncorrelated (memLp_mulVec H hef_lp) hε_lp hHuncorr,
    vecCov_mulVec H hef_lp, hPf, hR]

/-- Entrywise second-moment Desroziers identity $\mathbb{E}[d_i d_j] =
(\mathbf{H}\mathbf{P}^{\mathrm{f}}\mathbf{H}^\top + \mathbf{R})_{i,j}$ under zero-mean
uncorrelated forecast and observation errors. -/
theorem desroziers_second_moment_apply {Ω nx ny : Type*} [MeasurableSpace Ω] [Fintype nx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : Matrix ny nx ℝ)
    {Pf : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    {y ε : Ω → ny → ℝ} {xt xf ef : Ω → nx → ℝ}
    (hy : ∀ ω, y ω = H *ᵥ xt ω + ε ω) (hxf : ∀ ω, xf ω = xt ω - ef ω)
    (hef_lp : ∀ i, MemLp (fun ω ↦ ef ω i) 2 μ) (hε_lp : ∀ j, MemLp (fun ω ↦ ε ω j) 2 μ)
    (hef_mean : vecMean μ ef = 0) (hε_mean : vecMean μ ε = 0)
    (huncorr : IsVecUncorrelated μ ef ε) (hPf : vecCov μ ef = Pf) (hR : vecCov μ ε = R)
    (i j : ny) :
    (∫ ω, innovationVec H (y ω) (xf ω) i * innovationVec H (y ω) (xf ω) j ∂μ) =
      (H * Pf * Hᵀ + R) i j := by
  have hmean := desroziers_vecMean_eq_zero H hy hxf hef_lp hε_lp hef_mean hε_mean
  have hcov := congr_fun (congr_fun
    (desroziers_vecCov_eq H hy hxf hef_lp hε_lp huncorr hPf hR) i) j
  have hmi : ∫ ω, (y ω i - (H *ᵥ xf ω) i) ∂μ = 0 := by
    simpa [vecMean_apply, innovationVec_apply] using congr_fun hmean i
  have hmj : ∫ ω, (y ω j - (H *ᵥ xf ω) j) ∂μ = 0 := by
    simpa [vecMean_apply, innovationVec_apply] using congr_fun hmean j
  rw [← hcov, vecCov_apply, covariance]
  simp [hmi, hmj]

/-- Empirical single-realization innovation outer-product matrix $\mathbf{d}\mathbf{d}^\top$. -/
def empInnovCov {ny : Type*} (d : ny → ℝ) : Matrix ny ny ℝ :=
  Matrix.of fun i j ↦ d i * d j

/-- Unapplied definitional unfolding of `empInnovCov`. -/
lemma empInnovCov_def {ny : Type*} :
    empInnovCov (ny := ny) = fun d ↦ Matrix.of fun i j ↦ d i * d j := by rfl

@[simp, grind =]
lemma empInnovCov_apply {ny : Type*} (d : ny → ℝ) (i j : ny) :
    empInnovCov d i j = d i * d j := by rfl

/-- Invertible-observation model error covariance estimator
$\hat{\mathbf{Q}} = \mathbf{H}^{-1}(\mathbf{S} - \mathbf{R} -
\mathbf{H}\mathbf{P}^{\mathrm{p}}\mathbf{H}^\top)\mathbf{H}^{-\top}$. -/
noncomputable def modelErrorEstInvertible {nx : Type*} [Fintype nx] [DecidableEq nx]
    (H innovCov R Pp : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  H⁻¹ * (innovCov - R - H * Pp * Hᵀ) * (H⁻¹)ᵀ

/-- Unapplied definitional unfolding of `modelErrorEstInvertible`. -/
lemma modelErrorEstInvertible_def {nx : Type*} [Fintype nx] [DecidableEq nx]
    (H innovCov R Pp : Matrix nx nx ℝ) :
    modelErrorEstInvertible H innovCov R Pp =
      H⁻¹ * (innovCov - R - H * Pp * Hᵀ) * (H⁻¹)ᵀ := by rfl

@[simp, grind =]
lemma modelErrorEstInvertible_apply {nx : Type*} [Fintype nx] [DecidableEq nx]
    (H innovCov R Pp : Matrix nx nx ℝ) (i j : nx) :
    modelErrorEstInvertible H innovCov R Pp i j =
      (H⁻¹ * (innovCov - R - H * Pp * Hᵀ) * (H⁻¹)ᵀ) i j := by rfl

/-- Exact algebraic recovery of the model error covariance `Q` by `modelErrorEstInvertible` when
`H` is invertible and `innovCov = H * (Pp + Q) * Hᵀ + R`. -/
theorem modelErrorEstInvertible_exact_recovery {nx : Type*} [Fintype nx] [DecidableEq nx]
    {H innovCov R Pp Q : Matrix nx nx ℝ} (hH : IsUnit H)
    (hInnov : innovCov = H * (Pp + Q) * Hᵀ + R) :
    modelErrorEstInvertible H innovCov R Pp = Q := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hres : innovCov - R - H * Pp * Hᵀ = H * Q * Hᵀ := by
    rw [hInnov, Matrix.mul_add, Matrix.add_mul]
    abel
  have hRinv : Hᵀ * (H⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one]
  calc
    modelErrorEstInvertible H innovCov R Pp
      = H⁻¹ * (H * Q * Hᵀ) * (H⁻¹)ᵀ := by rw [modelErrorEstInvertible_def, hres]
    _ = (H⁻¹ * H) * Q * (Hᵀ * (H⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = Q := by rw [Matrix.nonsing_inv_mul _ hdet, hRinv, Matrix.one_mul, Matrix.mul_one]

/-- Exact recovery of `Q` when the forecast covariance propagates via `forecastCovProp M Pa Q`. -/
theorem modelErrorEstInvertible_forecastCovProp {nx : Type*} [Fintype nx] [DecidableEq nx]
    {H innovCov R M Pa Q : Matrix nx nx ℝ} (hH : IsUnit H)
    (hInnov : innovCov = H * forecastCovProp M Pa Q * Hᵀ + R) :
    modelErrorEstInvertible H innovCov R (predictabilityCov M Pa) = Q := by
  rw [forecastCovProp_def] at hInnov
  exact modelErrorEstInvertible_exact_recovery hH hInnov

/-- Entrywise unbiasedness of the single-realization estimator
`modelErrorEstInvertible H (empInnovCov (d ω)) R Pp` when `Pf = Pp + Q` and `H` is invertible. -/
theorem modelErrorEstInvertible_single_realization_unbiased {Ω nx : Type*}
    [MeasurableSpace Ω] [Fintype nx] [DecidableEq nx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H R Pp Q : Matrix nx nx ℝ}
    {y ε xt xf ef : Ω → nx → ℝ} (hH : IsUnit H)
    (hy : ∀ ω, y ω = H *ᵥ xt ω + ε ω) (hxf : ∀ ω, xf ω = xt ω - ef ω)
    (hef_lp : ∀ i, MemLp (fun ω ↦ ef ω i) 2 μ) (hε_lp : ∀ j, MemLp (fun ω ↦ ε ω j) 2 μ)
    (hef_mean : vecMean μ ef = 0) (hε_mean : vecMean μ ε = 0)
    (huncorr : IsVecUncorrelated μ ef ε)
    (hPf : vecCov μ ef = Pp + Q) (hR : vecCov μ ε = R) (i j : nx) :
    (∫ ω, modelErrorEstInvertible H
        (empInnovCov (innovationVec H (y ω) (xf ω))) R Pp i j ∂μ) = Q i j := by
  let d : Ω → nx → ℝ := fun ω ↦ innovationVec H (y ω) (xf ω)
  have hd_lp : ∀ k, MemLp (fun ω ↦ d ω k) 2 μ :=
    memLp_innovationVec H hy hxf hef_lp hε_lp
  have hd_prod_int : ∀ a b : nx, Integrable (fun ω ↦ d ω a * d ω b) μ :=
    fun a b ↦ (hd_lp a).integrable_mul (hd_lp b)
  have hd_sec : ∀ a b : nx, ∫ ω, d ω a * d ω b ∂μ = (H * (Pp + Q) * Hᵀ + R) a b :=
    desroziers_second_moment_apply H hy hxf hef_lp hε_lp hef_mean hε_mean huncorr hPf hR
  let S : Matrix nx nx ℝ := H * (Pp + Q) * Hᵀ + R
  have hEntry_int : ∀ a b : nx, Integrable
      (fun ω ↦ (empInnovCov (d ω) - R - H * Pp * Hᵀ) a b) μ := by
    intro a b
    simp only [Matrix.sub_apply, empInnovCov_apply]
    exact ((hd_prod_int a b).sub (integrable_const _)).sub (integrable_const _)
  have hEntry_eq : ∀ a b : nx,
      (∫ ω, (empInnovCov (d ω) - R - H * Pp * Hᵀ) a b ∂μ) =
        (S - R - H * Pp * Hᵀ) a b := by
    intro a b
    have h1 : Integrable (fun ω ↦ d ω a * d ω b - R a b) μ :=
      (hd_prod_int a b).sub (integrable_const (R a b))
    calc
      (∫ ω, (empInnovCov (d ω) - R - H * Pp * Hᵀ) a b ∂μ)
        = ∫ ω, (d ω a * d ω b - R a b) - (H * Pp * Hᵀ) a b ∂μ := by
            simp only [Matrix.sub_apply, empInnovCov_apply]
      _ = (∫ ω, d ω a * d ω b - R a b ∂μ) - ∫ _ : Ω, (H * Pp * Hᵀ) a b ∂μ :=
            integral_sub h1 (integrable_const _)
      _ = ((∫ ω, d ω a * d ω b ∂μ) - ∫ _ : Ω, R a b ∂μ) - (H * Pp * Hᵀ) a b := by
            rw [integral_sub (hd_prod_int a b) (integrable_const _)]
            simp [Measure.real]
      _ = (S - R - H * Pp * Hᵀ) a b := by
            rw [hd_sec a b]
            simp [Measure.real, S]
  have hLin : ∀ ω, modelErrorEstInvertible H (empInnovCov (d ω)) R Pp i j =
      ∑ a : nx, ∑ b : nx,
        (H⁻¹ i a * (H⁻¹)ᵀ b j) * (empInnovCov (d ω) - R - H * Pp * Hᵀ) a b := by
    intro ω
    simp only [modelErrorEstInvertible_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hLinS : modelErrorEstInvertible H S R Pp i j =
      ∑ a : nx, ∑ b : nx, (H⁻¹ i a * (H⁻¹)ᵀ b j) * (S - R - H * Pp * Hᵀ) a b := by
    simp only [modelErrorEstInvertible_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  calc
    (∫ ω, modelErrorEstInvertible H (empInnovCov (d ω)) R Pp i j ∂μ)
      = ∫ ω, ∑ a : nx, ∑ b : nx,
          (H⁻¹ i a * (H⁻¹)ᵀ b j) * (empInnovCov (d ω) - R - H * Pp * Hᵀ) a b ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall hLin)
    _ = ∑ a : nx, ∑ b : nx,
          (H⁻¹ i a * (H⁻¹)ᵀ b j) * (S - R - H * Pp * Hᵀ) a b := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            (hEntry_int a b).const_mul _]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ (hEntry_int a b).const_mul _]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_const_mul, hEntry_eq a b]
    _ = modelErrorEstInvertible H S R Pp i j := hLinS.symm
    _ = Q i j := by rw [modelErrorEstInvertible_exact_recovery hH rfl]

/-- Ensemble-filter specialization: when the predictability covariance is estimated from a
forecast ensemble `Ef` via `ensembleCovarianceMatrix Ef` and `Pf = ensembleCovarianceMatrix Ef + Q`,
the single-realization estimator is entrywise unbiased for `Q`. -/
theorem modelErrorEstInvertible_ensemble_unbiased {Ω nx : Type*} {N : ℕ}
    [MeasurableSpace Ω] [Fintype nx] [DecidableEq nx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H R Q : Matrix nx nx ℝ}
    (Ef : Fin N → nx → ℝ) {y ε xt xf ef : Ω → nx → ℝ} (hH : IsUnit H)
    (hy : ∀ ω, y ω = H *ᵥ xt ω + ε ω) (hxf : ∀ ω, xf ω = xt ω - ef ω)
    (hef_lp : ∀ i, MemLp (fun ω ↦ ef ω i) 2 μ) (hε_lp : ∀ j, MemLp (fun ω ↦ ε ω j) 2 μ)
    (hef_mean : vecMean μ ef = 0) (hε_mean : vecMean μ ε = 0)
    (huncorr : IsVecUncorrelated μ ef ε)
    (hPf : vecCov μ ef = ensembleCovarianceMatrix Ef + Q) (hR : vecCov μ ε = R) (i j : nx) :
    (∫ ω, modelErrorEstInvertible H (empInnovCov (innovationVec H (y ω) (xf ω))) R
        (ensembleCovarianceMatrix Ef) i j ∂μ) = Q i j :=
  modelErrorEstInvertible_single_realization_unbiased hH hy hxf hef_lp hε_lp hef_mean hε_mean
    huncorr hPf hR i j

end DesroziersAndInvertibleEstimator

/-! ### 3. Temporal exponential smoothing and eigenvalue-floored Frobenius projection -/

section SmoothingAndSpectralFloor

/-- Recursive temporal exponential smoothing sequence $\widetilde{Q}_0 = Q_0$,
$\widetilde{Q}_{k+1} = \delta \hat{Q}_k + (1 - \delta)\widetilde{Q}_k$. -/
def expSmoothSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (δ : ℝ) (Q₀ : E) (Qhat : ℕ → E) : ℕ → E
  | 0 => Q₀
  | k + 1 => expSmooth δ (Qhat k) (expSmoothSeq δ Q₀ Qhat k)

@[simp, grind =]
lemma expSmoothSeq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (δ : ℝ) (Q₀ : E) (Qhat : ℕ → E) :
    expSmoothSeq δ Q₀ Qhat 0 = Q₀ := by rfl

@[simp, grind =]
lemma expSmoothSeq_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (δ : ℝ) (Q₀ : E) (Qhat : ℕ → E) (k : ℕ) :
    expSmoothSeq δ Q₀ Qhat (k + 1) =
      expSmooth δ (Qhat k) (expSmoothSeq δ Q₀ Qhat k) := by rfl

/-- Single-step symmetry preservation of `expSmooth`. -/
theorem isSymm_expSmooth {nx : Type*} (δ : ℝ) {Qhat Qtilde : Matrix nx nx ℝ}
    (hQhat : Qhat.IsSymm) (hQtilde : Qtilde.IsSymm) :
    (expSmooth δ Qhat Qtilde).IsSymm := by
  rw [expSmooth_def]
  exact (hQhat.smul δ).add (hQtilde.smul (1 - δ))

/-- Symmetry preservation along the recursive sequence `expSmoothSeq` for any real weight `δ`. -/
theorem isSymm_expSmoothSeq {nx : Type*} (δ : ℝ) {Q₀ : Matrix nx nx ℝ}
    {Qhat : ℕ → Matrix nx nx ℝ} (hQ₀ : Q₀.IsSymm) (hQhat : ∀ k, (Qhat k).IsSymm) (k : ℕ) :
    (expSmoothSeq δ Q₀ Qhat k).IsSymm := by
  induction k with
  | zero => exact hQ₀
  | succ k ih => exact isSymm_expSmooth δ (hQhat k) ih

/-- Convex-combination positive semidefiniteness preservation of `expSmooth` for `0 ≤ δ ≤ 1`. -/
theorem posSemidef_expSmooth {nx : Type*} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {Qhat Qtilde : Matrix nx nx ℝ} (hQhat : Qhat.PosSemidef) (hQtilde : Qtilde.PosSemidef) :
    (expSmooth δ Qhat Qtilde).PosSemidef := by
  rw [expSmooth_def]
  exact (hQhat.smul hδ₀).add (hQtilde.smul (sub_nonneg.mpr hδ₁))

/-- Positive semidefiniteness preservation along `expSmoothSeq` when `0 ≤ δ ≤ 1` and both `Q₀`
and every input `Qhat k` are positive semidefinite. -/
theorem posSemidef_expSmoothSeq {nx : Type*} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {Q₀ : Matrix nx nx ℝ} {Qhat : ℕ → Matrix nx nx ℝ}
    (hQ₀ : Q₀.PosSemidef) (hQhat : ∀ k, (Qhat k).PosSemidef) (k : ℕ) :
    (expSmoothSeq δ Q₀ Qhat k).PosSemidef := by
  induction k with
  | zero => exact hQ₀
  | succ k ih => exact posSemidef_expSmooth hδ₀ hδ₁ (hQhat k) ih

/-- Closed-form geometric-weights formula for `expSmoothSeq`. -/
theorem expSmoothSeq_eq_geom_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (δ : ℝ) (Q₀ : E) (Qhat : ℕ → E) (k : ℕ) :
    expSmoothSeq δ Q₀ Qhat k =
      (1 - δ) ^ k • Q₀ + δ • ∑ j ∈ Finset.range k, (1 - δ) ^ (k - 1 - j) • Qhat j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [expSmoothSeq_succ, expSmooth_def, ih, smul_add, smul_smul, ← pow_succ']
    have hsum :
        ∑ j ∈ Finset.range (k + 1), (1 - δ) ^ (k + 1 - 1 - j) • Qhat j =
          (1 - δ) • (∑ j ∈ Finset.range k, (1 - δ) ^ (k - 1 - j) • Qhat j) + Qhat k := by
      rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k - j = k - 1 - j + 1 := by omega
      rw [hexp, pow_succ', mul_smul]
    rw [hsum, smul_add, smul_comm (1 - δ) δ]
    abel

/-- Exact exponential error decay of `expSmoothSeq` when smoothing a constant target `Q`. -/
theorem expSmoothSeq_const_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (δ : ℝ) (Q₀ Q : E) (k : ℕ) :
    expSmoothSeq δ Q₀ (fun _ ↦ Q) k - Q = (1 - δ) ^ k • (Q₀ - Q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        δ • Q + (1 - δ) • expSmoothSeq δ Q₀ (fun _ ↦ Q) k - Q =
          (1 - δ) • (expSmoothSeq δ Q₀ (fun _ ↦ Q) k - Q) := by
      module
    rw [expSmoothSeq_succ, expSmooth_def, hsplit, ih, smul_smul, ← pow_succ']

/-- Asymptotic convergence of `expSmoothSeq` to a constant target `Q` in any seminormed real
module when `0 < δ < 1`. -/
theorem tendsto_expSmoothSeq_const {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (Q₀ Q : E) :
    Tendsto (fun k ↦ expSmoothSeq δ Q₀ (fun _ ↦ Q) k) atTop (𝓝 Q) := by
  have habs : |1 - δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - δ) ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hlim : Tendsto (fun k : ℕ ↦ Q + (1 - δ) ^ k • (Q₀ - Q)) atTop
      (𝓝 (Q + (0 : ℝ) • (Q₀ - Q))) :=
    tendsto_const_nhds.add (hpow.smul_const (Q₀ - Q))
  rw [zero_smul, add_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [← expSmoothSeq_const_sub, add_sub_cancel]

/-- Small-`δ` positive semidefinite retention: if `Qtilde - α • 1` is positive semidefinite with
margin `0 < α` and an indefinite noisy estimate `Qhat` has eigenvalues bounded below by `-M`
(`(Qhat + M • 1).PosSemidef` with `0 ≤ M`), then choosing `0 ≤ δ` with `δ * (α + M) ≤ α` keeps
`expSmooth δ Qhat Qtilde` positive semidefinite. -/
theorem posSemidef_expSmooth_of_margin {nx : Type*} [DecidableEq nx]
    {δ α M : ℝ} {Qhat Qtilde : Matrix nx nx ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ) (hδ_bound : δ * (α + M) ≤ α)
    (hQtilde : (Qtilde - α • (1 : Matrix nx nx ℝ)).PosSemidef)
    (hQhat : (Qhat + M • (1 : Matrix nx nx ℝ)).PosSemidef) :
    (expSmooth δ Qhat Qtilde).PosSemidef := by
  have hδ₁ : δ ≤ 1 := by nlinarith
  have hmargin : 0 ≤ α - δ * (α + M) := sub_nonneg.mpr hδ_bound
  have hdecomp : expSmooth δ Qhat Qtilde =
      δ • (Qhat + M • (1 : Matrix nx nx ℝ)) +
        (1 - δ) • (Qtilde - α • (1 : Matrix nx nx ℝ)) +
        (α - δ * (α + M)) • (1 : Matrix nx nx ℝ) := by
    rw [expSmooth_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  exact ((hQhat.smul hδ₀).add (hQtilde.smul (sub_nonneg.mpr hδ₁))).add
    (Matrix.PosSemidef.one.smul hmargin)

/-- Quadratic lead-time model error covariance initialization $\widetilde{\mathbf{Q}}(t_0) k^2$
at forecast lead multiple `k`. -/
def leadTimeInitCov {E : Type*} [SMul ℝ E] (Q₀ : E) (k : ℕ) : E :=
  ((k : ℝ) ^ 2) • Q₀

/-- Unapplied definitional unfolding of `leadTimeInitCov`. -/
lemma leadTimeInitCov_def {E : Type*} [SMul ℝ E] (Q₀ : E) :
    leadTimeInitCov Q₀ = fun k : ℕ ↦ ((k : ℝ) ^ 2) • Q₀ := by rfl

@[simp, grind =]
lemma leadTimeInitCov_apply {E : Type*} [SMul ℝ E] (Q₀ : E) (k : ℕ) :
    leadTimeInitCov Q₀ k = ((k : ℝ) ^ 2) • Q₀ := by rfl

/-- Positive semidefiniteness of the quadratic lead-time initialization `leadTimeInitCov Q₀ k`. -/
theorem posSemidef_leadTimeInitCov {nx : Type*} {Q₀ : Matrix nx nx ℝ}
    (hQ₀ : Q₀.PosSemidef) (k : ℕ) :
    (leadTimeInitCov Q₀ k).PosSemidef := by
  rw [leadTimeInitCov_apply]
  exact hQ₀.smul (sq_nonneg (k : ℝ))

/-- Shifting a real Hermitian (symmetric) matrix by `ε • 1` preserves `IsHermitian`. -/
theorem isHermitian_sub_smul_one {n : Type*} [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (ε : ℝ) :
    (A - ε • (1 : Matrix n n ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_one, hA.eq]

/-- Eigenvalue-floored symmetric matrix projection restoring $\lambda_{\min} \ge \varepsilon$ via
the shifted spectral positive part $(\mathbf{A} - \varepsilon \mathbf{I})_+ +
\varepsilon \mathbf{I}$. -/
noncomputable def spectralFloor {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ :=
  (isHermitian_sub_smul_one hA ε).posSemidefPart + ε • 1

/-- Definitional unfolding of `spectralFloor`. -/
lemma spectralFloor_def {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    spectralFloor ε hA = (isHermitian_sub_smul_one hA ε).posSemidefPart + ε • 1 := by rfl

@[simp]
lemma spectralFloor_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    spectralFloor ε hA - ε • 1 = (isHermitian_sub_smul_one hA ε).posSemidefPart :=
  add_sub_cancel_right _ _

/-- Symmetry (`IsHermitian`) of `spectralFloor ε hA`. -/
theorem isHermitian_spectralFloor {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (spectralFloor ε hA).IsHermitian := by
  rw [spectralFloor_def, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, Matrix.conjTranspose_one,
    (isHermitian_sub_smul_one hA ε).isHermitian_posSemidefPart.eq]

/-- Eigenvalue floor guarantee in Loewner order: `spectralFloor ε hA - ε • 1` is positive
semidefinite. -/
theorem posSemidef_spectralFloor_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (spectralFloor ε hA - ε • 1).PosSemidef := by
  rw [spectralFloor_sub_smul_one]
  exact (isHermitian_sub_smul_one hA ε).posSemidef_posSemidefPart

/-- When `0 ≤ ε`, `spectralFloor ε hA` is positive semidefinite. -/
theorem posSemidef_spectralFloor {n : Type*} [Fintype n] [DecidableEq n]
    {ε : ℝ} (hε : 0 ≤ ε) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (spectralFloor ε hA).PosSemidef := by
  rw [spectralFloor_def]
  exact (isHermitian_sub_smul_one hA ε).posSemidef_posSemidefPart.add
    (Matrix.PosSemidef.one.smul hε)

/-- When `0 < ε`, `spectralFloor ε hA` is strictly positive definite. -/
theorem posDef_spectralFloor {n : Type*} [Fintype n] [DecidableEq n]
    {ε : ℝ} (hε : 0 < ε) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (spectralFloor ε hA).PosDef := by
  rw [spectralFloor_def, add_comm]
  exact (Matrix.PosDef.one.smul hε).add_posSemidef
    (isHermitian_sub_smul_one hA ε).posSemidef_posSemidefPart

/-- Equivalence between Loewner lower bound `(B - ε • 1).PosSemidef` and spectral floor
`∀ i, ε ≤ hB.eigenvalues i` ($\lambda_{\min}(\mathbf{B}) \ge \varepsilon$) for real Hermitian
`B`. -/
theorem posSemidef_sub_smul_one_iff_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) (ε : ℝ) :
    (B - ε • (1 : Matrix n n ℝ)).PosSemidef ↔ ∀ i : n, ε ≤ hB.eigenvalues i := by
  refine ⟨fun hpsd i ↦ ?_, fun hle ↦ ?_⟩
  · let v : n → ℝ := (hB.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hB.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hB.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at h1
      exact h1
    have hv_eig : v ⬝ᵥ (B *ᵥ v) = hB.eigenvalues i := by
      have heig := hB.eigenvalues_eq i
      simpa [v, star_trivial] using heig.symm
    have hnonneg : 0 ≤ star v ⬝ᵥ ((B - ε • (1 : Matrix n n ℝ)) *ᵥ v) :=
      hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv_eig, hv_norm, mul_one] at hnonneg
    linarith
  · have hD : (Matrix.diagonal (fun i : n ↦ hB.eigenvalues i - ε)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hle i)
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) - ε • (1 : Matrix n n ℝ) =
        Matrix.diagonal (fun i : n ↦ hB.eigenvalues i - ε) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdecomp : B - ε • (1 : Matrix n n ℝ) =
        (hB.eigenvectorUnitary : Matrix n n ℝ) *
          Matrix.diagonal (fun i : n ↦ hB.eigenvalues i - ε) *
          (hB.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
      conv_lhs => rw [hB.spectral_theorem]
      rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hB.eigenvectorUnitary),
        ← map_smul, ← map_sub, hdiag, Unitary.conjStarAlgAut_apply]
      rfl
    rw [hdecomp]
    exact hD.mul_mul_conjTranspose_same (hB.eigenvectorUnitary : Matrix n n ℝ)

/-- Every eigenvalue of `spectralFloor ε hA` is at least `ε`. -/
theorem forall_eigenvalues_spectralFloor_ge {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    ε ≤ (isHermitian_spectralFloor ε hA).eigenvalues i :=
  (posSemidef_sub_smul_one_iff_eigenvalues (isHermitian_spectralFloor ε hA) ε).mp
    (posSemidef_spectralFloor_sub_smul_one ε hA) i

/-- Fixed-point characterization: `spectralFloor ε hA = A` if and only if `A - ε • 1` is already
positive semidefinite. -/
@[simp]
theorem spectralFloor_eq_self_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    spectralFloor ε hA = A ↔ (A - ε • 1).PosSemidef := by
  rw [spectralFloor_def, ← eq_sub_iff_add_eq]
  exact (isHermitian_sub_smul_one hA ε).posSemidefPart_eq_self_iff

/-- Continuous functional calculus characterization: `spectralFloor ε hA` equals
`cfc (fun t ↦ max t ε) A`. -/
theorem spectralFloor_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    spectralFloor ε hA = cfc (fun t : ℝ ↦ max t ε) A := by
  refine Matrix.toEuclideanLin.injective (hA.eigenvectorBasis.toBasis.ext fun k ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis]
  let vk : EuclideanSpace ℝ n := hA.eigenvectorBasis k
  have heig : A.toEuclideanLin vk = hA.eigenvalues k • vk := by
    ext i
    have hmv := congr_fun (hA.mulVec_eigenvectorBasis k) i
    simpa [vk, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hmv
  have h1 : (1 : Matrix n n ℝ).toEuclideanLin vk = vk := by
    ext i
    simp [Matrix.toEuclideanLin]
  have heig_shift : (A - ε • (1 : Matrix n n ℝ)).toEuclideanLin vk =
      (hA.eigenvalues k - ε) • vk := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, heig, h1, sub_smul]
  have hpos :=
    (isHermitian_sub_smul_one hA ε).toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul
      (μ := hA.eigenvalues k - ε) (by simpa using heig_shift)
  have hcfc := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ max t ε)
    (μ := hA.eigenvalues k) (by simpa using heig)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hpos hcfc
  have hmax : max (hA.eigenvalues k - ε) 0 + ε = max (hA.eigenvalues k) ε := by
    cases le_total (hA.eigenvalues k - ε) 0 with
    | inl hle =>
      rw [max_eq_right hle, zero_add, max_eq_right (by linarith)]
    | inr hge =>
      rw [max_eq_left hge, sub_add_cancel, max_eq_left (by linarith)]
  dsimp only [vk] at hpos hcfc h1
  rw [spectralFloor_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hpos, h1, hcfc, ← add_smul, hmax]

/-- Spectral decomposition formula for `spectralFloor`: diagonalizing `A` in its orthonormal
eigenvector basis and replacing every eigenvalue $\lambda_i < \varepsilon$ by $\varepsilon$. -/
theorem spectralFloor_eq_conjStarAlgAut {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    spectralFloor ε hA =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ max (hA.eigenvalues i) ε)) := by
  rw [spectralFloor_eq_cfc, hA.cfc_eq]
  rfl

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius

/-- Best Frobenius approximation with eigenvalue floor `ε`: for every matrix `B` satisfying
`(B - ε • 1).PosSemidef`, `spectralFloor ε hA` is at least as close to `A` in the Frobenius norm
as `B`. -/
theorem frobenius_norm_sub_spectralFloor_le {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : (B - ε • 1).PosSemidef) :
    ‖A - spectralFloor ε hA‖ ≤ ‖A - B‖ := by
  have hL : A - spectralFloor ε hA =
      (A - ε • 1) - (isHermitian_sub_smul_one hA ε).posSemidefPart := by
    rw [spectralFloor_def]
    abel
  have hR : A - B = (A - ε • 1) - (B - ε • 1) := by abel
  rw [hL, hR]
  exact (isHermitian_sub_smul_one hA ε).frobenius_norm_sub_posSemidefPart_le hB

/-- Eigenvalue-condition form of best Frobenius approximation: for every symmetric matrix `B` whose
eigenvalues all satisfy `ε ≤ hB.eigenvalues i`, `spectralFloor ε hA` minimizes `‖A - B‖_F`. -/
theorem frobenius_norm_sub_spectralFloor_le_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBeig : ∀ i : n, ε ≤ hB.eigenvalues i) :
    ‖A - spectralFloor ε hA‖ ≤ ‖A - B‖ :=
  frobenius_norm_sub_spectralFloor_le ε hA
    ((posSemidef_sub_smul_one_iff_eigenvalues hB ε).mpr hBeig)

/-- Uniqueness of the Frobenius-nearest matrix with eigenvalue floor `ε`: among all matrices `B`
with `(B - ε • 1).PosSemidef`, equality of Frobenius distance to `A` holds if and only if
`B = spectralFloor ε hA`. -/
theorem frobenius_norm_sub_spectralFloor_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : (B - ε • 1).PosSemidef) :
    ‖A - B‖ = ‖A - spectralFloor ε hA‖ ↔ B = spectralFloor ε hA := by
  have hL : A - spectralFloor ε hA =
      (A - ε • 1) - (isHermitian_sub_smul_one hA ε).posSemidefPart := by
    rw [spectralFloor_def]
    abel
  have hR : A - B = (A - ε • 1) - (B - ε • 1) := by abel
  rw [hL, hR, (isHermitian_sub_smul_one hA ε).frobenius_norm_sub_posSemidefPart_eq_iff hB,
    spectralFloor_def, sub_eq_iff_eq_add]

/-- Eigenvalue-condition uniqueness of `spectralFloor ε hA` among all symmetric matrices `B` with
`∀ i, ε ≤ hB.eigenvalues i`. -/
theorem frobenius_norm_sub_spectralFloor_eq_iff_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBeig : ∀ i : n, ε ≤ hB.eigenvalues i) :
    ‖A - B‖ = ‖A - spectralFloor ε hA‖ ↔ B = spectralFloor ε hA :=
  frobenius_norm_sub_spectralFloor_eq_iff ε hA
    ((posSemidef_sub_smul_one_iff_eigenvalues hB ε).mpr hBeig)

end FrobeniusOptimality

end SmoothingAndSpectralFloor

end Papers.arxiv_2202_02272
