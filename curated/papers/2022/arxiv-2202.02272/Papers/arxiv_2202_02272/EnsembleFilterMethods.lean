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

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Papers.arxiv_2202_02272.Defs
public import Papers.arxiv_2202_02272.LeftMultipliedEsrf

/-!
# Perturbation Sharing, Stochastic Additive Inflation, MM-EnKF Algorithms, and Inflation

Ensemble perturbation sharing, stochastic Gaussian additive model-error inflation, MM-EnKF
Methods 1 and 2, and multiplicative covariance inflation for `arXiv:2202.02272v1`:
1. **Ensemble perturbation sharing & stochastic Gaussian additive inflation**: `perturbEnsemble`,
   `mapEnsemble`, linear perturbation-sharing identities, memberwise mean/covariance shift
   `vecMean_add_gaussian_perturb` / `vecCov_add_gaussian_perturb`, and unbiased expected sample
   covariance inflation `integral_ensembleCovarianceMatrix_perturbEnsemble` and
   `integral_ensembleCovarianceMatrix_perturbEnsemble_gaussian`.
2. **MM-EnKF Methods 1 and 2**: `EnsembleDaStep`, `daFoldEnsemble`, `mmEnkfMethod1Forecast`,
   `mmEnkfMethod1Step`, `method2Order`, `concatSuperensemble`, `splitSuperensemble`,
   `mmEnkfMethod2Forecast`, `mmEnkfMethod2Step`, and `leftEsrfStep` specializations.
3. **Multiplicative covariance inflation and temporal smoothing**: `inflationEstimator`,
   probability-space expected numerator positivity and unbiasedness, zero-innovation negativity
   witness, exact `expSmooth` threshold under negative single-epoch estimates, and moment scaling
   of `inflateEnsemble (Real.sqrt lam)`.

## Main declarations

* `Papers.arxiv_2202_02272.perturbEnsemble`, `Papers.arxiv_2202_02272.mapEnsemble`,
  `Papers.arxiv_2202_02272.vecMean_add_gaussian_perturb`,
  `Papers.arxiv_2202_02272.vecCov_add_gaussian_perturb`,
  `Papers.arxiv_2202_02272.integral_ensembleCovarianceMatrix_perturbEnsemble`,
  `Papers.arxiv_2202_02272.integral_ensembleCovarianceMatrix_perturbEnsemble_gaussian`,
  `Papers.arxiv_2202_02272.EnsembleDaStep`, `Papers.arxiv_2202_02272.daFoldEnsemble`,
  `Papers.arxiv_2202_02272.mmEnkfMethod1Forecast`,
  `Papers.arxiv_2202_02272.mmEnkfMethod1Step`,
  `Papers.arxiv_2202_02272.mmEnkfMethod1EsrfForecast`,
  `Papers.arxiv_2202_02272.mmEnkfMethod1EsrfStep`, `Papers.arxiv_2202_02272.method2Order`,
  `Papers.arxiv_2202_02272.concatSuperensemble`, `Papers.arxiv_2202_02272.splitSuperensemble`,
  `Papers.arxiv_2202_02272.mmEnkfMethod2Forecast`,
  `Papers.arxiv_2202_02272.mmEnkfMethod2Step`,
  `Papers.arxiv_2202_02272.mmEnkfMethod2EsrfForecast`,
  `Papers.arxiv_2202_02272.mmEnkfMethod2EsrfStep`.
* `Papers.arxiv_2202_02272.inflationEstimator`,
  `Papers.arxiv_2202_02272.integral_innovation_norm_sq_sub_trace`,
  `Papers.arxiv_2202_02272.integral_inflationEstimator_eq`,
  `Papers.arxiv_2202_02272.inflationEstimator_zero_lt_zero`,
  `Papers.arxiv_2202_02272.expSmooth_pos_iff_of_neg_left`,
  `Papers.arxiv_2202_02272.ensembleCovarianceMatrix_inflateEnsemble_sqrt`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`):
  * Section 2.1.2, line 320 and Algorithm 1 lines 519–521 (Gaussian additive inflation).
  * ,  (lines 324–369).
  * ,  (lines 461–482).
  * ,  (lines 483–590).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02272

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix MatrixOrder

/-! ### Ensemble perturbation sharing and MM-EnKF Methods 1 and 2 -/

section PerturbationSharing

/-- Additive model-error perturbation $\mathbf{x}_i^{\mathrm{f}} \mapsto
\mathbf{x}_i^{\mathrm{f}} + \bm{\eta}_i$ of an ensemble. -/
def perturbEnsemble {ι nx : Type*} (E η : ι → nx → ℝ) (i : ι) (x : nx) : ℝ := E i x + η i x

@[simp, grind =]
lemma perturbEnsemble_apply {ι nx : Type*} (E η : ι → nx → ℝ) (i : ι) (x : nx) :
    perturbEnsemble E η i x = E i x + η i x := by rfl

/-- Additivity of `ensembleMean` under `perturbEnsemble`. -/
theorem ensembleMean_perturbEnsemble {N : ℕ} {nx : Type*} (E η : Fin N → nx → ℝ) :
    ensembleMean (perturbEnsemble E η) = ensembleMean E + ensembleMean η := by
  ext x; simp [ensembleMean_apply, Finset.sum_add_distrib, mul_add]

/-- Memberwise application $\mathbf{E}_i \mapsto \mathcal{G}(\mathbf{E}_i)$ across an ensemble. -/
def mapEnsemble {ι nx nm : Type*} (calG : (nx → ℝ) → (nm → ℝ)) (E : ι → nx → ℝ) (i : ι) :
    nm → ℝ := calG (E i)

@[simp, grind =]
lemma mapEnsemble_apply {ι nx nm : Type*} (calG : (nx → ℝ) → (nm → ℝ))
    (E : ι → nx → ℝ) (i : ι) : mapEnsemble calG E i = calG (E i) := by rfl

@[simp]
lemma mapEnsemble_id {ι nx : Type*} (E : ι → nx → ℝ) : mapEnsemble id E = E := by rfl

section LinearMapping
variable {N : ℕ} {nx nm : Type*} [Fintype nx] (Gm : Matrix nm nx ℝ) (Ea : Fin N → nx → ℝ)

/-- Linear inter-model mapping $\mathbf{G}_m$ commutes with `ensembleMean`. -/
theorem ensembleMean_mapEnsemble_mulVec :
    ensembleMean (mapEnsemble Gm.mulVec Ea) = Gm *ᵥ ensembleMean Ea := by
  ext y
  simp only [ensembleMean_apply, mapEnsemble_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma ensembleAnomalyMatrix_mapEnsemble_mulVec :
    ensembleAnomalyMatrix (mapEnsemble Gm.mulVec Ea) = Gm * ensembleAnomalyMatrix Ea := by
  ext y i
  rw [ensembleAnomalyMatrix_apply, ensembleMean_mapEnsemble_mulVec, mapEnsemble_apply,
    Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, ensembleAnomalyMatrix_apply, ← Finset.sum_sub_distrib,
    mul_sub]

/-- Linear inter-model mapping $\mathbf{G}_m$ multiplies `normalizedAnomalyMatrix` on the left. -/
theorem normalizedAnomalyMatrix_mapEnsemble_mulVec :
    normalizedAnomalyMatrix (mapEnsemble Gm.mulVec Ea) = Gm * normalizedAnomalyMatrix Ea := by
  rw [normalizedAnomalyMatrix_def, normalizedAnomalyMatrix_def,
    ensembleAnomalyMatrix_mapEnsemble_mulVec, Matrix.mul_smul]

/-- Perturbation-sharing decomposition $\mathbf{G}_m \mathbf{E}^{\mathrm{a}} =
\overline{\mathbf{x}}_m^{\mathrm{a}} \mathbf{1}^\top + (N - 1)^{1/2} \mathbf{G}_m
\mathbf{X}^{\mathrm{a}}$ ($N \ge 2$). -/
theorem mapEnsemble_mulVec_eq_mean_add_sqrt_mul_normalizedAnomalyMatrix (hN : 2 ≤ N)
    (i : Fin N) (y : nm) :
    mapEnsemble Gm.mulVec Ea i y =
      (Gm *ᵥ ensembleMean Ea) y +
        Real.sqrt ((N : ℝ) - 1) * (Gm * normalizedAnomalyMatrix Ea) y i := by
  rw [ensemble_eq_ensembleMean_add_sqrt_mul_normalizedAnomalyMatrix hN (mapEnsemble Gm.mulVec Ea)
    i y, ensembleMean_mapEnsemble_mulVec, normalizedAnomalyMatrix_mapEnsemble_mulVec]

/-- Linear inter-model mapping conjugates `ensembleCovarianceMatrix` as
$\mathbf{G}_m \mathbf{P}^{\mathrm{a}} \mathbf{G}_m^\top$. -/
theorem ensembleCovarianceMatrix_mapEnsemble_mulVec :
    ensembleCovarianceMatrix (mapEnsemble Gm.mulVec Ea) =
      Gm * ensembleCovarianceMatrix Ea * Gmᵀ := by
  rw [ensembleCovarianceMatrix_def, ensembleCovarianceMatrix_def,
    ensembleAnomalyMatrix_mapEnsemble_mulVec, Matrix.transpose_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
end LinearMapping

section StochasticGaussianPerturbation

private lemma gaussian_moments {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {μ : Measure Ω} {X : Ω → d → ℝ} {m : d → ℝ} {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian (toLp 2 m) Q) μ) :
    (∀ x, MemLp (fun ω ↦ X ω x) 2 μ) ∧ vecMean μ X = m ∧ vecCov μ X = Q := by
  have : IsProbabilityMeasure μ := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hXi : ∀ i : d, HasLaw (fun ω ↦ X ω i) (gaussianReal (m i) (Q i i).toNNReal) μ := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := toLp 2 m) hQ (i := i)).hasLaw.comp hLaw
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by
      simp [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j
  rw [vecCov_apply]
  have hcov := covariance_map (μ := μ)
    (X := fun z : EuclideanSpace ℝ d ↦ z i) (Y := fun z : EuclideanSpace ℝ d ↦ z j)
    (Z := fun ω ↦ toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hQ] using hcov.symm

/-- Memberwise mean shift under additive Gaussian perturbation
$\bm{\eta} \sim \mathcal{N}(m, \mathbf{Q})$ (including $\mathcal{N}(-\mathbf{b}, \mathbf{Q})$ in
Algorithm 1). -/
theorem vecMean_add_gaussian_perturb {Ω nx : Type*} [MeasurableSpace Ω] [Fintype nx]
    [DecidableEq nx] {μ : Measure Ω} {xf η : Ω → nx → ℝ} {m : nx → ℝ} {Q : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hxf : ∀ x, Integrable (fun ω ↦ xf ω x) μ)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (η ω)) (multivariateGaussian (toLp 2 m) Q) μ) :
    vecMean μ (fun ω ↦ xf ω + η ω) = vecMean μ xf + m := by
  have : IsProbabilityMeasure μ := hLaw.hasGaussianLaw.isProbabilityMeasure
  obtain ⟨hη_lp, hη_mean, _⟩ := gaussian_moments hQ hLaw
  rw [vecMean_add hxf (fun x ↦ (hη_lp x).integrable one_le_two), hη_mean]

/-- Memberwise covariance inflation $\mathbf{P}^{\mathrm{p}} + \mathbf{Q}$ under uncorrelated
additive Gaussian perturbation $\bm{\eta} \sim \mathcal{N}(m, \mathbf{Q})$
(`mmda_arxiv_final.tex:320`, Algorithm 1). -/
theorem vecCov_add_gaussian_perturb {Ω nx : Type*} [MeasurableSpace Ω] [Fintype nx]
    [DecidableEq nx] {μ : Measure Ω} {xf η : Ω → nx → ℝ} {m : nx → ℝ} {Q : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hxf : ∀ x, MemLp (fun ω ↦ xf ω x) 2 μ)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (η ω)) (multivariateGaussian (toLp 2 m) Q) μ)
    (huncorr : IsVecUncorrelated μ xf η) :
    vecCov μ (fun ω ↦ xf ω + η ω) = vecCov μ xf + Q := by
  have : IsProbabilityMeasure μ := hLaw.hasGaussianLaw.isProbabilityMeasure
  obtain ⟨hη_lp, _, hη_cov⟩ := gaussian_moments hQ hLaw
  rw [vecCov_add_of_isVecUncorrelated hxf hη_lp huncorr, hη_cov]

/-- Expected ensemble mean under stochastic additive perturbations with common mean `m`. -/
theorem integral_ensembleMean_perturbEnsemble {Ω nx : Type*} {N : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hN : 0 < N) (E : Fin N → nx → ℝ)
    (η : Fin N → Ω → nx → ℝ) (m : nx → ℝ)
    (hη_int : ∀ i x, Integrable (fun ω ↦ η i ω x) μ) (hη_mean : ∀ i, vecMean μ (η i) = m)
    (x : nx) :
    ∫ ω, ensembleMean (perturbEnsemble E (fun i ↦ η i ω)) x ∂μ = ensembleMean E x + m x := by
  have hNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpt : ∀ ω, ensembleMean (perturbEnsemble E (fun i ↦ η i ω)) x =
      ensembleMean E x + (N : ℝ)⁻¹ * ∑ i : Fin N, η i ω x := fun ω ↦ by
    rw [ensembleMean_perturbEnsemble, Pi.add_apply, ensembleMean_apply, ensembleMean_apply]
  have hsum_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, η i ω x) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hη_int i x).const_mul _
  simp_rw [hpt, integral_add (integrable_const _) hsum_int, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hη_int i x]
  have hm : ∀ i : Fin N, ∫ ω, η i ω x ∂μ = m x := fun i ↦ by
    simpa [vecMean_apply] using congr_fun (hη_mean i) x
  simp_rw [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hNe, one_mul]

/-- Unbiased expected ensemble covariance matrix inflation
$\mathbb{E}[\mathbf{P}^{\mathrm{p}}_{\text{sample}}(\mathbf{E} + \bm{\eta})] =
\mathbf{P}^{\mathrm{p}}_{\text{sample}}(\mathbf{E}) + \mathbf{Q}$ for $N \ge 2$ and
pairwise-uncorrelated perturbations $\bm{\eta}_i$ with common mean `m` and covariance `Q`. -/
theorem integral_ensembleCovarianceMatrix_perturbEnsemble {Ω nx : Type*} {N : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hN : 2 ≤ N)
    (E : Fin N → nx → ℝ) (η : Fin N → Ω → nx → ℝ) (m : nx → ℝ) (Q : Matrix nx nx ℝ)
    (hη_lp : ∀ i x, MemLp (fun ω ↦ η i ω x) 2 μ) (hη_mean : ∀ i, vecMean μ (η i) = m)
    (hη_cov : ∀ i, vecCov μ (η i) = Q)
    (hη_uncorr : Pairwise fun i j ↦ IsVecUncorrelated μ (η i) (η j)) (a b : nx) :
    ∫ ω, ensembleCovarianceMatrix (perturbEnsemble E (fun i ↦ η i ω)) a b ∂μ =
      ensembleCovarianceMatrix E a b + Q a b := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let c : Fin N → Fin N → ℝ := fun i j ↦ (if i = j then (1 : ℝ) else 0) - (N : ℝ)⁻¹
  let ΔE : Fin N → nx → ℝ := fun i x ↦ E i x - ensembleMean E x
  let δη : Fin N → Ω → nx → ℝ := fun i ω x ↦ ∑ j : Fin N, c i j * η j ω x
  have hδη_eq : ∀ i ω x,
      η i ω x - ensembleMean (fun j ↦ η j ω) x = δη i ω x := fun i ω x ↦ by
    rw [ensembleMean_apply, Finset.mul_sum]
    have hi : η i ω x = ∑ j : Fin N, (if i = j then (1 : ℝ) else 0) * η j ω x := by
      simp [Finset.sum_ite_eq]
    calc η i ω x - ∑ j : Fin N, (N : ℝ)⁻¹ * η j ω x
        = (∑ j : Fin N, (if i = j then (1 : ℝ) else 0) * η j ω x) -
            ∑ j : Fin N, (N : ℝ)⁻¹ * η j ω x := by rw [← hi]
      _ = ∑ j : Fin N, c i j * η j ω x := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
  have hδη_lp : ∀ i x, MemLp (fun ω ↦ δη i ω x) 2 μ := fun i x ↦
    memLp_finsetSum Finset.univ fun j _ ↦ (hη_lp j x).const_mul (c i j)
  have hδη_mean : ∀ i x, ∫ ω, δη i ω x ∂μ = 0 := fun i x ↦ by
    rw [show (fun ω ↦ δη i ω x) = fun ω ↦ ∑ j : Fin N, c i j * η j ω x from rfl,
      integral_finsetSum Finset.univ fun j _ ↦
        ((hη_lp j x).integrable one_le_two).const_mul (c i j)]
    have hm : ∀ j : Fin N, ∫ ω, η j ω x ∂μ = m x := fun j ↦ by
      simpa [vecMean_apply] using congr_fun (hη_mean j) x
    simp_rw [integral_const_mul, hm, ← Finset.sum_mul, c, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne', sub_self, zero_mul]
  have hc_sq : ∀ i : Fin N, ∑ j : Fin N, (c i j) ^ 2 = ((N : ℝ) - 1) / (N : ℝ) := fun i ↦ by
    have hsplit : ∀ j : Fin N, (c i j) ^ 2 =
        (if i = j then (1 : ℝ) - 2 * (N : ℝ)⁻¹ else 0) + ((N : ℝ)⁻¹) ^ 2 := fun j ↦ by
      by_cases hij : i = j
      · simp [c, hij]; ring
      · simp [c, hij]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
    ring
  have hcov_pair : ∀ i x y, ∫ ω, δη i ω x * δη i ω y ∂μ =
      (((N : ℝ) - 1) / (N : ℝ)) * Q x y := fun i x y ↦ by
    have hsub := covariance_eq_sub (hδη_lp i x) (hδη_lp i y)
    simp only [Pi.mul_apply, hδη_mean i x, hδη_mean i y, mul_zero, sub_zero] at hsub
    rw [← hsub]
    dsimp only [δη]
    rw [covariance_fun_sum_left (fun j ↦ (hη_lp j x).const_mul _) (hδη_lp i y)]
    have hsum : ∀ j : Fin N,
        covariance (fun ω ↦ c i j * η j ω x) (fun ω ↦ ∑ k : Fin N, c i k * η k ω y) μ =
          (c i j) ^ 2 * Q x y := fun j ↦ by
      rw [covariance_fun_sum_right (fun k ↦ (hη_lp k y).const_mul _) ((hη_lp j x).const_mul _)]
      refine (Finset.sum_eq_single j (fun k _ hne ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ j)))).trans ?_
      · rw [covariance_const_mul_left, covariance_const_mul_right, hη_uncorr hne.symm x y,
          mul_zero, mul_zero]
      · have hjk := congr_fun (congr_fun (hη_cov j) x) y
        rw [vecCov_apply] at hjk
        rw [covariance_const_mul_left, covariance_const_mul_right, hjk, sq]
        ring
    rw [Finset.sum_congr rfl fun j _ ↦ hsum j, ← Finset.sum_mul, hc_sq i]
  have hint : ∀ i : Fin N, Integrable (fun ω ↦ (ΔE i a + δη i ω a) * (ΔE i b + δη i ω b)) μ :=
    fun i ↦ by
      have hexp : (fun ω ↦ (ΔE i a + δη i ω a) * (ΔE i b + δη i ω b)) =
          fun ω ↦ ΔE i a * ΔE i b +
            (ΔE i a * δη i ω b + (δη i ω a * ΔE i b + δη i ω a * δη i ω b)) :=
        funext fun ω ↦ by ring
      rw [hexp]
      exact (integrable_const _).add
        ((((hδη_lp i b).integrable one_le_two).const_mul _).add
          ((((hδη_lp i a).integrable one_le_two).mul_const _).add
            ((hδη_lp i a).integrable_mul (hδη_lp i b))))
  have hterm : ∀ i : Fin N,
      ∫ ω, ((ΔE i a + δη i ω a) * (ΔE i b + δη i ω b)) ∂μ =
        ΔE i a * ΔE i b + (((N : ℝ) - 1) / (N : ℝ)) * Q a b := fun i ↦ by
    have hexp : ∀ ω, (ΔE i a + δη i ω a) * (ΔE i b + δη i ω b) =
        ΔE i a * ΔE i b + (ΔE i a * δη i ω b + (δη i ω a * ΔE i b + δη i ω a * δη i ω b)) :=
      fun ω ↦ by ring
    have ha_int : Integrable (fun ω ↦ ΔE i a * δη i ω b) μ :=
      ((hδη_lp i b).integrable one_le_two).const_mul _
    have hb_int : Integrable (fun ω ↦ δη i ω a * ΔE i b) μ :=
      ((hδη_lp i a).integrable one_le_two).mul_const _
    have hab_int : Integrable (fun ω ↦ δη i ω a * δη i ω b) μ :=
      (hδη_lp i a).integrable_mul (hδη_lp i b)
    have hsum2 : Integrable (fun ω ↦ δη i ω a * ΔE i b + δη i ω a * δη i ω b) μ :=
      hb_int.add hab_int
    have hsum1 : Integrable (fun ω ↦
        ΔE i a * δη i ω b + (δη i ω a * ΔE i b + δη i ω a * δη i ω b)) μ :=
      ha_int.add hsum2
    simp_rw [hexp]
    rw [integral_add (integrable_const _) hsum1, integral_add ha_int hsum2,
      integral_add hb_int hab_int, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_mul_const, hδη_mean i b, hδη_mean i a, mul_zero, zero_mul, zero_add, zero_add,
      hcov_pair i a b]
  have hpt : ∀ ω, ensembleCovarianceMatrix (perturbEnsemble E (fun i ↦ η i ω)) a b =
      ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, (ΔE i a + δη i ω a) * (ΔE i b + δη i ω b) := fun ω ↦ by
    rw [ensembleCovarianceMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ensembleMean_perturbEnsemble]
    simp only [perturbEnsemble_apply, Pi.add_apply]
    rw [show E i a + η i ω a - (ensembleMean E a + ensembleMean (fun j ↦ η j ω) a) =
        ΔE i a + (η i ω a - ensembleMean (fun j ↦ η j ω) a) by dsimp only [ΔE]; ring,
      show E i b + η i ω b - (ensembleMean E b + ensembleMean (fun j ↦ η j ω) b) =
        ΔE i b + (η i ω b - ensembleMean (fun j ↦ η j ω) b) by dsimp only [ΔE]; ring,
      hδη_eq i ω a, hδη_eq i ω b]
  calc ∫ ω, ensembleCovarianceMatrix (perturbEnsemble E (fun i ↦ η i ω)) a b ∂μ
      = ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, ∫ ω, (ΔE i a + δη i ω a) * (ΔE i b + δη i ω b) ∂μ := by
          simp_rw [hpt, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
    _ = ((N : ℝ) - 1)⁻¹ *
          ∑ i : Fin N, (ΔE i a * ΔE i b + (((N : ℝ) - 1) / (N : ℝ)) * Q a b) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, ΔE i a * ΔE i b +
          ((N : ℝ) - 1)⁻¹ * (∑ _i : Fin N, (((N : ℝ) - 1) / (N : ℝ)) * Q a b) := by
          rw [Finset.sum_add_distrib, mul_add]
    _ = ensembleCovarianceMatrix E a b + Q a b := by
          rw [← ensembleCovarianceMatrix_apply]; congr 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne', hNm1]

/-- Algorithm 1 Gaussian additive model-error inflation (`mmda_arxiv_final.tex:519–521`): adding
independent draws $\bm{\eta}_i \sim \mathcal{N}(-\mathbf{b}, \mathbf{Q})$ to a forecast ensemble
`E` ($N \ge 2$) shifts the expected sample mean by $-\mathbf{b}$ and inflates the expected sample
covariance matrix by exactly `Q`. -/
theorem integral_ensembleCovarianceMatrix_perturbEnsemble_gaussian {Ω nx : Type*} {N : ℕ}
    [MeasurableSpace Ω] [Fintype nx] [DecidableEq nx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hN : 2 ≤ N)
    (E : Fin N → nx → ℝ) (η : Fin N → Ω → nx → ℝ) (b : nx → ℝ) {Q : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef)
    (hLaw : ∀ i, HasLaw (fun ω ↦ toLp 2 (η i ω)) (multivariateGaussian (toLp 2 (-b)) Q) μ)
    (hIndep : iIndepFun (fun i ω ↦ toLp 2 (η i ω)) μ) (a b' : nx) :
    (∫ ω, ensembleMean (perturbEnsemble E (fun i ↦ η i ω)) a ∂μ = ensembleMean E a - b a) ∧
    (∫ ω, ensembleCovarianceMatrix (perturbEnsemble E (fun i ↦ η i ω)) a b' ∂μ =
      ensembleCovarianceMatrix E a b' + Q a b') := by
  have hmom : ∀ i, (∀ x, MemLp (fun ω ↦ η i ω x) 2 μ) ∧
      vecMean μ (η i) = -b ∧ vecCov μ (η i) = Q := fun i ↦ gaussian_moments hQ (hLaw i)
  have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ nx → nx → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have huncorr : Pairwise fun i j ↦ IsVecUncorrelated μ (η i) (η j) := fun i j hij ↦
    ((hIndep.indepFun hij).comp hmeas hmeas).isVecUncorrelated (hmom i).1 (hmom j).1
  refine ⟨?_, integral_ensembleCovarianceMatrix_perturbEnsemble hN E η (-b) Q
    (fun i ↦ (hmom i).1) (fun i ↦ (hmom i).2.1) (fun i ↦ (hmom i).2.2) huncorr a b'⟩
  simpa [sub_eq_add_neg] using integral_ensembleMean_perturbEnsemble (by omega : 0 < N) E η (-b)
    (fun i x ↦ ((hmom i).1 x).integrable one_le_two) (fun i ↦ (hmom i).2.1) a

end StochasticGaussianPerturbation

/-- Type of a single-step ensemble data-assimilation operator mapping a prior ensemble,
observation vector, error covariance, and possibly nonlinear observation map to an analysis
ensemble. -/
abbrev EnsembleDaStep (ι nx nz : Type*) :=
  (ι → nx → ℝ) → (nz → ℝ) → Matrix nz nz ℝ → ((nx → ℝ) → (nz → ℝ)) → (ι → nx → ℝ)

/-- Sequential fold of an ensemble assimilation operator across $K$ auxiliary models. -/
def daFoldEnsemble {ι nx : Type*} :
    ∀ {K : ℕ} {nm : Fin K → Type*},
      (∀ k : Fin K, EnsembleDaStep ι nx (nm k)) → (ι → nx → ℝ) →
      (∀ k : Fin K, nm k → ℝ) → (∀ k : Fin K, Matrix (nm k) (nm k) ℝ) →
      (∀ k : Fin K, (nx → ℝ) → (nm k → ℝ)) → (ι → nx → ℝ)
  | 0, _, _, init, _, _, _ => init
  | K + 1, _, daStep, init, xf, Pf, calG =>
      let prev := daFoldEnsemble (K := K) (fun k ↦ daStep k.castSucc) init (fun k ↦ xf k.castSucc)
        (fun k ↦ Pf k.castSucc) (fun k ↦ calG k.castSucc)
      daStep (Fin.last K) prev (xf (Fin.last K)) (Pf (Fin.last K)) (calG (Fin.last K))

@[simp, grind =]
lemma daFoldEnsemble_zero {ι nx : Type*} {nm : Fin 0 → Type*}
    (daStep : ∀ k : Fin 0, EnsembleDaStep ι nx (nm k)) (init : ι → nx → ℝ)
    (xf : ∀ k : Fin 0, nm k → ℝ) (Pf : ∀ k : Fin 0, Matrix (nm k) (nm k) ℝ)
    (calG : ∀ k : Fin 0, (nx → ℝ) → (nm k → ℝ)) :
    daFoldEnsemble daStep init xf Pf calG = init := by rfl

@[simp, grind =]
lemma daFoldEnsemble_succ {ι nx : Type*} {K : ℕ} {nm : Fin (K + 1) → Type*}
    (daStep : ∀ k : Fin (K + 1), EnsembleDaStep ι nx (nm k)) (init : ι → nx → ℝ)
    (xf : ∀ k : Fin (K + 1), nm k → ℝ) (Pf : ∀ k : Fin (K + 1), Matrix (nm k) (nm k) ℝ)
    (calG : ∀ k : Fin (K + 1), (nx → ℝ) → (nm k → ℝ)) :
    daFoldEnsemble daStep init xf Pf calG =
      let prev := daFoldEnsemble (K := K) (fun k ↦ daStep k.castSucc) init (fun k ↦ xf k.castSucc)
        (fun k ↦ Pf k.castSucc) (fun k ↦ calG k.castSucc)
      daStep (Fin.last K) prev (xf (Fin.last K)) (Pf (Fin.last K)) (calG (Fin.last K)) := by rfl

end PerturbationSharing

section Method1
variable {N₀ K : ℕ} {nx ny : Type*} {nm : Fin K → Type*} {N : Fin K → ℕ}

/-- Method 1 multi-model forecast combination: sequentially assimilates $K$ auxiliary models into
reference ensemble `Ef₀` and inflates by $\sqrt{\lambda}$. -/
noncomputable def mmEnkfMethod1Forecast (daModel : ∀ k : Fin K, EnsembleDaStep (Fin N₀) nx (nm k))
    (lam : ℝ) (Ef₀ : Fin N₀ → nx → ℝ) (Ef : ∀ k : Fin K, Fin (N k) → nm k → ℝ)
    (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ) (calG : ∀ k : Fin K, (nx → ℝ) → (nm k → ℝ)) :
    Fin N₀ → nx → ℝ :=
  inflateEnsemble (Real.sqrt lam)
    (daFoldEnsemble daModel Ef₀ (fun k ↦ ensembleMean (Ef k)) Pf calG)

/-- Full Method 1 MM-EnKF cycle: perturbation, `mmEnkfMethod1Forecast`, observation assimilation,
`mapEnsemble` projection into each model space, and forward propagation. -/
noncomputable def mmEnkfMethod1Step (daModel : ∀ k : Fin K, EnsembleDaStep (Fin N₀) nx (nm k))
    (covModel : ∀ k : Fin K, (Fin (N k) → nm k → ℝ) → Matrix (nm k) (nm k) ℝ)
    (daObs : EnsembleDaStep (Fin N₀) nx ny) (lam : ℝ) (Ef₀ η₀ : Fin N₀ → nx → ℝ)
    (Ef η : ∀ k : Fin K, Fin (N k) → nm k → ℝ) (calG : ∀ k : Fin K, (nx → ℝ) → (nm k → ℝ))
    (y : ny → ℝ) (R : Matrix ny ny ℝ) (calH : (nx → ℝ) → (ny → ℝ))
    (calM₀ : (nx → ℝ) → (nx → ℝ)) (calM : ∀ k : Fin K, (nm k → ℝ) → (nm k → ℝ)) :
    (Fin N₀ → nx → ℝ) × (∀ k : Fin K, Fin N₀ → nm k → ℝ) :=
  let Ef' := fun k ↦ perturbEnsemble (Ef k) (η k)
  let Efcst := mmEnkfMethod1Forecast daModel lam (perturbEnsemble Ef₀ η₀) Ef'
    (fun k ↦ covModel k (Ef' k)) calG
  let Ea := daObs Efcst y R calH
  (mapEnsemble calM₀ Ea, fun k ↦ mapEnsemble (calM k) (mapEnsemble (calG k) Ea))

/-- Mean invariance and $\lambda$-covariance scaling of `mmEnkfMethod1Forecast` ($N_0 \ge 1$,
$\lambda \ge 0$). -/
theorem ensembleMean_and_cov_mmEnkfMethod1Forecast (hN₀ : 0 < N₀) {lam : ℝ} (hlam : 0 ≤ lam)
    (daModel : ∀ k : Fin K, EnsembleDaStep (Fin N₀) nx (nm k)) (Ef₀ : Fin N₀ → nx → ℝ)
    (Ef : ∀ k : Fin K, Fin (N k) → nm k → ℝ) (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ)
    (calG : ∀ k : Fin K, (nx → ℝ) → (nm k → ℝ)) :
    let Efold := daFoldEnsemble daModel Ef₀ (fun k ↦ ensembleMean (Ef k)) Pf calG
    ensembleMean (mmEnkfMethod1Forecast daModel lam Ef₀ Ef Pf calG) = ensembleMean Efold ∧
      ensembleCovarianceMatrix (mmEnkfMethod1Forecast daModel lam Ef₀ Ef Pf calG) =
        lam • ensembleCovarianceMatrix Efold :=
  ⟨ensembleMean_inflateEnsemble hN₀ (Real.sqrt lam) _, by
    rw [mmEnkfMethod1Forecast, ensembleCovarianceMatrix_inflateEnsemble hN₀, Real.sq_sqrt hlam]⟩

section Method1Esrf
variable [Fintype nx] [DecidableEq nx] [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]

/-- Concrete instantiation of `mmEnkfMethod1Forecast` with localized `leftEsrfStep`. -/
noncomputable def mmEnkfMethod1EsrfForecast (ρRef : Matrix nx nx ℝ)
    (ρModel : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ) (lam : ℝ) (Ef₀ : Fin N₀ → nx → ℝ)
    (Ef : ∀ k : Fin K, Fin (N k) → nm k → ℝ) (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) :
    Fin N₀ → nx → ℝ :=
  mmEnkfMethod1Forecast (fun k E zk Pk _ ↦ leftEsrfStep ρRef E zk Pk (G k))
    lam Ef₀ Ef (fun k ↦ localizedEnsembleCov (ρModel k) (Ef k)) (fun k ↦ (G k).mulVec)

/-- Concrete instantiation of `mmEnkfMethod1Step` with localized `leftEsrfStep`. -/
noncomputable def mmEnkfMethod1EsrfStep [Fintype ny] [DecidableEq ny]
    (ρRef : Matrix nx nx ℝ) (ρModel : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ) (lam : ℝ)
    (Ef₀ η₀ : Fin N₀ → nx → ℝ) (Ef η : ∀ k : Fin K, Fin (N k) → nm k → ℝ)
    (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) (y : ny → ℝ) (R : Matrix ny ny ℝ)
    (H : Matrix ny nx ℝ) (calM₀ : (nx → ℝ) → (nx → ℝ))
    (calM : ∀ k : Fin K, (nm k → ℝ) → (nm k → ℝ)) :
    (Fin N₀ → nx → ℝ) × (∀ k : Fin K, Fin N₀ → nm k → ℝ) :=
  mmEnkfMethod1Step (fun k E zk Pk _ ↦ leftEsrfStep ρRef E zk Pk (G k))
    (fun k Ek ↦ localizedEnsembleCov (ρModel k) Ek)
    (fun E yObs RObs _ ↦ leftEsrfStep ρRef E yObs RObs H)
    lam Ef₀ η₀ Ef η (fun k ↦ (G k).mulVec) y R H.mulVec calM₀ calM

end Method1Esrf
end Method1

section Method2

/-- Method 2 auxiliary-model assimilation order $O_{-m} = (0, \dots, m - 1, m + 1, \dots, K)$
for reference model $m \in \mathrm{Fin}(K + 1)$, defined as `m.succAbove`. -/
def method2Order {K : ℕ} (m : Fin (K + 1)) : Fin K → Fin (K + 1) := m.succAbove

@[simp, grind =]
lemma method2Order_apply {K : ℕ} (m : Fin (K + 1)) (k : Fin K) :
    method2Order m k = m.succAbove k := by rfl

/-- Injectivity of `method2Order m`. -/
theorem injective_method2Order {K : ℕ} (m : Fin (K + 1)) :
    Function.Injective (method2Order m) := Fin.succAbove_right_injective

/-- Reference model $m$ does not appear in the range of `method2Order m`. -/
theorem notMem_range_method2Order {K : ℕ} (m : Fin (K + 1)) :
    m ∉ Set.range (method2Order m) := by rintro ⟨k, hk⟩; exact Fin.succAbove_ne m k hk

/-- Together with the leading reference model $m$, `method2Order m` exhausts `Fin (K + 1)`. -/
theorem union_image_method2Order_univ {K : ℕ} (m : Fin (K + 1)) :
    ({m} : Finset (Fin (K + 1))) ∪ Finset.image (method2Order m) Finset.univ = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
    true_and, iff_true, method2Order_apply]
  exact if hxm : x = m then Or.inl hxm else Or.inr (Fin.exists_succAbove_eq hxm)

section Superensemble
variable {M : ℕ} {nm : Fin M → Type*} {N : Fin M → ℕ} {nx : Type*}

/-- Superensemble concatenation over $\Sigma m : \mathrm{Fin}(M), \mathrm{Fin}(N_m)$. -/
def concatSuperensemble (toRef : ∀ m : Fin M, (nm m → ℝ) → (nx → ℝ))
    (E : ∀ m : Fin M, Fin (N m) → nm m → ℝ) (idx : Σ m : Fin M, Fin (N m)) : nx → ℝ :=
  toRef idx.1 (E idx.1 idx.2)

@[simp, grind =]
lemma concatSuperensemble_apply (toRef : ∀ m : Fin M, (nm m → ℝ) → (nx → ℝ))
    (E : ∀ m : Fin M, Fin (N m) → nm m → ℝ) (idx : Σ m : Fin M, Fin (N m)) :
    concatSuperensemble toRef E idx = toRef idx.1 (E idx.1 idx.2) := by rfl

/-- Total cardinality $\sum_m N_m$ of $\Sigma m : \mathrm{Fin}(M), \mathrm{Fin}(N_m)$ via
`finSigmaFinEquiv`. -/
theorem card_superensembleIndex (N : Fin M → ℕ) :
    Fintype.card (Σ m : Fin M, Fin (N m)) = ∑ m : Fin M, N m := by
  have h := Fintype.card_congr (finSigmaFinEquiv (n := N))
  rwa [Fintype.card_fin] at h

/-- Inverse superensemble splitting mapping a `Fin (∑ m, N m)` reference-space superensemble back
to per-model ensembles of original sizes `Fin (N m)` via `finSigmaFinEquiv`. -/
def splitSuperensemble (fromRef : ∀ m : Fin M, (nx → ℝ) → (nm m → ℝ))
    (Ea : Fin (∑ m : Fin M, N m) → nx → ℝ) (m : Fin M) (i : Fin (N m)) : nm m → ℝ :=
  fromRef m (Ea (finSigmaFinEquiv ⟨m, i⟩))

@[simp, grind =]
lemma splitSuperensemble_apply (fromRef : ∀ m : Fin M, (nx → ℝ) → (nm m → ℝ))
    (Ea : Fin (∑ m : Fin M, N m) → nx → ℝ) (m : Fin M) (i : Fin (N m)) :
    splitSuperensemble fromRef Ea m i = fromRef m (Ea (finSigmaFinEquiv ⟨m, i⟩)) := by rfl

/-- Exact per-model ensemble recovery retaining every ensemble size $N_m$ whenever `fromRef m`
is a left inverse of `toRef m`. -/
theorem splitSuperensemble_concatSuperensemble
    {toRef : ∀ m : Fin M, (nm m → ℝ) → (nx → ℝ)} {fromRef : ∀ m : Fin M, (nx → ℝ) → (nm m → ℝ)}
    (hInv : ∀ m : Fin M, Function.LeftInverse (fromRef m) (toRef m))
    (E : ∀ m : Fin M, Fin (N m) → nm m → ℝ) :
    splitSuperensemble fromRef (concatSuperensemble toRef E ∘ finSigmaFinEquiv.symm) = E := by
  ext m i x
  simp only [splitSuperensemble_apply, Function.comp_apply, Equiv.symm_apply_apply,
    concatSuperensemble_apply, hInv m (E m i)]

end Superensemble

variable {K : ℕ} {nm : Fin (K + 1) → Type*} {N : Fin (K + 1) → ℕ} {nx ny : Type*}

/-- Method 2 multi-model superensemble forecast: treats each model $m$ in turn as reference
along `method2Order m`, concatenates into `Fin (∑ m, N m)` via `concatSuperensemble` and
`finSigmaFinEquiv`, and inflates by $\sqrt{\lambda}$. -/
noncomputable def mmEnkfMethod2Forecast
    (daModel : ∀ (m : Fin (K + 1)) (ℓ : Fin K),
      EnsembleDaStep (Fin (N m)) (nm m) (nm (method2Order m ℓ)))
    (lam : ℝ) (Ef : ∀ m : Fin (K + 1), Fin (N m) → nm m → ℝ)
    (Pf : ∀ m : Fin (K + 1), Matrix (nm m) (nm m) ℝ)
    (calG : ∀ (m : Fin (K + 1)) (ℓ : Fin K), (nm m → ℝ) → (nm (method2Order m ℓ) → ℝ))
    (toRef : ∀ m : Fin (K + 1), (nm m → ℝ) → (nx → ℝ)) :
    Fin (∑ m : Fin (K + 1), N m) → nx → ℝ :=
  inflateEnsemble (Real.sqrt lam)
    (concatSuperensemble toRef
      (fun m ↦ daFoldEnsemble (daModel m) (Ef m)
        (fun ℓ ↦ ensembleMean (Ef (method2Order m ℓ)))
        (fun ℓ ↦ Pf (method2Order m ℓ)) (calG m)) ∘ finSigmaFinEquiv.symm)

/-- Full Method 2 MM-EnKF cycle: perturbation, `mmEnkfMethod2Forecast`, superensemble observation
assimilation, `splitSuperensemble` retaining per-model ensemble sizes $N_m$, and propagation. -/
noncomputable def mmEnkfMethod2Step
    (daModel : ∀ (m : Fin (K + 1)) (ℓ : Fin K),
      EnsembleDaStep (Fin (N m)) (nm m) (nm (method2Order m ℓ)))
    (covModel : ∀ m : Fin (K + 1), (Fin (N m) → nm m → ℝ) → Matrix (nm m) (nm m) ℝ)
    (daObs : EnsembleDaStep (Fin (∑ m : Fin (K + 1), N m)) nx ny) (lam : ℝ)
    (Ef η : ∀ m : Fin (K + 1), Fin (N m) → nm m → ℝ)
    (calG : ∀ (m : Fin (K + 1)) (ℓ : Fin K), (nm m → ℝ) → (nm (method2Order m ℓ) → ℝ))
    (toRef : ∀ m : Fin (K + 1), (nm m → ℝ) → (nx → ℝ))
    (fromRef : ∀ m : Fin (K + 1), (nx → ℝ) → (nm m → ℝ))
    (y : ny → ℝ) (R : Matrix ny ny ℝ) (calH : (nx → ℝ) → (ny → ℝ))
    (calM : ∀ m : Fin (K + 1), (nm m → ℝ) → (nm m → ℝ)) :
    ∀ m : Fin (K + 1), Fin (N m) → nm m → ℝ :=
  let Ef' := fun m ↦ perturbEnsemble (Ef m) (η m)
  let Esup := mmEnkfMethod2Forecast daModel lam Ef' (fun m ↦ covModel m (Ef' m)) calG toRef
  fun m ↦ mapEnsemble (calM m) (splitSuperensemble fromRef (daObs Esup y R calH) m)

/-- Mean invariance and $\lambda$-covariance scaling of `mmEnkfMethod2Forecast`
($\sum_m N_m > 0$, $\lambda \ge 0$). -/
theorem ensembleMean_and_cov_mmEnkfMethod2Forecast (hN : 0 < ∑ m : Fin (K + 1), N m)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (daModel : ∀ (m : Fin (K + 1)) (ℓ : Fin K),
      EnsembleDaStep (Fin (N m)) (nm m) (nm (method2Order m ℓ)))
    (Ef : ∀ m : Fin (K + 1), Fin (N m) → nm m → ℝ)
    (Pf : ∀ m : Fin (K + 1), Matrix (nm m) (nm m) ℝ)
    (calG : ∀ (m : Fin (K + 1)) (ℓ : Fin K), (nm m → ℝ) → (nm (method2Order m ℓ) → ℝ))
    (toRef : ∀ m : Fin (K + 1), (nm m → ℝ) → (nx → ℝ)) :
    let Esup0 := concatSuperensemble toRef
      (fun m ↦ daFoldEnsemble (daModel m) (Ef m)
        (fun ℓ ↦ ensembleMean (Ef (method2Order m ℓ)))
        (fun ℓ ↦ Pf (method2Order m ℓ)) (calG m)) ∘ finSigmaFinEquiv.symm
    ensembleMean (mmEnkfMethod2Forecast daModel lam Ef Pf calG toRef) = ensembleMean Esup0 ∧
      ensembleCovarianceMatrix (mmEnkfMethod2Forecast daModel lam Ef Pf calG toRef) =
        lam • ensembleCovarianceMatrix Esup0 :=
  ⟨ensembleMean_inflateEnsemble hN (Real.sqrt lam) _, by
    rw [mmEnkfMethod2Forecast, ensembleCovarianceMatrix_inflateEnsemble hN, Real.sq_sqrt hlam]⟩

section Method2Esrf
variable [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]

/-- Concrete instantiation of `mmEnkfMethod2Forecast` with localized `leftEsrfStep`. -/
noncomputable def mmEnkfMethod2EsrfForecast (ρModel : ∀ m : Fin (K + 1), Matrix (nm m) (nm m) ℝ)
    (lam : ℝ) (Ef : ∀ m : Fin (K + 1), Fin (N m) → nm m → ℝ)
    (G : ∀ (m : Fin (K + 1)) (ℓ : Fin K), Matrix (nm (method2Order m ℓ)) (nm m) ℝ)
    (toRef : ∀ m : Fin (K + 1), (nm m → ℝ) → (nx → ℝ)) :
    Fin (∑ m : Fin (K + 1), N m) → nx → ℝ :=
  mmEnkfMethod2Forecast (fun m ℓ Em z P _ ↦ leftEsrfStep (ρModel m) Em z P (G m ℓ))
    lam Ef (fun m ↦ localizedEnsembleCov (ρModel m) (Ef m)) (fun m ℓ ↦ (G m ℓ).mulVec) toRef

/-- Concrete instantiation of `mmEnkfMethod2Step` with localized `leftEsrfStep`, retaining
per-model ensemble sizes `Fin (N m)`. -/
noncomputable def mmEnkfMethod2EsrfStep [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (ρRef : Matrix nx nx ℝ)
    (ρModel : ∀ m : Fin (K + 1), Matrix (nm m) (nm m) ℝ) (lam : ℝ)
    (Ef η : ∀ m : Fin (K + 1), Fin (N m) → nm m → ℝ)
    (G : ∀ (m : Fin (K + 1)) (ℓ : Fin K), Matrix (nm (method2Order m ℓ)) (nm m) ℝ)
    (toRef : ∀ m : Fin (K + 1), (nm m → ℝ) → (nx → ℝ))
    (fromRef : ∀ m : Fin (K + 1), (nx → ℝ) → (nm m → ℝ))
    (y : ny → ℝ) (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (calM : ∀ m : Fin (K + 1), (nm m → ℝ) → (nm m → ℝ)) :
    ∀ m : Fin (K + 1), Fin (N m) → nm m → ℝ :=
  mmEnkfMethod2Step (fun m ℓ Em z P _ ↦ leftEsrfStep (ρModel m) Em z P (G m ℓ))
    (fun m Em ↦ localizedEnsembleCov (ρModel m) Em)
    (fun Esup yObs RObs _ ↦ leftEsrfStep ρRef Esup yObs RObs H)
    lam Ef η (fun m ℓ ↦ (G m ℓ).mulVec) toRef fromRef y R H.mulVec calM

end Method2Esrf
end Method2

/-! ### Multiplicative covariance inflation and temporal smoothing -/

section MultiplicativeInflation

/-- Single-epoch innovation-based multiplicative covariance inflation estimator
$\hat{\lambda} = \frac{\mathbf{d}^\top \mathbf{d} - \mathrm{tr}(\mathbf{R})}
{\mathrm{tr}(\mathbf{H} \mathbf{P}^{\mathrm{f}} \mathbf{H}^\top)}$. -/
noncomputable def inflationEstimator {nx ny : Type*} [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) (Pf : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (d : ny → ℝ) : ℝ :=
  (dotProduct d d - R.trace) / (H * Pf * Hᵀ).trace

@[simp, grind =]
lemma inflationEstimator_apply {nx ny : Type*} [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) (Pf : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (d : ny → ℝ) :
    inflationEstimator H Pf R d = (dotProduct d d - R.trace) / (H * Pf * Hᵀ).trace := by rfl

/-- Nonnegativity of $\mathrm{tr}(\mathbf{H} \mathbf{P} \mathbf{H}^\top)$ when
$\mathbf{P} \succeq 0$. -/
theorem trace_mul_posSemidef_mul_transpose_nonneg {nx ny : Type*} [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) {P : Matrix nx nx ℝ} (hP : P.PosSemidef) :
    0 ≤ (H * P * Hᵀ).trace := by
  have hHP : (H * P * Hᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same H
  exact Finset.sum_nonneg fun j _ ↦ hHP.diag_nonneg

/-- Strict positivity of $\mathrm{tr}(\mathbf{H} \mathbf{P} \mathbf{H}^\top)$ when
$\mathbf{P} \succ 0$ and $\mathbf{H} \ne 0$. -/
theorem trace_mul_posDef_mul_transpose_pos {nx ny : Type*} [Fintype nx] [Fintype ny]
    {H : Matrix ny nx ℝ} (hH : H ≠ 0) {P : Matrix nx nx ℝ} (hP : P.PosDef) :
    0 < (H * P * Hᵀ).trace := by
  have hdiag : ∀ j : ny, (H * P * Hᵀ) j j = dotProduct (H j) (P *ᵥ H j) := fun j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ny, H j₀ ≠ 0 := by
    by_contra! hall; apply hH; ext j i; exact congr_fun (hall j) i
  rw [Matrix.trace]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · rw [Matrix.diag_apply, hdiag j]; simpa using hP.posSemidef.dotProduct_mulVec_nonneg (H j)
  · rw [Matrix.diag_apply, hdiag j₀]; simpa using hP.dotProduct_mulVec_pos hj₀

section ProbSpace
variable {Ω nx ny : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype nx] [Fintype ny] {H : Matrix ny nx ℝ} {R : Matrix ny ny ℝ}
  {ef : Ω → nx → ℝ} {ε d : Ω → ny → ℝ}
  (hef_L2 : ∀ i, MemLp (fun ω ↦ ef ω i) 2 μ) (hε_L2 : ∀ j, MemLp (fun ω ↦ ε ω j) 2 μ)
  (hef_mean : vecMean μ ef = 0) (hε_mean : vecMean μ ε = 0)
  (huncorr : IsVecUncorrelated μ ef ε) (hcov_ε : vecCov μ ε = R)
  (hd : ∀ ω, d ω = H *ᵥ ef ω + ε ω)
include hef_L2 hε_L2 hef_mean hε_mean huncorr hcov_ε hd

/-- On a probability space $(\Omega, \mu)$, for an innovation $\mathbf{d}(\omega) =
\mathbf{H}\mathbf{e}^{\mathrm{f}}(\omega) + \bm{\varepsilon}(\omega)$ formed from zero-mean
uncorrelated $L^2(\mu)$ forecast and observation errors with covariances
$\mathbf{P}_{\mathrm{true}}^{\mathrm{f}}$ and $\mathbf{R}$, the expected numerator
$\mathbb{E}[\mathbf{d}^\top \mathbf{d} - \mathrm{tr}(\mathbf{R})]$ equals
$\mathrm{tr}(\mathbf{H} \mathbf{P}_{\mathrm{true}}^{\mathrm{f}} \mathbf{H}^\top)$. -/
theorem integral_innovation_norm_sq_sub_trace {Pf_true : Matrix nx nx ℝ}
    (hcov_ef : vecCov μ ef = Pf_true) :
    ∫ ω, (dotProduct (d ω) (d ω) - R.trace) ∂μ = (H * Pf_true * Hᵀ).trace := by
  have hHef_L2 : ∀ j, MemLp (fun ω ↦ (H *ᵥ ef ω) j) 2 μ := memLp_mulVec H hef_L2
  have hd_L2 : ∀ j, MemLp (fun ω ↦ d ω j) 2 μ := fun j ↦
    ((hHef_L2 j).add (hε_L2 j)).ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp [hd ω])
  have hd_eq : d = fun ω ↦ H *ᵥ ef ω + ε ω := funext hd
  have hd_mean : vecMean μ d = 0 := by
    rw [hd_eq, vecMean_add (fun j ↦ (hHef_L2 j).integrable one_le_two)
      (fun j ↦ (hε_L2 j).integrable one_le_two),
      vecMean_mulVec H (fun i ↦ (hef_L2 i).integrable one_le_two),
      hef_mean, hε_mean, Matrix.mulVec_zero, add_zero]
  have hd_cov : vecCov μ d = H * Pf_true * Hᵀ + R := by
    rw [hd_eq, vecCov_add_of_isVecUncorrelated hHef_L2 hε_L2
      (isVecUncorrelated_mulVec_left hef_L2 hε_L2 huncorr H),
      vecCov_mulVec H hef_L2, hcov_ef, hcov_ε]
  have hint_dot : Integrable (fun ω ↦ dotProduct (d ω) (d ω)) μ := by
    change Integrable (fun ω ↦ ∑ j : ny, d ω j * d ω j) μ
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hd_L2 j).integrable_mul (hd_L2 j)
  rw [integral_sub hint_dot (integrable_const R.trace),
    integral_dotProduct_self_eq_vecMean_add_trace_vecCov hd_L2,
    hd_mean, zero_dotProduct, zero_add, hd_cov, Matrix.trace_add, integral_const,
    probReal_univ, one_smul, add_sub_cancel_right]

/-- Nonnegativity of the expected inflation numerator when
$\mathbf{P}_{\mathrm{true}}^{\mathrm{f}} \succeq 0$. -/
theorem integral_innovation_norm_sq_sub_trace_nonneg {Pf_true : Matrix nx nx ℝ}
    (hP : Pf_true.PosSemidef) (hcov_ef : vecCov μ ef = Pf_true) :
    0 ≤ ∫ ω, (dotProduct (d ω) (d ω) - R.trace) ∂μ := by
  rw [integral_innovation_norm_sq_sub_trace hef_L2 hε_L2 hef_mean hε_mean huncorr hcov_ε hd
    hcov_ef]
  exact trace_mul_posSemidef_mul_transpose_nonneg H hP

/-- Strict positivity of the expected inflation numerator when
$\mathbf{P}_{\mathrm{true}}^{\mathrm{f}} \succ 0$ and $\mathbf{H} \ne 0$. -/
theorem integral_innovation_norm_sq_sub_trace_pos (hH : H ≠ 0) {Pf_true : Matrix nx nx ℝ}
    (hP : Pf_true.PosDef) (hcov_ef : vecCov μ ef = Pf_true) :
    0 < ∫ ω, (dotProduct (d ω) (d ω) - R.trace) ∂μ := by
  rw [integral_innovation_norm_sq_sub_trace hef_L2 hε_L2 hef_mean hε_mean huncorr hcov_ε hd
    hcov_ef]
  exact trace_mul_posDef_mul_transpose_pos hH hP

/-- Statistical unbiasedness $\mathbb{E}[\hat{\lambda}] = \lambda$ of `inflationEstimator` when
$\mathrm{Cov}_\mu(\mathbf{e}^{\mathrm{f}}) = \lambda \mathbf{P}^{\mathrm{f}}$ and
$\mathrm{tr}(\mathbf{H} \mathbf{P}^{\mathrm{f}} \mathbf{H}^\top) \ne 0$. -/
theorem integral_inflationEstimator_eq (Pf : Matrix nx nx ℝ) (lam : ℝ)
    (hcov_ef : vecCov μ ef = lam • Pf) (htr : (H * Pf * Hᵀ).trace ≠ 0) :
    ∫ ω, inflationEstimator H Pf R (d ω) ∂μ = lam := by
  simp only [inflationEstimator_apply, integral_div]
  rw [integral_innovation_norm_sq_sub_trace hef_L2 hε_L2 hef_mean hε_mean huncorr hcov_ε hd
    hcov_ef, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    mul_div_cancel_right₀ lam htr]

end ProbSpace

/-- Single-epoch negativity witness at zero innovation $\mathbf{d} = 0$ when $\mathbf{R} \succ 0$
over nonempty `ny` and $\mathrm{tr}(\mathbf{H} \mathbf{P}^{\mathrm{f}} \mathbf{H}^\top) > 0$. -/
theorem inflationEstimator_zero_lt_zero {nx ny : Type*} [Fintype nx] [Fintype ny] [Nonempty ny]
    (H : Matrix ny nx ℝ) (Pf : Matrix nx nx ℝ) {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (htr : 0 < (H * Pf * Hᵀ).trace) :
    inflationEstimator H Pf R 0 < 0 := by
  rw [inflationEstimator_apply, zero_dotProduct, zero_sub, neg_div]
  exact neg_lt_zero.mpr (div_pos hR.trace_pos htr)

/-- Exact smoothing-parameter threshold under a negative single-epoch inflation estimate
$\hat{\lambda} < 0 < \widetilde{\lambda}$: `expSmooth γ lamHat lamPrev > 0` iff
$\gamma < \widetilde{\lambda} / (\widetilde{\lambda} - \hat{\lambda}) \in (0, 1)$. -/
theorem expSmooth_pos_iff_of_neg_left {lamHat lamPrev : ℝ} (hHat : lamHat < 0)
    (hPrev : 0 < lamPrev) (γ : ℝ) :
    (0 < expSmooth γ lamHat lamPrev ↔ γ < lamPrev / (lamPrev - lamHat)) ∧
      0 < lamPrev / (lamPrev - lamHat) ∧ lamPrev / (lamPrev - lamHat) < 1 := by
  have hDiffPos : 0 < lamPrev - lamHat := by linarith
  refine ⟨?_, div_pos hPrev hDiffPos, (div_lt_one hDiffPos).mpr (by linarith)⟩
  rw [expSmooth_apply, smul_eq_mul, smul_eq_mul, lt_div_iff₀ hDiffPos]
  constructor <;> intro h <;> linarith

/-- Positivity preservation of `expSmooth γ lamHat lamPrev` for $0 \le \gamma < 1$,
$\hat{\lambda} \ge 0$, and $\widetilde{\lambda} > 0$. -/
theorem expSmooth_pos_of_nonneg {γ lamHat lamPrev : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hHat : 0 ≤ lamHat) (hPrev : 0 < lamPrev) :
    0 < expSmooth γ lamHat lamPrev := by
  rw [expSmooth_apply, smul_eq_mul, smul_eq_mul]
  have h1 : 0 ≤ γ * lamHat := mul_nonneg hγ₀ hHat
  have h2 : 0 < (1 - γ) * lamPrev := mul_pos (by linarith) hPrev
  linarith

/-- Square-root multiplicative inflation `inflateEnsemble (Real.sqrt lam)` preserves
`ensembleMean` ($N \ge 1$). -/
theorem ensembleMean_inflateEnsemble_sqrt {N : ℕ} {nx : Type*} (hN : 0 < N) (lam : ℝ)
    (E : Fin N → nx → ℝ) :
    ensembleMean (inflateEnsemble (Real.sqrt lam) E) = ensembleMean E :=
  ensembleMean_inflateEnsemble hN (Real.sqrt lam) E

/-- Square-root multiplicative inflation `inflateEnsemble (Real.sqrt lam)` scales
`normalizedAnomalyMatrix` by $\sqrt{\lambda}$ ($N \ge 1$). -/
theorem normalizedAnomalyMatrix_inflateEnsemble_sqrt {N : ℕ} {nx : Type*} (hN : 0 < N) (lam : ℝ)
    (E : Fin N → nx → ℝ) :
    normalizedAnomalyMatrix (inflateEnsemble (Real.sqrt lam) E) =
      Real.sqrt lam • normalizedAnomalyMatrix E := by
  rw [normalizedAnomalyMatrix_def, normalizedAnomalyMatrix_def,
    ensembleAnomalyMatrix_inflateEnsemble hN, smul_comm]

/-- Square-root multiplicative inflation `inflateEnsemble (Real.sqrt lam)` scales
`ensembleCovarianceMatrix` by $\lambda$ whenever $N \ge 1$ and $\lambda \ge 0$. -/
theorem ensembleCovarianceMatrix_inflateEnsemble_sqrt {N : ℕ} {nx : Type*} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 ≤ lam) (E : Fin N → nx → ℝ) :
    ensembleCovarianceMatrix (inflateEnsemble (Real.sqrt lam) E) =
      lam • ensembleCovarianceMatrix E := by
  rw [ensembleCovarianceMatrix_inflateEnsemble hN, Real.sq_sqrt hlam]

end MultiplicativeInflation

end Papers.arxiv_2202_02272
