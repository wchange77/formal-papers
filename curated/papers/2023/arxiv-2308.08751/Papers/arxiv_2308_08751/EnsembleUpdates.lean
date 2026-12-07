module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Papers.arxiv_2308_08751.KalmanOperators
public import TauCeti.Analysis.Matrix.SampleSecondMoment

/-!
# Ensemble Sample Moments, Single-Step REnKF Algebraic Identities, and Evaluation Metrics

Formalizes empirical ensemble moments, single-step $\mathsf{EnKF}$ / $\mathsf{REnKF}$ forecast
and analysis updates, linear-dynamics covariance and offset decompositions, the offset trace
inequality, and the Monte Carlo evaluation metrics of *Ensemble Kalman Filters with Resampling*
(`arXiv:2308.08751v1`).

## Main declarations

- `Papers.«arxiv-2308.08751».sampleMean`, `Papers.«arxiv-2308.08751».sampleCov`,
  `Papers.«arxiv-2308.08751».uncenteredSampleCov`, `Papers.«arxiv-2308.08751».sampleCrossCov`:
  empirical ensemble mean, Bessel-corrected covariance
  (`ProbabilityTheory.ensembleCovarianceMatrix`), $N^{-1}$-normalized uncentered second moment
  (`TauCeti.sampleSecondMoment`), and Bessel-corrected cross-covariance.
- `Papers.«arxiv-2308.08751».sampleCov_posSemidef`,
  `Papers.«arxiv-2308.08751».sampleCov_eq_uncentered_sub`,
  `Papers.«arxiv-2308.08751».sampleCrossCov_eq_uncentered_sub`,
  `Papers.«arxiv-2308.08751».l2_opNorm_vecMulVec_le`: PSD property, population-centering
  identities, and rank-one operator-norm bound.
- `Papers.«arxiv-2308.08751».enkfForecastParticles`,
  `Papers.«arxiv-2308.08751».enkfAnalysisParticles`, `Papers.«arxiv-2308.08751».renkfOffset`,
  `Papers.«arxiv-2308.08751».combinedAnalysisMean`, `Papers.«arxiv-2308.08751».combinedAnalysisCov`:
  single-step forecast/analysis ensembles (`\eqref{eq:predEnKF}`, `\eqref{eq:analEnKF}`),
  perturbed-observation offset $\widehat{O}^{(j)}$, and unified $\phi \in \{0, 1\}$ update
  (`\eqref{eq:Combinedupdate}`).
- `Papers.«arxiv-2308.08751».enkfForecastMean_linear`,
  `Papers.«arxiv-2308.08751».enkfForecastCov_linear`,
  `Papers.«arxiv-2308.08751».enkfAnalysisMean_eq`,
  `Papers.«arxiv-2308.08751».enkfAnalysisCov_eq`: linear-dynamics update identities
  (Table `\ref{tab:sec4}`, Remark `\ref{rem:DeterministicImplementations}`).
- `Papers.«arxiv-2308.08751».trace_renkfOffset_le`,
  `Papers.«arxiv-2308.08751».l2_opNorm_renkfOffset_le`: offset trace bound
  (`\label{lem:OffsetTrace}`) and operator-norm bound.
- `Papers.«arxiv-2308.08751».linearMeanError`, `Papers.«arxiv-2308.08751».l96MeanError`,
  `Papers.«arxiv-2308.08751».ciAverageWidth`, `Papers.«arxiv-2308.08751».ciAverageCoverage`:
  state estimation and uncertainty quantification metrics (`\eqref{eq:meanerror}`–
  `\eqref{eq:CIcoverage}`, `\eqref{eq:l96meanerror}`, Algorithm `\ref{algMetrics}`).

## Source correspondence

- `main.tex`: Section 2 (`\eqref{eq:predEnKF}`,
  `\eqref{eq:analEnKF}`), Section 3.1 (Algorithm `\ref{algEnKFresample}`), Section 3.2.1
  (Table `\ref{tab:sec4}`, Remark `\ref{rem:DeterministicImplementations}`), Section 4
  (`\eqref{eq:meanerror}`–`\eqref{eq:CIcoverage}`, `\eqref{eq:l96meanerror}`), Section 5.1
  Lemma `\label{lem:OffsetTrace}`, and Appendix A (Algorithm `\ref{algMetrics}`).
-/

public section

namespace Papers.arxiv_2308_08751

open Matrix ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Empirical Ensemble Moments and Population-Centering Identities -/

section SampleMoments

variable {N : ℕ} {d k : Type*}

/-- Empirical ensemble mean $\bar{x} = \frac{1}{N}\sum_{n=1}^N x_n$, delegating to
`ProbabilityTheory.ensembleMean`. -/
noncomputable def sampleMean (x : Fin N → d → ℝ) : d → ℝ :=
  ensembleMean x

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def (x : Fin N → d → ℝ) :
    sampleMean x = fun i ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, x n i := by
  rw [sampleMean, ensembleMean_def]

@[simp, grind =]
lemma sampleMean_apply (x : Fin N → d → ℝ) (i : d) :
    sampleMean x i = (N : ℝ)⁻¹ * ∑ n : Fin N, x n i := by
  rw [sampleMean, ensembleMean_apply]

lemma sampleMean_add (x y : Fin N → d → ℝ) :
    sampleMean (fun n ↦ x n + y n) = sampleMean x + sampleMean y := by
  ext i
  simp only [sampleMean_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

lemma sampleMean_sub (x y : Fin N → d → ℝ) :
    sampleMean (fun n ↦ x n - y n) = sampleMean x - sampleMean y := by
  ext i
  simp only [sampleMean_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

lemma sampleMean_mulVec {m : Type*} [Fintype m] (M : Matrix d m ℝ) (x : Fin N → m → ℝ) :
    sampleMean (fun n ↦ M.mulVec (x n)) = M.mulVec (sampleMean x) := by
  ext i
  simp only [sampleMean_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

/-- Bessel-corrected sample covariance
$\frac{1}{N-1}\sum_{n=1}^N (x_n - \bar{x})(x_n - \bar{x})^\top$,
delegating to `ProbabilityTheory.ensembleCovarianceMatrix`. -/
noncomputable def sampleCov (x : Fin N → d → ℝ) : Matrix d d ℝ :=
  ensembleCovarianceMatrix x

/-- Entrywise formula for `sampleCov`. -/
lemma sampleCov_apply (x : Fin N → d → ℝ) (i j : d) :
    sampleCov x i j =
      ((N : ℝ) - 1)⁻¹ * ∑ n : Fin N, (x n i - sampleMean x i) * (x n j - sampleMean x j) := by
  rw [sampleCov, ensembleCovarianceMatrix_apply, sampleMean]

/-- Positive semidefiniteness of `sampleCov` for every ensemble. -/
theorem sampleCov_posSemidef [Finite d] (x : Fin N → d → ℝ) : (sampleCov x).PosSemidef := by
  rcases (by omega : N = 0 ∨ N = 1 ∨ 2 ≤ N) with rfl | rfl | hN
  · have h0 : sampleCov x = 0 := by ext i j; simp [sampleCov_apply]
    rw [h0]; exact Matrix.PosSemidef.zero
  · have h0 : sampleCov x = 0 := by ext i j; simp [sampleCov_apply]
    rw [h0]; exact Matrix.PosSemidef.zero
  · exact posSemidef_ensembleCovarianceMatrix hN x

/-- Uncentered $N^{-1}$-normalized empirical second moment $\frac{1}{N}\sum_{n=1}^N x_n x_n^\top$,
delegating to `TauCeti.sampleSecondMoment`. -/
noncomputable def uncenteredSampleCov (x : Fin N → d → ℝ) : Matrix d d ℝ :=
  TauCeti.sampleSecondMoment x

/-- Identification of `uncenteredSampleCov` with `TauCeti.sampleSecondMoment`. -/
lemma uncenteredSampleCov_eq_sampleSecondMoment (x : Fin N → d → ℝ) :
    uncenteredSampleCov x = TauCeti.sampleSecondMoment x := by rfl

/-- Entrywise formula for `uncenteredSampleCov`. -/
@[simp, grind =]
lemma uncenteredSampleCov_apply (x : Fin N → d → ℝ) (i j : d) :
    uncenteredSampleCov x i j = (N : ℝ)⁻¹ * ∑ n : Fin N, x n i * x n j := by
  simp [uncenteredSampleCov, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]

/-- Symmetry of `uncenteredSampleCov`. -/
lemma uncenteredSampleCov_isSymm (x : Fin N → d → ℝ) : (uncenteredSampleCov x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, uncenteredSampleCov_apply, mul_comm]

/-- Positive semidefiniteness of `uncenteredSampleCov`. -/
theorem uncenteredSampleCov_posSemidef [Finite d] (x : Fin N → d → ℝ) :
    (uncenteredSampleCov x).PosSemidef := by
  exact TauCeti.posSemidef_sampleSecondMoment x

/-- Bessel-corrected empirical cross-covariance
$\widehat{C}_{u\eta} = \frac{1}{N-1}\sum_{n=1}^N (u_n - \bar{u})(\eta_n - \bar{\eta})^\top$. -/
noncomputable def sampleCrossCov (u : Fin N → d → ℝ) (η : Fin N → k → ℝ) : Matrix d k ℝ :=
  Matrix.of fun i j ↦
    ((N : ℝ) - 1)⁻¹ * ∑ n : Fin N, (u n i - sampleMean u i) * (η n j - sampleMean η j)

/-- Entrywise formula for `sampleCrossCov`. -/
@[simp, grind =]
lemma sampleCrossCov_apply (u : Fin N → d → ℝ) (η : Fin N → k → ℝ) (i : d) (j : k) :
    sampleCrossCov u η i j =
      ((N : ℝ) - 1)⁻¹ * ∑ n : Fin N, (u n i - sampleMean u i) * (η n j - sampleMean η j) := by rfl

/-- Transpose of `sampleCrossCov u η` equals `sampleCrossCov η u`. -/
lemma sampleCrossCov_transpose (u : Fin N → d → ℝ) (η : Fin N → k → ℝ) :
    (sampleCrossCov u η)ᵀ = sampleCrossCov η u := by
  ext j i
  simp only [Matrix.transpose_apply, sampleCrossCov_apply, mul_comm]

/-- Rank-one outer product `Matrix.vecMulVec u v` has `ℓ²` operator norm bounded by
`vecL2Norm u * vecL2Norm v`. -/
theorem l2_opNorm_vecMulVec_le [Fintype d] [Fintype k] [DecidableEq k] (u : d → ℝ) (v : k → ℝ) :
    ‖Matrix.vecMulVec u v‖ ≤ vecL2Norm u * vecL2Norm v := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg v)) fun x ↦ ?_
  have hmul : (Matrix.vecMulVec u v).toEuclideanLin x =
      (inner ℝ (WithLp.toLp 2 v) x) • (WithLp.toLp 2 u) := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.vecMulVec_apply,
      dotProduct, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(Matrix.vecMulVec u v).toEuclideanLin x‖ ≤ _
  rw [hmul, norm_smul, Real.norm_eq_abs, ← vecL2Norm_def u]
  have hcs : |inner ℝ (WithLp.toLp 2 v) x| ≤ vecL2Norm v * ‖x‖ := by
    rw [vecL2Norm_def]
    exact abs_real_inner_le_norm (WithLp.toLp 2 v) x
  calc |inner ℝ (WithLp.toLp 2 v) x| * vecL2Norm u
      ≤ (vecL2Norm v * ‖x‖) * vecL2Norm u :=
        mul_le_mul_of_nonneg_right hcs (vecL2Norm_nonneg u)
    _ = vecL2Norm u * vecL2Norm v * ‖x‖ := by ring

/-- Population-centering identity for `sampleCrossCov` when $N \ge 2$:
$\widehat{C}_{u\eta} = \frac{N}{N-1}\big(\frac{1}{N}\sum_{n=1}^N
(u_n - \mu_u)(\eta_n - \mu_\eta)^\top - (\bar{u} - \mu_u)(\bar{\eta} - \mu_\eta)^\top\big)$. -/
theorem sampleCrossCov_eq_uncentered_sub (hN : 2 ≤ N) (u : Fin N → d → ℝ) (η : Fin N → k → ℝ)
    (μu : d → ℝ) (μη : k → ℝ) :
    sampleCrossCov u η =
      ((N : ℝ) / ((N : ℝ) - 1)) •
        ((Matrix.of fun i j ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, (u n i - μu i) * (η n j - μη j)) -
          Matrix.vecMulVec (sampleMean u - μu) (sampleMean η - μη)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  ext i j
  simp only [sampleCrossCov_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
  have hsum_u : ∑ n : Fin N, (u n i - μu i) = (N : ℝ) * (sampleMean u i - μu i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sampleMean_apply, mul_sub, mul_inv_cancel_left₀ hNne]
  have hsum_η : ∑ n : Fin N, (η n j - μη j) = (N : ℝ) * (sampleMean η j - μη j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sampleMean_apply, mul_sub, mul_inv_cancel_left₀ hNne]
  have hdecomp : ∑ n : Fin N, (u n i - sampleMean u i) * (η n j - sampleMean η j) =
      (∑ n : Fin N, (u n i - μu i) * (η n j - μη j)) -
        (N : ℝ) * (sampleMean u i - μu i) * (sampleMean η j - μη j) := by
    have hpt (n : Fin N) :
        (u n i - sampleMean u i) * (η n j - sampleMean η j) =
          (u n i - μu i) * (η n j - μη j) - (u n i - μu i) * (sampleMean η j - μη j) -
            (sampleMean u i - μu i) * (η n j - μη j) +
            (sampleMean u i - μu i) * (sampleMean η j - μη j) := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hsum_u, hsum_η]
    ring
  rw [hdecomp]
  field_simp [hNne, hN1ne]

/-- Population-centering identity for `sampleCov` when $N \ge 2$:
$S = \frac{N}{N-1}\big(\frac{1}{N}\sum_{n=1}^N (x_n - \mu)(x_n - \mu)^\top
- (\bar{x} - \mu)(\bar{x} - \mu)^\top\big)$. -/
theorem sampleCov_eq_uncentered_sub (hN : 2 ≤ N) (x : Fin N → d → ℝ) (μ : d → ℝ) :
    sampleCov x =
      ((N : ℝ) / ((N : ℝ) - 1)) •
        (uncenteredSampleCov (fun n ↦ x n - μ) -
          Matrix.vecMulVec (sampleMean x - μ) (sampleMean x - μ)) := by
  have h := sampleCrossCov_eq_uncentered_sub hN x x μ μ
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simpa [sampleCov_apply, sampleCrossCov_apply, uncenteredSampleCov_apply] using hij

end SampleMoments

/-! ### 2. Single-Step EnKF / REnKF Updates and Linear-Dynamics Identities -/

section SingleStepREnKF

/-- Forecast ensemble particles $\widehat{u}_n^{(j)} = \Psi(u_n^{(j-1)}) + \xi_n^{(j)}$
(`\eqref{eq:predEnKF}`). -/
def enkfForecastParticles {N : ℕ} {d : Type*} (Ψ : (d → ℝ) → (d → ℝ)) (u : Fin N → d → ℝ)
    (ξ : Fin N → d → ℝ) : Fin N → d → ℝ :=
  fun n ↦ Ψ (u n) + ξ n

@[simp]
lemma enkfForecastParticles_apply {N : ℕ} {d : Type*} (Ψ : (d → ℝ) → (d → ℝ))
    (u ξ : Fin N → d → ℝ) (n : Fin N) :
    enkfForecastParticles Ψ u ξ n = Ψ (u n) + ξ n := by rfl

/-- Bilinear summation helper for empirical covariance expansion. -/
private lemma sum_mulVec_bilinear {N : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) (x : Fin N → α → ℝ) (y : Fin N → β → ℝ) :
    c * ∑ n : Fin N, (∑ a : α, f a * x n a) * (∑ b : β, g b * y n b) =
      ∑ b : β, (∑ a : α, f a * (c * ∑ n : Fin N, x n a * y n b)) * g b := by
  have hL :
      c * ∑ n : Fin N, (∑ a : α, f a * x n a) * (∑ b : β, g b * y n b) =
        ∑ n : Fin N, ∑ b : β, ∑ a : α, c * (f a * x n a * (g b * y n b)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
  have hR :
      ∑ b : β, (∑ a : α, f a * (c * ∑ n : Fin N, x n a * y n b)) * g b =
        ∑ b : β, ∑ a : α, ∑ n : Fin N, c * (f a * x n a * (g b * y n b)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun n _ ↦ by ring
  have hswap :
      ∑ n : Fin N, ∑ b : β, ∑ a : α, c * (f a * x n a * (g b * y n b)) =
        ∑ b : β, ∑ a : α, ∑ n : Fin N, c * (f a * x n a * (g b * y n b)) :=
    calc ∑ n : Fin N, ∑ b : β, ∑ a : α, c * (f a * x n a * (g b * y n b))
        = ∑ b : β, ∑ n : Fin N, ∑ a : α, c * (f a * x n a * (g b * y n b)) :=
          Finset.sum_comm
      _ = ∑ b : β, ∑ a : α, ∑ n : Fin N, c * (f a * x n a * (g b * y n b)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hL, hswap, ← hR]

section ForecastLinear

variable {N : ℕ} {d : Type*} [Fintype d]

/-- **Linear forecast mean identity (Table `\ref{tab:sec4}`)**: for $\Psi(u) = A u$,
$\widehat{m}^{(j)} = A \bar{u}^{(j-1)} + \bar{\xi}^{(j)}$. -/
theorem enkfForecastMean_linear (A : Matrix d d ℝ) (u : Fin N → d → ℝ) (ξ : Fin N → d → ℝ) :
    sampleMean (enkfForecastParticles A.mulVec u ξ) = A.mulVec (sampleMean u) + sampleMean ξ := by
  unfold enkfForecastParticles
  rw [sampleMean_add, sampleMean_mulVec]

/-- **Linear forecast covariance identity (Table `\ref{tab:sec4}`)**: for $\Psi(u) = A u$,
$\widehat{C}^{(j)} = A S^{(j-1)} A^\top + \widehat{\Xi}^{(j)} + A \widehat{C}_{u\xi}^{(j)} +
\widehat{C}_{\xi u}^{(j)} A^\top$. -/
theorem enkfForecastCov_linear (A : Matrix d d ℝ) (u : Fin N → d → ℝ) (ξ : Fin N → d → ℝ) :
    sampleCov (enkfForecastParticles A.mulVec u ξ) =
      A * sampleCov u * Aᵀ + sampleCov ξ +
        A * sampleCrossCov u ξ + sampleCrossCov ξ u * Aᵀ := by
  have hmean := enkfForecastMean_linear A u ξ
  have hdiff (i : d) (n : Fin N) :
      (A.mulVec (u n) + ξ n) i - (A.mulVec (sampleMean u) + sampleMean ξ) i =
        (∑ a : d, A i a * (u n a - sampleMean u a)) + (ξ n i - sampleMean ξ i) := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  ext i j
  simp only [sampleCov_apply, enkfForecastParticles, hmean, hdiff, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, sampleCrossCov_apply]
  set c : ℝ := ((N : ℝ) - 1)⁻¹
  set du : Fin N → d → ℝ := fun n a ↦ u n a - sampleMean u a
  set dξ : Fin N → d → ℝ := fun n a ↦ ξ n a - sampleMean ξ a
  have hL :
      c * ∑ n : Fin N,
          ((∑ a : d, A i a * du n a) + dξ n i) * ((∑ b : d, A j b * du n b) + dξ n j) =
        (c * ∑ n : Fin N, (∑ a : d, A i a * du n a) * (∑ b : d, A j b * du n b)) +
          (c * ∑ n : Fin N, dξ n i * dξ n j) +
          (c * ∑ n : Fin N, (∑ a : d, A i a * du n a) * dξ n j) +
          (c * ∑ n : Fin N, dξ n i * (∑ b : d, A j b * du n b)) := by
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib, mul_add]
    ring
  have h1 := sum_mulVec_bilinear c (A i) (A j) du du
  have h3 :
      c * ∑ n : Fin N, (∑ a : d, A i a * du n a) * dξ n j =
        ∑ a : d, A i a * (c * ∑ n : Fin N, du n a * dξ n j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have h4 :
      c * ∑ n : Fin N, dξ n i * (∑ b : d, A j b * du n b) =
        ∑ b : d, (c * ∑ n : Fin N, dξ n i * du n b) * A j b := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hL, h1, h3, h4]

end ForecastLinear

section AnalysisMean

variable {N : ℕ} {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]

/-- Analysis ensemble particles $u_n^{(j)} = (I - K H)\widehat{u}_n^{(j)} + K(y + \eta_n^{(j)})$
(`\eqref{eq:analEnKF}`). -/
noncomputable def enkfAnalysisParticles [DecidableEq d] (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (uHat : Fin N → d → ℝ) (y : k → ℝ) (η : Fin N → k → ℝ) : Fin N → d → ℝ :=
  let CHat := sampleCov uHat
  let K := kalmanGain H Γ CHat
  fun n ↦ ((1 : Matrix d d ℝ) - K * H).mulVec (uHat n) + K.mulVec (y + η n)

lemma enkfAnalysisParticles_apply [DecidableEq d] (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (uHat : Fin N → d → ℝ) (y : k → ℝ) (η : Fin N → k → ℝ) (n : Fin N) :
    enkfAnalysisParticles H Γ uHat y η n =
      ((1 : Matrix d d ℝ) - kalmanGain H Γ (sampleCov uHat) * H).mulVec (uHat n) +
        (kalmanGain H Γ (sampleCov uHat)).mulVec (y + η n) := by rfl

/-- **Analysis mean identity (Table `\ref{tab:sec4}`)**:
$\widehat{\mu}^{(j)} = \mathscr{M}(\widehat{m}^{(j)}, \widehat{C}^{(j)}; y^{(j)}) +
\mathscr{K}(\widehat{C}^{(j)}) \bar{\eta}^{(j)}$. -/
theorem enkfAnalysisMean_eq [DecidableEq d] (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (uHat : Fin N → d → ℝ) (y : k → ℝ) (η : Fin N → k → ℝ) :
    sampleMean (enkfAnalysisParticles H Γ uHat y η) =
      kalmanMeanUpdate H Γ (sampleMean uHat) (sampleCov uHat) y +
        (kalmanGain H Γ (sampleCov uHat)).mulVec (sampleMean η) := by
  by_cases hN : N = 0
  · subst hN
    have hcov0 : sampleCov uHat = 0 := by ext i j; simp [sampleCov_apply]
    have hK0 : kalmanGain H Γ (sampleCov uHat) = 0 := by
      simp [kalmanGain_def, hcov0]
    ext i
    simp [enkfAnalysisParticles, sampleMean_apply, kalmanMeanUpdate_def, hK0]
  · set K := kalmanGain H Γ (sampleCov uHat)
    have hconst : sampleMean (fun _ : Fin N ↦ y) = y := by
      ext i
      simp only [sampleMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]
    have hpart : enkfAnalysisParticles H Γ uHat y η =
        fun n ↦ ((1 : Matrix d d ℝ) - K * H).mulVec (uHat n) + K.mulVec y + K.mulVec (η n) := by
      funext n
      simp only [enkfAnalysisParticles, K, Matrix.mulVec_add, add_assoc]
    rw [hpart, sampleMean_add, sampleMean_add, sampleMean_mulVec, sampleMean_mulVec,
      sampleMean_mulVec, hconst]
    ext i
    simp only [kalmanMeanUpdate_def, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    dsimp only [K]
    ring

/-- Unified analysis mean update (`\eqref{eq:Combinedupdate}`, Remark
`\ref{rem:DeterministicImplementations}`), covering deterministic square-root ($\phi = 0$) and
stochastic perturbed-observation ($\phi = 1$) updates. -/
noncomputable def combinedAnalysisMean (φ : ℝ) (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (mHat : d → ℝ) (CHat : Matrix d d ℝ) (y ηBar : k → ℝ) : d → ℝ :=
  kalmanMeanUpdate H Γ mHat CHat y + φ • (kalmanGain H Γ CHat).mulVec ηBar

lemma combinedAnalysisMean_def (φ : ℝ) (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (mHat : d → ℝ) (CHat : Matrix d d ℝ) (y ηBar : k → ℝ) :
    combinedAnalysisMean φ H Γ mHat CHat y ηBar =
      kalmanMeanUpdate H Γ mHat CHat y + φ • (kalmanGain H Γ CHat).mulVec ηBar := by rfl

@[simp]
lemma combinedAnalysisMean_zero (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (mHat : d → ℝ) (CHat : Matrix d d ℝ) (y ηBar : k → ℝ) :
    combinedAnalysisMean 0 H Γ mHat CHat y ηBar = kalmanMeanUpdate H Γ mHat CHat y := by
  simp [combinedAnalysisMean]

@[simp]
lemma combinedAnalysisMean_one (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (mHat : d → ℝ) (CHat : Matrix d d ℝ) (y ηBar : k → ℝ) :
    combinedAnalysisMean 1 H Γ mHat CHat y ηBar =
      kalmanMeanUpdate H Γ mHat CHat y + (kalmanGain H Γ CHat).mulVec ηBar := by
  simp [combinedAnalysisMean]

end AnalysisMean

section AnalysisCovAndOffset

variable {N : ℕ} {d k : Type*} [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]

/-- Perturbed-observation covariance offset $\widehat{O}^{(j)}$ (`\eqref{eq:Offset}`):
$\mathscr{K}(\widehat{C})(\widehat{\Gamma} - \Gamma)\mathscr{K}(\widehat{C})^\top +
(I - \mathscr{K}(\widehat{C}) H)\widehat{C}_{u\eta}\mathscr{K}(\widehat{C})^\top +
\mathscr{K}(\widehat{C})\widehat{C}_{u\eta}^\top (I - H^\top \mathscr{K}(\widehat{C})^\top)$. -/
noncomputable def renkfOffset (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (CHat : Matrix d d ℝ) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) : Matrix d d ℝ :=
  let K := kalmanGain H Γ CHat
  K * (ΓHat - Γ) * Kᵀ +
    ((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ +
    K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ)

lemma renkfOffset_def (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (CHat : Matrix d d ℝ) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) :
    renkfOffset H Γ CHat ΓHat Cuη =
      kalmanGain H Γ CHat * (ΓHat - Γ) * (kalmanGain H Γ CHat)ᵀ +
        ((1 : Matrix d d ℝ) - kalmanGain H Γ CHat * H) * Cuη * (kalmanGain H Γ CHat)ᵀ +
        kalmanGain H Γ CHat * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * (kalmanGain H Γ CHat)ᵀ) := by rfl

/-- **Analysis covariance identity (Table `\ref{tab:sec4}`)**: for $\Gamma \succ 0$,
$\widehat{\Sigma}^{(j)} = \mathscr{C}(\widehat{C}^{(j)}) + \widehat{O}^{(j)}$. -/
theorem enkfAnalysisCov_eq (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (uHat : Fin N → d → ℝ) (y : k → ℝ) (η : Fin N → k → ℝ) :
    sampleCov (enkfAnalysisParticles H Γ uHat y η) =
      kalmanCovUpdate H Γ (sampleCov uHat) +
        renkfOffset H Γ (sampleCov uHat) (sampleCov η) (sampleCrossCov uHat η) := by
  set CHat := sampleCov uHat
  set K := kalmanGain H Γ CHat
  set P := (1 : Matrix d d ℝ) - K * H
  have hmean := enkfAnalysisMean_eq H Γ uHat y η
  have hdiff (n : Fin N) (i : d) :
      enkfAnalysisParticles H Γ uHat y η n i -
          sampleMean (enkfAnalysisParticles H Γ uHat y η) i =
        (∑ a : d, P i a * (uHat n a - sampleMean uHat a)) +
          (∑ l : k, K i l * (η n l - sampleMean η l)) := by
    rw [hmean]
    have hpart : enkfAnalysisParticles H Γ uHat y η n i =
        P.mulVec (uHat n) i + K.mulVec y i + K.mulVec (η n) i := by
      dsimp only [enkfAnalysisParticles, P, K, CHat]
      simp only [Matrix.mulVec_add, Pi.add_apply, add_assoc]
    have hm : (kalmanMeanUpdate H Γ (sampleMean uHat) CHat y + K.mulVec (sampleMean η)) i =
        P.mulVec (sampleMean uHat) i + K.mulVec y i + K.mulVec (sampleMean η) i := by
      simp only [kalmanMeanUpdate_def, Pi.add_apply, Pi.sub_apply, P, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      dsimp only [K]
      ring
    have hsubP : P.mulVec (uHat n) i - P.mulVec (sampleMean uHat) i =
        ∑ a : d, P i a * (uHat n a - sampleMean uHat a) := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    have hsubK : K.mulVec (η n) i - K.mulVec (sampleMean η) i =
        ∑ l : k, K i l * (η n l - sampleMean η l) := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [hpart, hm]
    linarith
  have hquad : sampleCov (enkfAnalysisParticles H Γ uHat y η) =
      P * CHat * Pᵀ + K * sampleCov η * Kᵀ +
        P * sampleCrossCov uHat η * Kᵀ + K * (sampleCrossCov uHat η)ᵀ * Pᵀ := by
    ext i j
    simp only [sampleCov_apply, hdiff, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      sampleCrossCov_apply, CHat]
    set c : ℝ := ((N : ℝ) - 1)⁻¹
    set du : Fin N → d → ℝ := fun n a ↦ uHat n a - sampleMean uHat a
    set dη : Fin N → k → ℝ := fun n l ↦ η n l - sampleMean η l
    have hL :
        c * ∑ n : Fin N,
            ((∑ a : d, P i a * du n a) + (∑ l : k, K i l * dη n l)) *
            ((∑ b : d, P j b * du n b) + (∑ m : k, K j m * dη n m)) =
          (c * ∑ n : Fin N, (∑ a : d, P i a * du n a) * (∑ b : d, P j b * du n b)) +
            (c * ∑ n : Fin N, (∑ a : d, P i a * du n a) * (∑ m : k, K j m * dη n m)) +
            (c * ∑ n : Fin N, (∑ l : k, K i l * dη n l) * (∑ b : d, P j b * du n b)) +
            (c * ∑ n : Fin N, (∑ l : k, K i l * dη n l) * (∑ m : k, K j m * dη n m)) := by
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib, mul_add, add_assoc]
    rw [hL, sum_mulVec_bilinear c (P i) (P j) du du,
      sum_mulVec_bilinear c (P i) (K j) du dη,
      sum_mulVec_bilinear c (K i) (P j) dη du,
      sum_mulVec_bilinear c (K i) (K j) dη dη]
    have hsym_uη :
        ∑ b : d, (∑ l : k, K i l * (c * ∑ n : Fin N, dη n l * du n b)) * P j b =
          ∑ b : d, (∑ l : k, K i l * (c * ∑ n : Fin N, du n b * dη n l)) * P j b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 2
      exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
    rw [hsym_uη]
    ring
  have hjoseph : kalmanCovUpdate H Γ CHat = P * CHat * Pᵀ + K * Γ * Kᵀ :=
    kalmanCovUpdate_eq_joseph H (sampleCov_posSemidef uHat) hΓ
  have hPT : Pᵀ = (1 : Matrix d d ℝ) - Hᵀ * Kᵀ := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul]
  rw [hquad, hjoseph, renkfOffset]
  have hcancel :
      P * CHat * Pᵀ + K * sampleCov η * Kᵀ + P * sampleCrossCov uHat η * Kᵀ +
          K * (sampleCrossCov uHat η)ᵀ * Pᵀ =
        P * CHat * Pᵀ + K * Γ * Kᵀ +
          (K * (sampleCov η - Γ) * Kᵀ + P * sampleCrossCov uHat η * Kᵀ +
            K * (sampleCrossCov uHat η)ᵀ * Pᵀ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  simpa only [hPT] using hcancel

/-- Unified analysis covariance update (`\eqref{eq:Combinedupdate}`, Remark
`\ref{rem:DeterministicImplementations}`), covering deterministic square-root ($\phi = 0$) and
stochastic perturbed-observation ($\phi = 1$) updates. -/
noncomputable def combinedAnalysisCov (φ : ℝ) (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (CHat : Matrix d d ℝ) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) : Matrix d d ℝ :=
  kalmanCovUpdate H Γ CHat + φ • renkfOffset H Γ CHat ΓHat Cuη

lemma combinedAnalysisCov_def (φ : ℝ) (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (CHat : Matrix d d ℝ) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) :
    combinedAnalysisCov φ H Γ CHat ΓHat Cuη =
      kalmanCovUpdate H Γ CHat + φ • renkfOffset H Γ CHat ΓHat Cuη := by rfl

@[simp]
lemma combinedAnalysisCov_zero (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (CHat : Matrix d d ℝ) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) :
    combinedAnalysisCov 0 H Γ CHat ΓHat Cuη = kalmanCovUpdate H Γ CHat := by
  simp [combinedAnalysisCov]

@[simp]
lemma combinedAnalysisCov_one (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (CHat : Matrix d d ℝ) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) :
    combinedAnalysisCov 1 H Γ CHat ΓHat Cuη =
      kalmanCovUpdate H Γ CHat + renkfOffset H Γ CHat ΓHat Cuη := by
  simp [combinedAnalysisCov]

/-- The $\phi = 1$ unified update equals the perturbed-observation $\mathsf{EnKF}/\mathsf{REnKF}$
analysis mean and covariance. -/
theorem enkfAnalysis_eq_combinedAnalysis_one (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    (hΓ : Γ.PosDef) (uHat : Fin N → d → ℝ) (y : k → ℝ) (η : Fin N → k → ℝ) :
    sampleMean (enkfAnalysisParticles H Γ uHat y η) =
        combinedAnalysisMean 1 H Γ (sampleMean uHat) (sampleCov uHat) y (sampleMean η) ∧
      sampleCov (enkfAnalysisParticles H Γ uHat y η) =
        combinedAnalysisCov 1 H Γ (sampleCov uHat) (sampleCov η) (sampleCrossCov uHat η) :=
  ⟨by rw [enkfAnalysisMean_eq, combinedAnalysisMean_one],
    by rw [enkfAnalysisCov_eq H hΓ, combinedAnalysisCov_one]⟩

/-- **Trace of offset (`\label{lem:OffsetTrace}`)**: for $C \succeq 0$ and $\Gamma \succ 0$,
$\mathrm{Tr}(\widehat{O}) \le \|H\|_{\mathrm{op}}^2 \|\widehat{\Gamma} - \Gamma\|_{\mathrm{op}}
\|\Gamma^{-1}\|_{\mathrm{op}}^2 \|C\|_{\mathrm{op}} \mathrm{Tr}(C) +
2(1 + \|C\|_{\mathrm{op}} \|H\|_{\mathrm{op}}^2 \|\Gamma^{-1}\|_{\mathrm{op}})
\|\Gamma^{-1}\|_{\mathrm{op}} \|\widehat{C}_{u\eta}\|_{\mathrm{op}} \|H\|_{\mathrm{op}}
\mathrm{Tr}(C)$. -/
theorem trace_renkfOffset_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {C : Matrix d d ℝ}
    (hC : C.PosSemidef) (hΓ : Γ.PosDef) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) :
    (renkfOffset H Γ C ΓHat Cuη).trace ≤
      ‖H‖ ^ 2 * ‖ΓHat - Γ‖ * ‖Γ⁻¹‖ ^ 2 * ‖C‖ * C.trace +
        2 * (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Γ⁻¹‖ * ‖Cuη‖ * ‖H‖ * C.trace := by
  set K := kalmanGain H Γ C
  set Sinv := (kalmanInnovCov H Γ C)⁻¹
  have hSinv_norm : ‖Sinv‖ ≤ ‖Γ⁻¹‖ := l2_opNorm_kalmanInnovCov_inv_le H hC hΓ
  have hHT : ‖Hᵀ‖ = ‖H‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose H
  have hCsymm : Cᵀ = C := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hSinv_symm : Sinvᵀ = Sinv := by
    have hS_posDef : (kalmanInnovCov H Γ C).PosDef := posDef_kalmanInnovCov H hC hΓ
    simpa [Sinv, Matrix.conjTranspose_eq_transpose_of_trivial] using hS_posDef.inv.isHermitian.eq
  have hKT : Kᵀ = Sinv * H * C := by
    have hSinvT' : (H * (C * Hᵀ) + Γ)⁻¹ᵀ = Sinv := by
      simpa [Sinv, kalmanInnovCov_def, Matrix.mul_assoc] using hSinv_symm
    simp only [K, kalmanGain_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      hCsymm, Matrix.mul_assoc, hSinvT']
  have hO1 : (K * (ΓHat - Γ) * Kᵀ).trace ≤
      ‖H‖ ^ 2 * ‖ΓHat - Γ‖ * ‖Γ⁻¹‖ ^ 2 * ‖C‖ * C.trace := by
    have hKTK_psd : (Kᵀ * K).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self K
    have hCC_psd : (C * C).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hCsymm] using
        Matrix.posSemidef_conjTranspose_mul_self C
    have hHCCH_psd : (H * (C * C) * Hᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hCC_psd.mul_mul_conjTranspose_same H
    have htr1 : (K * (ΓHat - Γ) * Kᵀ).trace ≤ ‖ΓHat - Γ‖ * (Kᵀ * K).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      exact trace_mul_le_l2_opNorm_mul_trace (ΓHat - Γ) hKTK_psd
    have htr2 : (Kᵀ * K).trace ≤ ‖Γ⁻¹‖ ^ 2 * (H * (C * C) * Hᵀ).trace := by
      have hcyc2 : (Kᵀ * K).trace = ((Sinv * Sinv) * (H * (C * C) * Hᵀ)).trace := by
        rw [hKT]
        have hKeq : K = C * Hᵀ * Sinv := by dsimp only [K]; rw [kalmanGain_def]; rfl
        rw [hKeq]
        calc (Sinv * H * C * (C * Hᵀ * Sinv)).trace
            = ((Sinv * (H * (C * C) * Hᵀ)) * Sinv).trace := by simp only [Matrix.mul_assoc]
          _ = (Sinv * (Sinv * (H * (C * C) * Hᵀ))).trace := Matrix.trace_mul_comm _ _
          _ = ((Sinv * Sinv) * (H * (C * C) * Hᵀ)).trace := by simp only [Matrix.mul_assoc]
      rw [hcyc2]
      calc ((Sinv * Sinv) * (H * (C * C) * Hᵀ)).trace
          ≤ ‖Sinv * Sinv‖ * (H * (C * C) * Hᵀ).trace :=
            trace_mul_le_l2_opNorm_mul_trace (Sinv * Sinv) hHCCH_psd
        _ ≤ (‖Sinv‖ * ‖Sinv‖) * (H * (C * C) * Hᵀ).trace :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Sinv Sinv) hHCCH_psd.trace_nonneg
        _ ≤ (‖Γ⁻¹‖ * ‖Γ⁻¹‖) * (H * (C * C) * Hᵀ).trace :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hSinv_norm hSinv_norm (norm_nonneg _) (norm_nonneg _))
              hHCCH_psd.trace_nonneg
        _ = ‖Γ⁻¹‖ ^ 2 * (H * (C * C) * Hᵀ).trace := by ring
    have htr3 : (H * (C * C) * Hᵀ).trace ≤ ‖H‖ ^ 2 * (C * C).trace := by
      have hcyc3 : (H * (C * C) * Hᵀ).trace = ((Hᵀ * H) * (C * C)).trace := by
        rw [Matrix.trace_mul_comm (H * (C * C)) Hᵀ, Matrix.mul_assoc]
      rw [hcyc3]
      calc ((Hᵀ * H) * (C * C)).trace
          ≤ ‖Hᵀ * H‖ * (C * C).trace := trace_mul_le_l2_opNorm_mul_trace (Hᵀ * H) hCC_psd
        _ ≤ (‖Hᵀ‖ * ‖H‖) * (C * C).trace :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Hᵀ H) hCC_psd.trace_nonneg
        _ = ‖H‖ ^ 2 * (C * C).trace := by rw [hHT, sq]
    have htr4 : (C * C).trace ≤ ‖C‖ * C.trace := trace_mul_le_l2_opNorm_mul_trace C hC
    calc (K * (ΓHat - Γ) * Kᵀ).trace
        ≤ ‖ΓHat - Γ‖ * (Kᵀ * K).trace := htr1
      _ ≤ ‖ΓHat - Γ‖ * (‖Γ⁻¹‖ ^ 2 * (H * (C * C) * Hᵀ).trace) := by gcongr
      _ ≤ ‖ΓHat - Γ‖ * (‖Γ⁻¹‖ ^ 2 * (‖H‖ ^ 2 * (C * C).trace)) := by gcongr
      _ ≤ ‖ΓHat - Γ‖ * (‖Γ⁻¹‖ ^ 2 * (‖H‖ ^ 2 * (‖C‖ * C.trace))) := by gcongr
      _ = ‖H‖ ^ 2 * ‖ΓHat - Γ‖ * ‖Γ⁻¹‖ ^ 2 * ‖C‖ * C.trace := by ring
  have hO2 : (((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ).trace ≤
      (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Γ⁻¹‖ * ‖Cuη‖ * ‖H‖ * C.trace := by
    have hcyc : (((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ).trace =
        ((((1 : Matrix d d ℝ) - K * H) * Cuη * Sinv * H) * C).trace := by
      rw [hKT]; simp only [Matrix.mul_assoc]
    rw [hcyc]
    have htr := trace_mul_le_l2_opNorm_mul_trace (((1 : Matrix d d ℝ) - K * H) * Cuη * Sinv * H) hC
    have h1 := one_sub_kalmanGain_mul_l2_opNorm_le H hC hΓ
    have hnorm : ‖((1 : Matrix d d ℝ) - K * H) * Cuη * Sinv * H‖ ≤
        (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Γ⁻¹‖ * ‖Cuη‖ * ‖H‖ := by
      calc ‖((1 : Matrix d d ℝ) - K * H) * Cuη * Sinv * H‖
          ≤ ‖((1 : Matrix d d ℝ) - K * H) * Cuη * Sinv‖ * ‖H‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖((1 : Matrix d d ℝ) - K * H) * Cuη‖ * ‖Sinv‖) * ‖H‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ ((‖(1 : Matrix d d ℝ) - K * H‖ * ‖Cuη‖) * ‖Sinv‖) * ‖H‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (((1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Cuη‖) * ‖Γ⁻¹‖) * ‖H‖ := by gcongr
        _ = (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Γ⁻¹‖ * ‖Cuη‖ * ‖H‖ := by ring
    exact htr.trans (mul_le_mul_of_nonneg_right hnorm hC.trace_nonneg)
  have hO3 : (K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ)).trace =
      (((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [renkfOffset, Matrix.trace_add, Matrix.trace_add, hO3]
  linarith

/-- Pointwise `ℓ²` operator-norm bound on `renkfOffset` (Section 5.2.4 & 5.3.4). -/
theorem l2_opNorm_renkfOffset_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {C : Matrix d d ℝ}
    (hC : C.PosSemidef) (hΓ : Γ.PosDef) (ΓHat : Matrix k k ℝ) (Cuη : Matrix d k ℝ) :
    ‖renkfOffset H Γ C ΓHat Cuη‖ ≤
      ‖C‖ ^ 2 * ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * ‖ΓHat - Γ‖ +
        2 * ‖C‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Cuη‖ := by
  set K := kalmanGain H Γ C
  have hK : ‖K‖ ≤ ‖C‖ * ‖H‖ * ‖Γ⁻¹‖ := kalmanGain_l2_opNorm_le H hC hΓ
  have h1KH : ‖(1 : Matrix d d ℝ) - K * H‖ ≤ 1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ :=
    one_sub_kalmanGain_mul_l2_opNorm_le H hC hΓ
  have hKT : ‖Kᵀ‖ = ‖K‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose K
  have h1 : ‖K * (ΓHat - Γ) * Kᵀ‖ ≤ ‖C‖ ^ 2 * ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * ‖ΓHat - Γ‖ := by
    calc ‖K * (ΓHat - Γ) * Kᵀ‖
        ≤ ‖K * (ΓHat - Γ)‖ * ‖Kᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖K‖ * ‖ΓHat - Γ‖) * ‖Kᵀ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ((‖C‖ * ‖H‖ * ‖Γ⁻¹‖) * ‖ΓHat - Γ‖) * (‖C‖ * ‖H‖ * ‖Γ⁻¹‖) := by rw [hKT]; gcongr
      _ = ‖C‖ ^ 2 * ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * ‖ΓHat - Γ‖ := by ring
  have h2 : ‖((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ‖ ≤
      ‖C‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Cuη‖ := by
    calc ‖((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ‖
        ≤ ‖((1 : Matrix d d ℝ) - K * H) * Cuη‖ * ‖Kᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(1 : Matrix d d ℝ) - K * H‖ * ‖Cuη‖) * ‖Kᵀ‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ((1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Cuη‖) * (‖C‖ * ‖H‖ * ‖Γ⁻¹‖) := by rw [hKT]; gcongr
      _ = ‖C‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Cuη‖ := by ring
  have h3 : ‖K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ)‖ =
      ‖((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ‖ := by
    have htr : (K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ))ᵀ =
        ((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← htr]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ))).symm
  rw [renkfOffset]
  calc ‖K * (ΓHat - Γ) * Kᵀ + ((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ +
          K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ)‖
      ≤ ‖K * (ΓHat - Γ) * Kᵀ + ((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ‖ +
          ‖K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ)‖ := norm_add_le _ _
    _ ≤ ‖K * (ΓHat - Γ) * Kᵀ‖ + ‖((1 : Matrix d d ℝ) - K * H) * Cuη * Kᵀ‖ +
          ‖K * Cuηᵀ * ((1 : Matrix d d ℝ) - Hᵀ * Kᵀ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖C‖ ^ 2 * ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * ‖ΓHat - Γ‖ +
          2 * ‖C‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖C‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Cuη‖ := by
        rw [h3]; linarith

end AnalysisCovAndOffset

end SingleStepREnKF

/-! ### 3. Evaluation Metrics for Numerical Experiments (Section 4 & Appendix A) -/

section EvaluationMetrics

variable {d : Type*} [Fintype d]

/-- Time-averaged linear mean error $\mathsf{E}_{\mathrm{Linear}} =
\frac{1}{J}\sum_{j=1}^J |\widehat{\mu}^{(j)} - \mu^{(j)}|_2$ (`\eqref{eq:meanerror}`). -/
noncomputable def linearMeanError (J : ℕ) (μHat μ : ℕ → d → ℝ) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, vecL2Norm (μHat j - μ j)

/-- Time-averaged nonlinear state error $\mathsf{E}_{\mathrm{L96}} =
\frac{1}{J}\sum_{j=1}^J |\widehat{\mu}^{(j)} - u^{(j)}|_2$ (`\eqref{eq:l96meanerror}`). -/
noncomputable def l96MeanError (J : ℕ) (μHat u : ℕ → d → ℝ) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, vecL2Norm (μHat j - u j)

/-- Average 95% confidence interval width (`\eqref{eq:CIwidth}`). -/
noncomputable def ciAverageWidth (J : ℕ) (SHat : ℕ → Matrix d d ℝ) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J,
    (Fintype.card d : ℝ)⁻¹ * ∑ i : d, 2 * (1.96 : ℝ) * Real.sqrt (SHat j i i)

/-- Average 95% confidence interval coverage (`\eqref{eq:CIcoverage}`). -/
noncomputable def ciAverageCoverage (J : ℕ) (u μHat : ℕ → d → ℝ) (SHat : ℕ → Matrix d d ℝ) : ℝ :=
  by
    classical
    exact (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J,
      (Fintype.card d : ℝ)⁻¹ * ∑ i : d,
        if |u j i - μHat j i| ≤ (1.96 : ℝ) * Real.sqrt (SHat j i i) then (1 : ℝ) else 0

/-- Monte Carlo averaged linear mean error over $M$ runs (Algorithm `\ref{algMetrics}`). -/
noncomputable def mcLinearMeanError (M J : ℕ) (μHatTrials : Fin M → ℕ → d → ℝ)
    (μ : ℕ → d → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, linearMeanError J (μHatTrials m) μ

/-- Monte Carlo averaged nonlinear state error over $M$ runs (Algorithm `\ref{algMetrics}`). -/
noncomputable def mcL96MeanError (M J : ℕ) (μHatTrials : Fin M → ℕ → d → ℝ)
    (u : ℕ → d → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, l96MeanError J (μHatTrials m) u

/-- Monte Carlo averaged 95% CI width over $M$ runs (Algorithm `\ref{algMetrics}`). -/
noncomputable def mcCiAverageWidth (M J : ℕ) (SHatTrials : Fin M → ℕ → Matrix d d ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ciAverageWidth J (SHatTrials m)

/-- Monte Carlo averaged 95% CI coverage over $M$ runs (Algorithm `\ref{algMetrics}`). -/
noncomputable def mcCiAverageCoverage (M J : ℕ) (u : ℕ → d → ℝ)
    (μHatTrials : Fin M → ℕ → d → ℝ) (SHatTrials : Fin M → ℕ → Matrix d d ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ciAverageCoverage J u (μHatTrials m) (SHatTrials m)

lemma linearMeanError_nonneg (J : ℕ) (μHat μ : ℕ → d → ℝ) : 0 ≤ linearMeanError J μHat μ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun _ _ ↦ vecL2Norm_nonneg _)

lemma l96MeanError_nonneg (J : ℕ) (μHat u : ℕ → d → ℝ) : 0 ≤ l96MeanError J μHat u :=
  linearMeanError_nonneg J μHat u

lemma ciAverageWidth_nonneg (J : ℕ) (SHat : ℕ → Matrix d d ℝ) : 0 ≤ ciAverageWidth J SHat :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

lemma ciAverageCoverage_nonneg (J : ℕ) (u μHat : ℕ → d → ℝ) (SHat : ℕ → Matrix d d ℝ) :
    0 ≤ ciAverageCoverage J u μHat SHat := by
  classical
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ ?_))
  split_ifs <;> norm_num

lemma ciAverageCoverage_le_one (J : ℕ) (u μHat : ℕ → d → ℝ) (SHat : ℕ → Matrix d d ℝ) :
    ciAverageCoverage J u μHat SHat ≤ 1 := by
  classical
  by_cases hJ : J = 0
  · subst hJ; simp [ciAverageCoverage]
  · by_cases hd : Fintype.card d = 0
    · simp [ciAverageCoverage, hd]
    · have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
      have hdpos : (0 : ℝ) < (Fintype.card d : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hcardJ : (Finset.Icc 1 J).card = J := by rw [Nat.card_Icc]; omega
      have hinner (j : ℕ) : (Fintype.card d : ℝ)⁻¹ * ∑ i : d,
          (if |u j i - μHat j i| ≤ (1.96 : ℝ) * Real.sqrt (SHat j i i)
            then (1 : ℝ) else 0) ≤ 1 := by
        rw [inv_mul_le_one₀ hdpos]
        calc ∑ i : d, (if |u j i - μHat j i| ≤ (1.96 : ℝ) * Real.sqrt (SHat j i i)
              then (1 : ℝ) else 0)
            ≤ ∑ _i : d, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = (Fintype.card d : ℝ) := by simp
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hinner j) (inv_nonneg.mpr (Nat.cast_nonneg J))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcardJ, mul_one, inv_mul_cancel₀ hJpos.ne']

end EvaluationMetrics

end Papers.arxiv_2308_08751
