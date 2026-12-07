module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_07020.Selection
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.ConditionalProbability

/-!
# Path-Loss Measurement Model, Covariance Structure, and Conditioning (`arXiv:2604.07020`)

Formalizes the log-distance path-loss measurement model, RSS normalization, pairwise difference
matrix `A_K`, mean vector `m_K(h)`, covariance matrix `Σ_K`, Gaussian orthant probability `Φ`,
Theorem 1 error formula `P_e^{(p)}`, and uniform-prior conditioning lemmas from Sections II–III
of Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
*Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`).

## Main declarations

* `logDistMean`, `rawRssMean`, `normalizeRss`, `normalizedNoiseStd`,
  `hasLaw_normalizedMeasurement`, `iIndepFun_normalizedMeasurements`: path-loss model and affine
  normalization laws.
* `diffPairMatrix`, `diffPairMean`, `diffPairCov`, `gaussianOrthantProb`, `topPErrorFormula`:
  difference matrix `A_K`, mean vector `m_K(h)`, covariance `Σ_K`, and Theorem 1 formula.
* `probReal_eq_avg_cond_uniformOfFinset`, `hasLaw_cond_of_indepFun`,
  `iIndepFun_cond_of_indepFun`, `hasLaw_normalizedMeasurement_cond`,
  `iIndepFun_normalizedMeasurements_cond`, `hasLaw_toLp_of_iIndepFun_gaussianReal`,
  `ae_injective_of_iIndepFun_gaussianReal`: uniform-prior conditioning, joint Euclidean Gaussian
  law, and almost-sure injectivity.
* `exists_pathLoss_model_nondegenerate`: concrete non-degenerate product-space witness.

## Source correspondence

* Section III.A (`\label{subsec:model}`): `logDistMean`, `rawRssMean`.
* Section III.B (`\label{sec:p_closest analysis}`, `\label{thm:top-p-error}`): normalization,
  `diffPairMatrix`, `diffPairMean`, `diffPairCov`, `gaussianOrthantProb`, `topPErrorFormula`,
  and conditioning/Gaussian joint law helpers.

-/

public section

namespace Papers.arxiv_2604_07020

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace NNReal ENNReal

/-! ### Path-Loss Measurement Model and Normalization -/

section PathLossModel

/-- Normalized log-distance path-loss mean `-10 * log₁₀ ‖h - s_i‖`. -/
noncomputable def logDistMean {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (i : Fin s) : ℝ :=
  -10 * Real.logb 10 ‖h - sensorPos i‖

/-- Definitional equation for `logDistMean`. -/
theorem logDistMean_def {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (i : Fin s) :
    logDistMean sensorPos h i = -10 * Real.logb 10 ‖h - sensorPos i‖ := by rfl

/-- Raw RSS mean `P_{oi} - η_i * 10 * log₁₀ ‖h - s_i‖`. -/
noncomputable def rawRssMean {d s : ℕ} (P0 η : Fin s → ℝ)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (i : Fin s) : ℝ :=
  P0 i - η i * 10 * Real.logb 10 ‖h - sensorPos i‖

/-- Definitional equation for `rawRssMean`. -/
theorem rawRssMean_def {d s : ℕ} (P0 η : Fin s → ℝ)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (i : Fin s) :
    rawRssMean P0 η sensorPos h i = P0 i - η i * 10 * Real.logb 10 ‖h - sensorPos i‖ := by rfl

/-- Affine normalization `(z - P₀) / η` of an RSS measurement. -/
noncomputable def normalizeRss (P0 η z : ℝ) : ℝ :=
  (z - P0) / η

/-- Definitional equation for `normalizeRss`. -/
theorem normalizeRss_def (P0 η z : ℝ) :
    normalizeRss P0 η z = (z - P0) / η := by rfl

/-- Normalized noise standard deviation `σ / η`. -/
noncomputable def normalizedNoiseStd (σ η : ℝ) : ℝ :=
  σ / η

/-- Definitional equation for `normalizedNoiseStd`. -/
theorem normalizedNoiseStd_def (σ η : ℝ) :
    normalizedNoiseStd σ η = σ / η := by rfl

/-- A raw RSS measurement `z = rawRssMean P0 η sensorPos h i + eps` with `0 < η i` and
`eps ~ N(0, σ_i^2)` normalizes to `N(logDistMean sensorPos h i, (σ_i / η_i)^2)`. -/
theorem hasLaw_normalizedMeasurement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (P0 η σ : Fin s → ℝ) (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (i : Fin s) (z eps : Ω → ℝ)
    (hz : ∀ ω, z ω = rawRssMean P0 η sensorPos h i + eps ω)
    (hη : 0 < η i)
    (heps : HasLaw eps (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) P) :
    HasLaw (fun ω => normalizeRss (P0 i) (η i) (z ω))
      (gaussianReal (logDistMean sensorPos h i)
        ⟨normalizedNoiseStd (σ i) (η i) ^ 2, sq_nonneg _⟩) P := by
  have hη_ne : η i ≠ 0 := hη.ne'
  have hfun : (fun ω => normalizeRss (P0 i) (η i) (z ω)) =
      (fun x => logDistMean sensorPos h i + (η i)⁻¹ * x) ∘ eps := by
    ext ω
    simp only [Function.comp_apply, hz ω, normalizeRss_def, rawRssMean_def, logDistMean_def]
    field_simp
    ring
  rw [hfun]
  have hvar : (⟨normalizedNoiseStd (σ i) (η i) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      NNReal.mk ((η i)⁻¹ ^ 2) (sq_nonneg _) * NNReal.mk (σ i ^ 2) (sq_nonneg _) := by
    ext
    simp [normalizedNoiseStd_def, div_eq_mul_inv, mul_pow, mul_comm]
  have hmap_eq :
      (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩).map
          (fun x => logDistMean sensorPos h i + (η i)⁻¹ * x) =
        gaussianReal (logDistMean sensorPos h i)
          ⟨normalizedNoiseStd (σ i) (η i) ^ 2, sq_nonneg _⟩ := by
    refine (TauCeti.Probability.gaussianReal_map_const_add_const_mul
      0 (NNReal.mk (σ i ^ 2) (sq_nonneg _)) (logDistMean sensorPos h i) (η i)⁻¹).trans ?_
    simp [hvar]
  rw [← hmap_eq]
  exact (hasLaw_map (by fun_prop)).comp heps

/-- Independent sensor noises induce independent normalized RSS measurements. -/
theorem iIndepFun_normalizedMeasurements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (P0 η : Fin s → ℝ) (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (z eps : Fin s → Ω → ℝ)
    (hz : ∀ i ω, z i ω = rawRssMean P0 η sensorPos h i + eps i ω)
    (heps : iIndepFun eps P) :
    iIndepFun (fun i ω => normalizeRss (P0 i) (η i) (z i ω)) P := by
  have hcomp : (fun i ω => normalizeRss (P0 i) (η i) (z i ω)) =
      fun i => (fun x => normalizeRss (P0 i) (η i) (rawRssMean P0 η sensorPos h i + x)) ∘
        eps i := by
    ext i ω
    simp [hz i ω]
  rw [hcomp]
  exact heps.comp _ (fun i => by simp only [normalizeRss_def]; fun_prop)

end PathLossModel

/-! ### Difference Vector, Covariance Matrix, and Error Probability Formula -/

section DifferenceGaussian

/-- Pairwise difference matrix `A_K` indexed by `K × K^c` and `Fin s`, with row `(i, j)` given by
`e_iᵀ - e_jᵀ`. -/
def diffPairMatrix {s : ℕ} (K : Finset (Fin s)) :
    Matrix (↥K × ↥(Finset.univ \ K)) (Fin s) ℝ :=
  Matrix.of fun idx k => (if k = idx.1.1 then 1 else 0) - (if k = idx.2.1 then 1 else 0)

/-- Definitional equation for `diffPairMatrix`. -/
theorem diffPairMatrix_def {s : ℕ} (K : Finset (Fin s)) :
    diffPairMatrix K =
      Matrix.of fun idx k => (if k = idx.1.1 then 1 else 0) - (if k = idx.2.1 then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `diffPairMatrix`. -/
@[simp]
theorem diffPairMatrix_apply {s : ℕ} (K : Finset (Fin s))
    (idx : ↥K × ↥(Finset.univ \ K)) (k : Fin s) :
    diffPairMatrix K idx k =
      (if k = idx.1.1 then 1 else 0) - (if k = idx.2.1 then 1 else 0) := by rfl

/-- Mean vector `m_K(h) = [μ_i(h) - μ_j(h)]_{(i, j) ∈ K × K^c}` of the pairwise difference
vector. -/
noncomputable def diffPairMean {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (K : Finset (Fin s)) (h : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (↥K × ↥(Finset.univ \ K)) :=
  WithLp.toLp 2 fun idx => logDistMean sensorPos h idx.1.1 - logDistMean sensorPos h idx.2.1

/-- Definitional equation for `diffPairMean`. -/
theorem diffPairMean_def {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (K : Finset (Fin s)) (h : EuclideanSpace ℝ (Fin d)) :
    diffPairMean sensorPos K h =
      WithLp.toLp 2 fun idx =>
        logDistMean sensorPos h idx.1.1 - logDistMean sensorPos h idx.2.1 := by rfl

/-- Coordinatewise evaluation of `diffPairMean`. -/
@[simp]
theorem diffPairMean_apply {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (K : Finset (Fin s)) (h : EuclideanSpace ℝ (Fin d))
    (idx : ↥K × ↥(Finset.univ \ K)) :
    diffPairMean sensorPos K h idx =
      logDistMean sensorPos h idx.1.1 - logDistMean sensorPos h idx.2.1 := by rfl

/-- Covariance matrix `Σ_K` of the pairwise difference vector, with entry `((i, j), (i', j'))`
given by `σ̃_i² 1{i = i'} + σ̃_j² 1{j = j'} - σ̃_i² 1{i = j'} - σ̃_j² 1{j = i'}`. -/
def diffPairCov {s : ℕ} (σTilde : Fin s → ℝ) (K : Finset (Fin s)) :
    Matrix (↥K × ↥(Finset.univ \ K)) (↥K × ↥(Finset.univ \ K)) ℝ :=
  Matrix.of fun idx idx' =>
    (if idx.1.1 = idx'.1.1 then σTilde idx.1.1 ^ 2 else 0) +
      (if idx.2.1 = idx'.2.1 then σTilde idx.2.1 ^ 2 else 0) -
      (if idx.1.1 = idx'.2.1 then σTilde idx.1.1 ^ 2 else 0) -
      (if idx.2.1 = idx'.1.1 then σTilde idx.2.1 ^ 2 else 0)

/-- Definitional equation for `diffPairCov`. -/
theorem diffPairCov_def {s : ℕ} (σTilde : Fin s → ℝ) (K : Finset (Fin s)) :
    diffPairCov σTilde K =
      Matrix.of fun idx idx' =>
        (if idx.1.1 = idx'.1.1 then σTilde idx.1.1 ^ 2 else 0) +
          (if idx.2.1 = idx'.2.1 then σTilde idx.2.1 ^ 2 else 0) -
          (if idx.1.1 = idx'.2.1 then σTilde idx.1.1 ^ 2 else 0) -
          (if idx.2.1 = idx'.1.1 then σTilde idx.2.1 ^ 2 else 0) := by rfl

/-- Entrywise evaluation of `diffPairCov`. -/
@[simp]
theorem diffPairCov_apply {s : ℕ} (σTilde : Fin s → ℝ) (K : Finset (Fin s))
    (idx idx' : ↥K × ↥(Finset.univ \ K)) :
    diffPairCov σTilde K idx idx' =
      (if idx.1.1 = idx'.1.1 then σTilde idx.1.1 ^ 2 else 0) +
        (if idx.2.1 = idx'.2.1 then σTilde idx.2.1 ^ 2 else 0) -
        (if idx.1.1 = idx'.2.1 then σTilde idx.1.1 ^ 2 else 0) -
        (if idx.2.1 = idx'.1.1 then σTilde idx.2.1 ^ 2 else 0) := by rfl

/-- Matrix-vector multiplication by `diffPairMatrix K` gives pairwise coordinate differences. -/
@[simp]
theorem diffPairMatrix_mulVec_apply {s : ℕ} (K : Finset (Fin s))
    (v : Fin s → ℝ) (idx : ↥K × ↥(Finset.univ \ K)) :
    (diffPairMatrix K).mulVec v idx = v idx.1.1 - v idx.2.1 := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Applying `toEuclideanLin` of `diffPairMatrix K` computes pairwise coordinate differences. -/
@[simp]
theorem diffPairMatrix_toEuclideanLin_apply {s : ℕ} (K : Finset (Fin s))
    (x : EuclideanSpace ℝ (Fin s)) (idx : ↥K × ↥(Finset.univ \ K)) :
    (diffPairMatrix K).toEuclideanLin x idx = x idx.1.1 - x idx.2.1 := by
  rw [Matrix.toLpLin_apply]
  exact diffPairMatrix_mulVec_apply K x.ofLp idx

/-- Applying the difference matrix `A_K` to the log-distance mean vector `μ(h)` yields
`diffPairMean sensorPos K h`. -/
theorem diffPairMatrix_toEuclideanLin_logDistMean {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (K : Finset (Fin s))
    (h : EuclideanSpace ℝ (Fin d)) :
    (diffPairMatrix K).toEuclideanLin (WithLp.toLp 2 (logDistMean sensorPos h)) =
      diffPairMean sensorPos K h := by
  ext idx
  simp

/-- Lifting `(diffPairMatrix K).mulVec (logDistMean sensorPos h)` to `EuclideanSpace` yields
`diffPairMean sensorPos K h`. -/
@[simp]
theorem toLp_diffPairMatrix_mulVec_logDistMean {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (K : Finset (Fin s))
    (h : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 ((diffPairMatrix K).mulVec (logDistMean sensorPos h)) =
      diffPairMean sensorPos K h := by
  simpa [Matrix.toLpLin_apply] using
    diffPairMatrix_toEuclideanLin_logDistMean sensorPos K h

/-- Congruence identity `A_K * diag(σ̃²) * A_Kᵀ = Σ_K`. -/
theorem diffPairMatrix_mul_diag_mul_transpose {s : ℕ} (σTilde : Fin s → ℝ)
    (K : Finset (Fin s)) :
    diffPairMatrix K * Matrix.diagonal (fun k => σTilde k ^ 2) *
        (diffPairMatrix K).transpose =
      diffPairCov σTilde K := by
  ext idx idx'
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    diffPairMatrix_apply, diffPairCov_apply]
  have hsum : ∀ k : Fin s,
      (∑ j : Fin s,
        ((if j = idx.1.1 then (1 : ℝ) else 0) - (if j = idx.2.1 then 1 else 0)) *
          (if j = k then σTilde j ^ 2 else 0)) =
      ((if k = idx.1.1 then (1 : ℝ) else 0) - (if k = idx.2.1 then 1 else 0)) *
        σTilde k ^ 2 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _hju hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp_rw [hsum]
  have hexpand : ∀ k : Fin s,
      ((if k = idx.1.1 then (1 : ℝ) else 0) - (if k = idx.2.1 then 1 else 0)) *
        σTilde k ^ 2 *
        ((if k = idx'.1.1 then (1 : ℝ) else 0) - (if k = idx'.2.1 then 1 else 0)) =
      (if k = idx.1.1 then if k = idx'.1.1 then σTilde k ^ 2 else 0 else 0) +
        (if k = idx.2.1 then if k = idx'.2.1 then σTilde k ^ 2 else 0 else 0) -
        (if k = idx.1.1 then if k = idx'.2.1 then σTilde k ^ 2 else 0 else 0) -
        (if k = idx.2.1 then if k = idx'.1.1 then σTilde k ^ 2 else 0 else 0) := by
    intro k
    split_ifs <;> ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, reduceIte]

/-- The pairwise difference covariance matrix `Σ_K` is positive semidefinite. -/
theorem posSemidef_diffPairCov {s : ℕ} (σTilde : Fin s → ℝ) (K : Finset (Fin s)) :
    (diffPairCov σTilde K).PosSemidef := by
  have hdiag : (Matrix.diagonal (fun k => σTilde k ^ 2)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun k => sq_nonneg (σTilde k))
  have hmul :
      (diffPairMatrix K * Matrix.diagonal (fun k => σTilde k ^ 2) *
        (diffPairMatrix K).transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same (diffPairMatrix K)
  rwa [diffPairMatrix_mul_diag_mul_transpose σTilde K] at hmul

/-- When `0 < σ̃ k` for all `k`, every diagonal entry of `Σ_K` is strictly positive. -/
theorem diffPairCov_diag_pos {s : ℕ} {σTilde : Fin s → ℝ} (hσ : ∀ k, 0 < σTilde k)
    (K : Finset (Fin s)) (idx : ↥K × ↥(Finset.univ \ K)) :
    0 < diffPairCov σTilde K idx idx := by
  have hne : idx.1.1 ≠ idx.2.1 := fun heq =>
    (Finset.mem_sdiff.mp idx.2.2).2 (heq ▸ idx.1.2)
  simp only [diffPairCov_apply, reduceIte, hne, hne.symm, sub_zero]
  exact add_pos (sq_pos_of_pos (hσ idx.1.1)) (sq_pos_of_pos (hσ idx.2.1))

/-- Multivariate Gaussian orthant probability `P(U ≤ x)` for `U ~ N(m, S)`. -/
noncomputable def gaussianOrthantProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (multivariateGaussian m S).real {u | ∀ idx, u idx ≤ x idx}

/-- Definitional equation for `gaussianOrthantProb`. -/
theorem gaussianOrthantProb_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gaussianOrthantProb m S x =
      (multivariateGaussian m S).real {u | ∀ idx, u idx ≤ x idx} := by rfl

/-- Exact top-`p` error probability formula `P_e^{(p)}` under uniform prior over `H`. -/
noncomputable def topPErrorFormula {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (σTilde : Fin s → ℝ) (p : ℕ) : ℝ :=
  1 - (∑ h ∈ H,
    gaussianOrthantProb
      (-diffPairMean sensorPos (closestSensors sensorPos h p) h)
      (diffPairCov σTilde (closestSensors sensorPos h p))
      0) / (H.card : ℝ)

/-- Definitional equation for `topPErrorFormula`. -/
theorem topPErrorFormula_def {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (σTilde : Fin s → ℝ) (p : ℕ) :
    topPErrorFormula sensorPos H σTilde p =
      1 - (∑ h ∈ H,
        gaussianOrthantProb
          (-diffPairMean sensorPos (closestSensors sensorPos h p) h)
          (diffPairCov σTilde (closestSensors sensorPos h p))
          0) / (H.card : ℝ) := by rfl

end DifferenceGaussian

/-! ### Uniform Prior Conditioning and Gaussian Joint Law Helpers -/

section UniformConditioning

/-- The uniform measure on a nonempty finite set is a probability measure. -/
theorem isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    {H : Finset α} (hH : H.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset H) := by
  refine ⟨?_⟩
  simp [Measure.uniformOfFinset, _root_.sum_apply, Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv_cancel, hH.card_ne_zero]

/-- A random variable distributed uniformly on a nonempty finite set makes the ambient space a
probability space. -/
theorem isProbabilityMeasure_of_hasLaw_uniformOfFinset {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {ℓ : Ω → α} {H : Finset α}
    (hH : H.Nonempty) (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) :
    IsProbabilityMeasure P :=
  have := isProbabilityMeasure_uniformOfFinset hH
  hℓ.isProbabilityMeasure

/-- Under a uniform law on `H`, the fiber `{ω | ℓ ω = h}` for `h ∈ H` has measure `(H.card)⁻¹`. -/
theorem cond_uniformOfFinset_apply_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {ℓ : Ω → α}
    {H : Finset α} (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} (hh : h ∈ H) :
    P (ℓ ⁻¹' {h}) = (H.card : ℝ≥0∞)⁻¹ := by
  have hmeas : P (ℓ ⁻¹' {h}) = (Measure.uniformOfFinset H) {h} := by
    simpa [Set.preimage] using hℓ.measure_eq (p := fun x => x = h) (measurableSet_singleton h)
  rw [hmeas, Measure.uniformOfFinset_apply_singleton_of_mem hh]

/-- Under a uniform law on `H`, each fiber `ℓ ⁻¹' {h}` with `h ∈ H` has nonzero measure. -/
theorem cond_uniformOfFinset_ne_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {ℓ : Ω → α}
    {H : Finset α} (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} (hh : h ∈ H) :
    P (ℓ ⁻¹' {h}) ≠ 0 := by
  rw [cond_uniformOfFinset_apply_singleton hℓ hh]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Under a uniform law on `H`, each fiber `ℓ ⁻¹' {h}` with `h ∈ H` has finite measure. -/
theorem cond_uniformOfFinset_ne_top {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {ℓ : Ω → α}
    {H : Finset α} (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} (hh : h ∈ H) :
    P (ℓ ⁻¹' {h}) ≠ ⊤ := by
  rw [cond_uniformOfFinset_apply_singleton hℓ hh]
  exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero ⟨h, hh⟩))

/-- Conditioning on a fiber `ℓ ⁻¹' {h}` for `h ∈ H` produces a probability measure. -/
theorem isProbabilityMeasure_cond_uniformOfFinset {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {ℓ : Ω → α}
    {H : Finset α} (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} (hh : h ∈ H) :
    IsProbabilityMeasure (P[|ℓ ⁻¹' {h}]) :=
  cond_isProbabilityMeasure_of_finite
    (cond_uniformOfFinset_ne_zero hℓ hh) (cond_uniformOfFinset_ne_top hℓ hh)

/-- Conditioned on `ℓ ⁻¹' {h}`, the random variable `ℓ` equals `h` almost everywhere. -/
theorem ae_eq_of_cond_uniformOfFinset {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {ℓ : Ω → α}
    {H : Finset α} (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} :
    ∀ᵐ ω ∂(P[|ℓ ⁻¹' {h}]), ℓ ω = h := by
  let ℓ' : Ω → α := hℓ.aemeasurable.mk ℓ
  have hℓ_ae : ℓ =ᵐ[P] ℓ' := hℓ.aemeasurable.ae_eq_mk
  have hcond_eq : P[|ℓ ⁻¹' {h}] = P[|ℓ' ⁻¹' {h}] := by
    refine cond_congr_ae ?_
    filter_upwards [hℓ_ae] with ω hω
    change (ℓ ω = h) ↔ (ℓ' ω = h)
    rw [hω]
  have hmem : ∀ᵐ ω ∂(P[|ℓ ⁻¹' {h}]), ℓ' ω = h :=
    hcond_eq ▸ ae_cond_mem (hℓ.aemeasurable.measurable_mk (measurableSet_singleton h))
  filter_upwards [hmem, hℓ_ae.filter_mono cond_absolutelyContinuous.ae_le] with ω hω₁ hω₂
  exact hω₂.trans hω₁

/-- Law of total probability for a uniform discrete prior `ℓ ~ uniformOfFinset H`. -/
theorem probReal_eq_avg_cond_uniformOfFinset {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {ℓ : Ω → α}
    {H : Finset α} (hH : H.Nonempty) (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    {E : Set Ω} (hE : NullMeasurableSet E P) :
    P.real E = (∑ h ∈ H, (P[|ℓ ⁻¹' {h}]).real E) / (H.card : ℝ) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformOfFinset hH hℓ
  let ℓ' : Ω → α := hℓ.aemeasurable.mk ℓ
  have hℓ'_meas : Measurable ℓ' := hℓ.aemeasurable.measurable_mk
  have hℓ_ae : ℓ =ᵐ[P] ℓ' := hℓ.aemeasurable.ae_eq_mk
  have hℓ' : HasLaw ℓ' (Measure.uniformOfFinset H) P := hℓ.congr hℓ_ae.symm
  obtain ⟨E', -, hE'_meas, hE'_ae⟩ := hE.exists_measurable_subset_ae_eq
  have hcond_eq : ∀ h : α, P[|ℓ ⁻¹' {h}] = P[|ℓ' ⁻¹' {h}] := fun h => by
    refine cond_congr_ae ?_
    filter_upwards [hℓ_ae] with ω hω
    change (ℓ ω = h) ↔ (ℓ' ω = h)
    rw [hω]
  have hE_real : P.real E = P.real E' := by
    simp only [measureReal_def, measure_congr hE'_ae]
  have hE_cond_real : ∀ h : α, (P[|ℓ ⁻¹' {h}]).real E = (P[|ℓ' ⁻¹' {h}]).real E' := fun h => by
    rw [hcond_eq h]
    exact measureReal_congr (hE'_ae.symm.filter_mono cond_absolutelyContinuous.ae_le)
  have hsupp : P (ℓ' ⁻¹' (H : Set α)) = 1 := by
    rw [← Measure.map_apply hℓ'_meas H.measurableSet, hℓ'.map_eq, Measure.uniformOfFinset,
      _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun a ha => by
      rw [Measure.dirac_apply' a H.measurableSet, Set.indicator_of_mem ha, Pi.one_apply, mul_one]]
    simp [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel, hH.card_ne_zero]
  have hcompl_zero : P (ℓ' ⁻¹' (H : Set α))ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (hℓ'_meas H.measurableSet), hsupp, tsub_self]
  have hE'_split : P E' = P (E' ∩ ℓ' ⁻¹' (H : Set α)) := by
    have hdiff : P (E' \ ℓ' ⁻¹' (H : Set α)) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl E' (ℓ' ⁻¹' (H : Set α))) hcompl_zero
    rw [← measure_inter_add_sdiff E' (hℓ'_meas H.measurableSet), hdiff, add_zero]
  have hbiUnion : E' ∩ ℓ' ⁻¹' (H : Set α) = ⋃ h ∈ H, (ℓ' ⁻¹' {h} ∩ E') := by
    ext ω; simp [Set.mem_inter_iff, Set.mem_iUnion, and_comm]
  have hdisj : Set.PairwiseDisjoint (H : Set α) (fun h => ℓ' ⁻¹' {h} ∩ E') := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωa hωb
    exact hab (hωa.1.symm.trans hωb.1)
  have hsum_enn : P E' = ∑ h ∈ H, P (ℓ' ⁻¹' {h} ∩ E') := by
    rw [hE'_split, hbiUnion, measure_biUnion_finset hdisj
      (fun h _ => (hℓ'_meas (measurableSet_singleton h)).inter hE'_meas)]
  have hsum_real : P.real E' = ∑ h ∈ H, (P[|ℓ' ⁻¹' {h}]).real E' * (H.card : ℝ)⁻¹ := by
    rw [measureReal_def, hsum_enn, ENNReal.toReal_sum (fun _ _ => measure_ne_top P _)]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← cond_mul_eq_inter (hℓ'_meas (measurableSet_singleton h)) E' P,
      cond_uniformOfFinset_apply_singleton hℓ' hh, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, measureReal_def]
  rw [hE_real, hsum_real, ← Finset.sum_mul, div_eq_mul_inv]
  congr 1
  exact Finset.sum_congr rfl fun h _ => (hE_cond_real h).symm

private lemma cond_preimage_eq_of_indepFun {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace γ]
    {P : Measure Ω} {ℓ : Ω → α} {Y : Ω → γ} {H : Finset α}
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} (hh : h ∈ H)
    (hindep : IndepFun ℓ Y P) {T : Set γ} (hT : MeasurableSet T) :
    P[|ℓ ⁻¹' {h}] (Y ⁻¹' T) = P (Y ⁻¹' T) := by
  let ℓ' := hℓ.aemeasurable.mk ℓ
  have hℓ_ae : ℓ =ᵐ[P] ℓ' := hℓ.aemeasurable.ae_eq_mk
  have hℓ' : HasLaw ℓ' (Measure.uniformOfFinset H) P := hℓ.congr hℓ_ae.symm
  have hindep' : IndepFun ℓ' Y P := hindep.congr hℓ_ae .rfl
  have hcond_eq : P[|ℓ ⁻¹' {h}] = P[|ℓ' ⁻¹' {h}] := by
    refine cond_congr_ae ?_
    filter_upwards [hℓ_ae] with ω hω
    change (ℓ ω = h) ↔ (ℓ' ω = h)
    rw [hω]
  rw [hcond_eq, cond_apply (hℓ.aemeasurable.measurable_mk (measurableSet_singleton h)),
    hindep'.measure_inter_preimage_eq_mul {h} T (measurableSet_singleton h) hT, ← mul_assoc,
    ENNReal.inv_mul_cancel (cond_uniformOfFinset_ne_zero hℓ' hh)
      (cond_uniformOfFinset_ne_top hℓ' hh),
    one_mul]

/-- Conditioning on a positive-probability fiber `ℓ ⁻¹' {h}` preserves the law of any random
variable `X` independent of `ℓ`. -/
theorem hasLaw_cond_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] {P : Measure Ω} {ℓ : Ω → α}
    {X : Ω → β} {H : Finset α} {μ : Measure β}
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} (hh : h ∈ H)
    (hX : HasLaw X μ P) (hindep : IndepFun ℓ X P) :
    HasLaw X μ (P[|ℓ ⁻¹' {h}]) := by
  refine ⟨hX.aemeasurable.mono_ac cond_absolutelyContinuous, ?_⟩
  ext t ht
  rw [Measure.map_apply_of_aemeasurable (hX.aemeasurable.mono_ac cond_absolutelyContinuous) ht,
    cond_preimage_eq_of_indepFun hℓ hh hindep ht,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable ht, hX.map_eq]

/-- Conditioning on a fiber `ℓ ⁻¹' {h}` preserves mutual independence of a family `X` jointly
independent of `ℓ`. -/
theorem iIndepFun_cond_of_indepFun {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {ℓ : Ω → α} {X : ∀ i, Ω → β i} {H : Finset α}
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) {h : α} (hh : h ∈ H)
    (hindep : IndepFun ℓ (fun ω i => X i ω) P) (hX : iIndepFun X P) :
    iIndepFun X (P[|ℓ ⁻¹' {h}]) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let T : Set (∀ i, β i) := ⋂ i ∈ S, (fun y : ∀ j, β j => y i) ⁻¹' sets i
  have hT_meas : MeasurableSet T :=
    MeasurableSet.biInter S.countable_toSet fun i hi => (measurable_pi_apply i) (hsets i hi)
  have h_lhs : P[|ℓ ⁻¹' {h}] (⋂ i ∈ S, X i ⁻¹' sets i) = P (⋂ i ∈ S, X i ⁻¹' sets i) := by
    have hpre : (fun ω i => X i ω) ⁻¹' T = ⋂ i ∈ S, X i ⁻¹' sets i := by ext ω; simp [T]
    rw [← hpre, cond_preimage_eq_of_indepFun hℓ hh hindep hT_meas]
  have h_rhs : ∀ i ∈ S, P[|ℓ ⁻¹' {h}] (X i ⁻¹' sets i) = P (X i ⁻¹' sets i) := by
    intro i hi
    have hpre : (fun ω j => X j ω) ⁻¹' ((fun y : ∀ j, β j => y i) ⁻¹' sets i) =
        X i ⁻¹' sets i := rfl
    rw [← hpre, cond_preimage_eq_of_indepFun hℓ hh hindep ((measurable_pi_apply i) (hsets i hi))]
  rw [h_lhs, Finset.prod_congr rfl h_rhs]
  exact hX.measure_inter_preimage_eq_mul S hsets

/-- Conditional on `ℓ = h`, each normalized RSS measurement has law
`N(logDistMean sensorPos h i, (σ_i / η_i)^2)`. -/
theorem hasLaw_normalizedMeasurement_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (P0 η σ : Fin s → ℝ) (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (ℓ : Ω → EuclideanSpace ℝ (Fin d))
    (z eps : Fin s → Ω → ℝ) (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H)
    (hz : ∀ i ω, z i ω = rawRssMean P0 η sensorPos (ℓ ω) i + eps i ω)
    (hη : ∀ i, 0 < η i)
    (heps : ∀ i, HasLaw (eps i) (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) P)
    (hindep : IndepFun ℓ (fun ω i => eps i ω) P) :
    ∀ i, HasLaw (fun ω => normalizeRss (P0 i) (η i) (z i ω))
      (gaussianReal (logDistMean sensorPos h i)
        ⟨normalizedNoiseStd (σ i) (η i) ^ 2, sq_nonneg _⟩) (P[|ℓ ⁻¹' {h}]) := by
  intro i
  have heps_i_cond : HasLaw (eps i) (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) (P[|ℓ ⁻¹' {h}]) :=
    hasLaw_cond_of_indepFun hℓ hh (heps i) (hindep.comp measurable_id (measurable_pi_apply i))
  have hraw := hasLaw_normalizedMeasurement P0 η σ sensorPos h i
    (fun ω => rawRssMean P0 η sensorPos h i + eps i ω) (eps i) (fun _ => rfl) (hη i)
    heps_i_cond
  refine hraw.congr ?_
  filter_upwards [ae_eq_of_cond_uniformOfFinset hℓ] with ω hω
  simp [hz i ω, hω]

/-- Conditional on `ℓ = h`, the normalized RSS measurements are mutually independent. -/
theorem iIndepFun_normalizedMeasurements_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (P0 η : Fin s → ℝ) (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (ℓ : Ω → EuclideanSpace ℝ (Fin d))
    (z eps : Fin s → Ω → ℝ) (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H)
    (hz : ∀ i ω, z i ω = rawRssMean P0 η sensorPos (ℓ ω) i + eps i ω)
    (hindep : IndepFun ℓ (fun ω i => eps i ω) P)
    (heps_indep : iIndepFun eps P) :
    iIndepFun (fun i ω => normalizeRss (P0 i) (η i) (z i ω)) (P[|ℓ ⁻¹' {h}]) := by
  have heps_cond : iIndepFun eps (P[|ℓ ⁻¹' {h}]) :=
    iIndepFun_cond_of_indepFun hℓ hh hindep heps_indep
  have hraw := iIndepFun_normalizedMeasurements P0 η sensorPos h
    (fun i ω => rawRssMean P0 η sensorPos h i + eps i ω) eps (fun _ _ => rfl) heps_cond
  refine (iIndepFun_congr ?_).mp hraw
  intro i
  filter_upwards [ae_eq_of_cond_uniformOfFinset hℓ] with ω hω
  simp [hz i ω, hω]

/-- An independent family of real Gaussian random variables `Z_i ~ N(μ_i, σ_i^2)` lifts via
`WithLp.toLp 2` to the multivariate Gaussian `N(μ, diag(σ²))` on `EuclideanSpace ℝ (Fin s)`. -/
theorem hasLaw_toLp_of_iIndepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ} {Z : Fin s → Ω → ℝ} {μ σ : Fin s → ℝ}
    (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩) Q) :
    HasLaw (fun ω => WithLp.toLp 2 (fun i => Z i ω))
      (multivariateGaussian (WithLp.toLp 2 μ) (Matrix.diagonal fun i => σ i ^ 2)) Q := by
  have hpi : HasLaw (fun ω i => Z i ω)
      (Measure.pi fun i => gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩) Q :=
    hZ_indep.hasLaw_pi hZ_law
  have hcomp : HasLaw (fun ω => WithLp.toLp 2 (fun i => Z i ω))
      ((Measure.pi fun i => gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩).map (WithLp.toLp 2))
      Q :=
    (hasLaw_map (WithLp.measurable_toLp 2 (Fin s → ℝ)).aemeasurable).comp hpi
  have h_each : ∀ i : Fin s,
      (gaussianReal 0 1).map (fun x => μ i + σ i * x) =
        gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩ := by
    intro i
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (μ i) (σ i),
      mul_zero, add_zero, mul_one]
    rfl
  have h_pi_map :
      (Measure.pi fun i => gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩) =
        (Measure.pi fun _ : Fin s => gaussianReal 0 1).map (fun x i => μ i + σ i * x i) := by
    have hm : ∀ i : Fin s, AEMeasurable (fun x => μ i + σ i * x) (gaussianReal 0 1) :=
      fun i => (by fun_prop : Measurable (fun x => μ i + σ i * x)).aemeasurable
    rw [Measure.pi_map_pi hm]
    congr 1
    funext i
    exact (h_each i).symm
  have h_aff_map : (WithLp.toLp 2) ∘ (fun x : Fin s → ℝ => fun i => μ i + σ i * x i) =
      (fun y : EuclideanSpace ℝ (Fin s) =>
        (Matrix.diagonal σ).toEuclideanLin y + WithLp.toLp 2 μ) ∘ (WithLp.toLp 2) := by
    ext x i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, add_comm]
  have h_mv :
      ((Measure.pi fun i => gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩).map (WithLp.toLp 2)) =
        multivariateGaussian (WithLp.toLp 2 μ) (Matrix.diagonal fun i => σ i ^ 2) := by
    rw [h_pi_map, Measure.map_map (WithLp.measurable_toLp 2 (Fin s → ℝ)) (by fun_prop),
      h_aff_map, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 (Fin s → ℝ)),
      map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
        (Matrix.diagonal σ) (WithLp.toLp 2 μ)]
    simp [Matrix.diagonal_mul_diagonal, sq]
  rwa [h_mv] at hcomp

/-- Independent continuous Gaussian random variables take pairwise distinct values almost
surely. -/
theorem ae_injective_of_iIndepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ} {Z : Fin s → Ω → ℝ} {μ σ : Fin s → ℝ}
    (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩) Q)
    (hσ : ∀ i, 0 < σ i) :
    ∀ᵐ ω ∂Q, Function.Injective (fun i => Z i ω) := by
  have : IsProbabilityMeasure Q := hZ_indep.isProbabilityMeasure
  have hpair : ∀ i j : Fin s, i ≠ j → ∀ᵐ ω ∂Q, Z i ω ≠ Z j ω := by
    intro i j hij
    rw [ae_iff]
    let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
    have hΔ : MeasurableSet Δ := (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hpre : {ω | ¬ Z i ω ≠ Z j ω} = (fun ω => (Z i ω, Z j ω)) ⁻¹' Δ := by
      ext ω; simp [Δ]
    have hmap : Q.map (fun ω => (Z i ω, Z j ω)) =
        (gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg _⟩).prod
          (gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg _⟩) := by
      rw [(hZ_indep.indepFun hij).map_prod_eq_prod_map_map
          (hZ_law i).aemeasurable (hZ_law j).aemeasurable,
        (hZ_law i).map_eq, (hZ_law j).map_eq]
    have hvar_j : (⟨σ j ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by simp [(hσ j).ne']
    have : IsProbabilityMeasure (gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg _⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    have : NullSingletonClass (gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg _⟩) :=
      nullSingletonClass_gaussianReal hvar_j
    rw [hpre, ← Measure.map_apply_of_aemeasurable
        ((hZ_law i).aemeasurable.prodMk (hZ_law j).aemeasurable) hΔ, hmap,
      Measure.prod_apply (ν := gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg _⟩) hΔ]
    have hsec : ∀ x : ℝ, gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg _⟩ (Prod.mk x ⁻¹' Δ) = 0 := by
      intro x
      have hx : Prod.mk x ⁻¹' Δ = {x} := by ext y; simp [Δ, eq_comm]
      rw [hx, measure_singleton]
    simp [hsec]
  have hall : ∀ᵐ ω ∂Q, ∀ i j : Fin s, i ≠ j → Z i ω ≠ Z j ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => hpair i j hij
  filter_upwards [hall] with ω hω
  intro i j hij
  by_contra hne
  exact hω i j hne hij

end UniformConditioning

/-! ### Non-degenerate Witness for the Path-Loss Localization Model -/

section Witness

/-- Joint satisfiability of the path-loss localization model assumptions on a concrete product
space `EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)` with `3` sensors in `ℝ²` and a `2`-point grid
`H`. -/
theorem exists_pathLoss_model_nondegenerate :
    ∃ (sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (H : Finset (EuclideanSpace ℝ (Fin 2)))
      (P : Measure (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)))
      (P0 η σ : Fin 3 → ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (eps z : Fin 3 → EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      H.Nonempty ∧
      DistinctSensorDistances sensorPos H ∧
      (∀ h ∈ H, ∀ i, 0 < ‖h - sensorPos i‖) ∧
      (∀ i, 0 < η i) ∧
      (∀ i, 0 < σ i) ∧
      HasLaw ℓ (Measure.uniformOfFinset H) P ∧
      (∀ i, HasLaw (eps i) (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) P) ∧
      iIndepFun eps P ∧
      IndepFun ℓ (fun ω i => eps i ω) P ∧
      (∀ i ω, z i ω = rawRssMean P0 η sensorPos (ℓ ω) i + eps i ω) := by
  obtain ⟨sensorPos, H, hH, hdist, hpos⟩ := exists_distinctSensorDistances
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.uniformOfFinset H
  let ν : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 => gaussianReal 0 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset hH
  let P : Measure (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)) := μ.prod ν
  let P0 : Fin 3 → ℝ := fun _ => 0
  let η : Fin 3 → ℝ := fun _ => 1
  let σ : Fin 3 → ℝ := fun _ => 1
  let ℓ : EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) := Prod.fst
  let eps : Fin 3 → EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → ℝ := fun i ω => ω.2 i
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → ℝ :=
    fun i ω => rawRssMean P0 η sensorPos (ℓ ω) i + eps i ω
  have hℓ : HasLaw ℓ μ P := measurePreserving_fst.hasLaw
  have hσ1 : ∀ i : Fin 3, (⟨σ i ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := fun i => by ext; simp [σ]
  have heps : ∀ i : Fin 3, HasLaw (eps i) (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) P := by
    intro i
    have h1 : HasLaw (fun x : Fin 3 → ℝ => x i) (gaussianReal 0 1) ν :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i).hasLaw
    have h2 : HasLaw (eps i) (gaussianReal 0 1) P := h1.comp measurePreserving_snd.hasLaw
    rwa [hσ1 i]
  have heps_indep : iIndepFun eps P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (heps i).aemeasurable)]
    have hmap_snd : P.map (fun ω i => eps i ω) = ν := measurePreserving_snd.map_eq
    have hpi : (Measure.pi fun i => P.map (eps i)) = ν :=
      congrArg Measure.pi (funext fun i => by rw [(heps i).map_eq, hσ1 i]; rfl)
    exact hmap_snd.trans hpi.symm
  have hindep : IndepFun ℓ (fun ω i => eps i ω) P :=
    indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id
  exact ⟨sensorPos, H, P, P0, η, σ, ℓ, eps, z, inferInstance, hH, hdist, hpos,
    fun _ => one_pos, fun _ => one_pos, hℓ, heps, heps_indep, hindep, fun _ _ => rfl⟩

end Witness

end Papers.arxiv_2604_07020
