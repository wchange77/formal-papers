module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shidong Zhang, Zhengchun Zhou, Guolong Cui,
   Xiaohu Tang, Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival
   Estimation", arXiv:2208.05263 (v1), https://arxiv.org/abs/2208.05263. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05263.Weights
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic

/-!
# Difference Co-array Signal Model, Mutual Coupling, and DOA RMSE

This module formalizes the Section II physical and difference co-array narrowband signal models,
the `B`-band mutual coupling matrix and inverse-lag coupling profile model, the Frobenius-norm
coupling leakage metric (Definition 1), and the Section IV simulation coupling profile and DOA
root-mean-square error (RMSE) metric from Shidong Zhang, Zhengchun Zhou, Guolong Cui, Xiaohu Tang,
and Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival Estimation"
(`arXiv:2208.05263v1`).

## Main declarations

- `Papers.arxiv_2208_05263.normalizedDOA`, `Papers.arxiv_2208_05263.steeringVec`,
  `Papers.arxiv_2208_05263.manifoldMatrix`, `Papers.arxiv_2208_05263.receivedSignal`,
  `Papers.arxiv_2208_05263.covarianceMatrix`: physical DOA signal and covariance model.
- `Papers.arxiv_2208_05263.coarraySteeringVec`, `Papers.arxiv_2208_05263.coarrayManifoldMatrix`,
  `Papers.arxiv_2208_05263.coarrayDeltaZero`, `Papers.arxiv_2208_05263.coarrayAutocorrVec`:
  difference co-array autocorrelation signal model and lag-redundancy averaging identities.
- `Papers.arxiv_2208_05263.coupledReceivedSignal`, `Papers.arxiv_2208_05263.couplingMatrix`,
  `Papers.arxiv_2208_05263.IsCouplingProfile`,
  `Papers.arxiv_2208_05263.standardCouplingProfile`,
  `Papers.arxiv_2208_05263.simCouplingProfile`: mutual coupling model and coefficient profiles.
- `Papers.arxiv_2208_05263.offDiagMatrix`, `Papers.arxiv_2208_05263.couplingLeakage`,
  `Papers.arxiv_2208_05263.doaRMSE`: Frobenius-norm coupling leakage and DOA estimation RMSE.

## Source correspondence

- Section II-A, Eqs. (4)–(6) (`\label{receive signal}`, lines 504–525): `normalizedDOA`,
  `steeringVec`, `manifoldMatrix`,
  `receivedSignal`, `covarianceMatrix`, `covarianceMatrix_eq_sum_outer`, `coarraySteeringVec`,
  `coarrayManifoldMatrix`, `coarrayDeltaZero`, `coarrayAutocorrVec`,
  `covarianceMatrix_eq_coarrayAutocorrVec`, `sum_covarianceMatrix_eq_weight_mul_coarrayAutocorrVec`.
- Section II-B, Eqs. (7)–(10) and Definition 1 (`\label{mutual received vector}`, lines 528–562):
  `coupledReceivedSignal`, `couplingMatrix`, `IsCouplingProfile`, `standardCouplingProfile`,
  `offDiagMatrix`, `couplingLeakage`, `frobenius_norm_sq_offDiag_couplingMatrix_eq`,
  `couplingLeakage_couplingMatrix_eq`, `couplingLeakage_couplingMatrix_lt_one`,
  `couplingLeakage_couplingMatrix_strictMono_of_offDiag_lt`.
- Section IV, Eq. (46) (`\label{eq:ss21}`, lines 1149–1154): `simCouplingProfile`,
  `isCouplingProfile_simCouplingProfile`, `norm_sq_simCouplingProfile`, `doaRMSE`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_05263

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### Section II-A: Difference Co-array Narrowband Signal Model -/

/-- Normalized direction of arrival `\bar{\theta} = \sin(\theta) / 2` for incidence angle `θ`. -/
noncomputable def normalizedDOA (θ : ℝ) : ℝ := Real.sin θ / 2

@[simp]
theorem normalizedDOA_def (θ : ℝ) : normalizedDOA θ = Real.sin θ / 2 := by rfl

/-- Every normalized DOA `\bar{\theta} = \sin(\theta) / 2` lies in `[-1/2, 1/2]`. -/
theorem normalizedDOA_mem_Icc (θ : ℝ) : normalizedDOA θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
  rw [normalizedDOA_def, Set.mem_Icc]
  exact ⟨by linarith [Real.neg_one_le_sin θ], by linarith [Real.sin_le_one θ]⟩

/-- Physical array steering vector `\mathbf{a}(\bar{\theta}) \in \mathbb{C}^N` with `i`-th entry
`\exp(j 2 \pi s_i \bar{\theta})` for sensor positions `s : Fin N → ℤ`. -/
noncomputable def steeringVec {N : ℕ} (s : Fin N → ℤ) (θbar : ℝ) : Fin N → ℂ :=
  fun i ↦ Complex.exp (2 * Real.pi * (s i : ℝ) * θbar * Complex.I)

@[simp]
theorem steeringVec_apply {N : ℕ} (s : Fin N → ℤ) (θbar : ℝ) (i : Fin N) :
    steeringVec s θbar i = Complex.exp (2 * Real.pi * (s i : ℝ) * θbar * Complex.I) := by rfl

/-- Every entry of `steeringVec s θbar` has unit modulus. -/
theorem norm_steeringVec_apply {N : ℕ} (s : Fin N → ℤ) (θbar : ℝ) (i : Fin N) :
    ‖steeringVec s θbar i‖ = 1 := by
  rw [steeringVec_apply]
  exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (s i : ℝ) * θbar)

/-- Conjugate product `a_i(\bar{\theta}) \overline{a_j(\bar{\theta})}` equals the complex
exponential at integer lag `s_i - s_j`. -/
theorem steeringVec_mul_star_eq_exp_diff {N : ℕ} (s : Fin N → ℤ) (θbar : ℝ) (i j : Fin N) :
    steeringVec s θbar i * star (steeringVec s θbar j) =
      Complex.exp (2 * Real.pi * ((s i - s j : ℤ) : ℝ) * θbar * Complex.I) := by
  simp only [steeringVec_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_sub,
    Complex.ofReal_sub]
  ring

/-- The `N × K` physical array manifold matrix `\mathbf{A} = [\mathbf{a}(\bar{\theta}_1), \ldots,
\mathbf{a}(\bar{\theta}_K)]`. -/
noncomputable def manifoldMatrix {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ) :
    Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun i k ↦ steeringVec s (θbar k) i

@[simp]
theorem manifoldMatrix_apply {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (i : Fin N) (k : Fin K) :
    manifoldMatrix s θbar i k = steeringVec s (θbar k) i := by rfl

/-- Snapshot received signal vector `\mathbf{x}(t) = \mathbf{A}\mathbf{s}(t) + \mathbf{n}(t)` in
the uncoupled physical array model. -/
noncomputable def receivedSignal {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (sig : Fin K → ℂ) (noise : Fin N → ℂ) : Fin N → ℂ :=
  manifoldMatrix s θbar *ᵥ sig + noise

@[simp]
theorem receivedSignal_apply {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (sig : Fin K → ℂ) (noise : Fin N → ℂ) (i : Fin N) :
    receivedSignal s θbar sig noise i =
      ∑ k : Fin K, steeringVec s (θbar k) i * sig k + noise i := by
  simp [receivedSignal, Matrix.mulVec, dotProduct]

/-- Vector-sum expansion `\mathbf{A}\mathbf{s}(t) + \mathbf{n}(t) =
\sum_{k=1}^K s_k(t) \mathbf{a}(\bar{\theta}_k) + \mathbf{n}(t)` of the received signal. -/
theorem receivedSignal_eq_sum_smul {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (sig : Fin K → ℂ) (noise : Fin N → ℂ) :
    receivedSignal s θbar sig noise = ∑ k : Fin K, sig k • steeringVec s (θbar k) + noise := by
  ext i; simp [Finset.sum_apply, mul_comm]

/-- Snapshot outer-product expansion of `\mathbf{x}(t)\mathbf{x}^H(t)` into signal outer-product,
signal-noise cross-terms, and noise outer-product matrices. -/
theorem vecMulVec_receivedSignal_star {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (sig : Fin K → ℂ) (noise : Fin N → ℂ) :
    Matrix.vecMulVec (receivedSignal s θbar sig noise) (star (receivedSignal s θbar sig noise)) =
      manifoldMatrix s θbar * Matrix.vecMulVec sig (star sig) * (manifoldMatrix s θbar)ᴴ +
        manifoldMatrix s θbar * Matrix.vecMulVec sig (star noise) +
        Matrix.vecMulVec noise (star sig) * (manifoldMatrix s θbar)ᴴ +
        Matrix.vecMulVec noise (star noise) := by
  ext i j
  simp only [receivedSignal_apply, Pi.star_apply, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, manifoldMatrix_apply, map_add, map_sum, map_mul,
    Complex.star_def, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  ac_rfl

/-- Idealized narrowband covariance matrix
`\mathbf{R}_{\mathbf{x}\mathbf{x}} = \mathbf{A}\,\mathrm{diag}(\sigma_1^2, \ldots, \sigma_K^2)
\mathbf{A}^H + \sigma_n^2 \mathbf{I}_N` for uncorrelated sources with powers `σSq` and spatially
white noise of variance `σnSq`. -/
noncomputable def covarianceMatrix {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (σSq : Fin K → ℝ) (σnSq : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  manifoldMatrix s θbar * Matrix.diagonal (fun k ↦ (σSq k : ℂ)) *
    (manifoldMatrix s θbar).conjTranspose + (σnSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Rank-one outer-product decomposition `\mathbf{R}_{\mathbf{x}\mathbf{x}} =
\sum_{k=1}^K \sigma_k^2 \mathbf{a}(\bar{\theta}_k)\mathbf{a}^H(\bar{\theta}_k) +
\sigma_n^2 \mathbf{I}_N`. -/
theorem covarianceMatrix_eq_sum_outer {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (σSq : Fin K → ℝ) (σnSq : ℝ) :
    covarianceMatrix s θbar σSq σnSq =
      ∑ k : Fin K, (σSq k : ℂ) •
        Matrix.vecMulVec (steeringVec s (θbar k)) (star (steeringVec s (θbar k))) +
        (σnSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [covarianceMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, manifoldMatrix_apply]
  ring

/-- Entrywise expansion of `covarianceMatrix s θbar σSq σnSq`. -/
theorem covarianceMatrix_apply {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (σSq : Fin K → ℝ) (σnSq : ℝ) (i j : Fin N) :
    covarianceMatrix s θbar σSq σnSq i j =
      ∑ k : Fin K, (σSq k : ℂ) * (steeringVec s (θbar k) i * star (steeringVec s (θbar k) j)) +
        if i = j then (σnSq : ℂ) else 0 := by
  rw [covarianceMatrix_eq_sum_outer]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- The covariance matrix `covarianceMatrix s θbar σSq σnSq` is Hermitian for all real power
parameters `σSq` and `σnSq`. -/
theorem isHermitian_covarianceMatrix {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (σSq : Fin K → ℝ) (σnSq : ℝ) : (covarianceMatrix s θbar σSq σnSq).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, covarianceMatrix_apply, map_add, map_sum, map_mul,
    Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem posSemidef_signalTerm {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    {σSq : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σSq k) :
    (manifoldMatrix s θbar * Matrix.diagonal (fun k ↦ (σSq k : ℂ)) *
      (manifoldMatrix s θbar)ᴴ).PosSemidef :=
  (Matrix.PosSemidef.diagonal fun k ↦ Complex.zero_le_real.mpr (hσ k)).mul_mul_conjTranspose_same
    (manifoldMatrix s θbar)

/-- When source powers `σSq k` and noise variance `σnSq` are nonnegative, `covarianceMatrix` is
positive semidefinite. -/
theorem posSemidef_covarianceMatrix {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    {σSq : Fin K → ℝ} {σnSq : ℝ} (hσ : ∀ k, 0 ≤ σSq k) (hσn : 0 ≤ σnSq) :
    (covarianceMatrix s θbar σSq σnSq).PosSemidef :=
  (posSemidef_signalTerm s θbar hσ).add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσn))

/-- When source powers `σSq k` are nonnegative and noise variance `σnSq` is strictly positive,
`covarianceMatrix` is strictly positive definite. -/
theorem posDef_covarianceMatrix {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    {σSq : Fin K → ℝ} {σnSq : ℝ} (hσ : ∀ k, 0 ≤ σSq k) (hσn : 0 < σnSq) :
    (covarianceMatrix s θbar σSq σnSq).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_signalTerm s θbar hσ)
    (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hσn))

/-- Quadratic-form positivity `\mathbf{v}^H \mathbf{R}_{\mathbf{x}\mathbf{x}} \mathbf{v} > 0` for
every nonzero vector `v` when source powers are nonnegative and noise variance is positive. -/
theorem covarianceMatrix_quadratic_pos {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    {σSq : Fin K → ℝ} {σnSq : ℝ} (hσ : ∀ k, 0 ≤ σSq k) (hσn : 0 < σnSq)
    {v : Fin N → ℂ} (hv : v ≠ 0) :
    0 < star v ⬝ᵥ (covarianceMatrix s θbar σSq σnSq *ᵥ v) :=
  (posDef_covarianceMatrix s θbar hσ hσn).dotProduct_mulVec_pos hv

/-- Real-valued quadratic-form positivity
`0 < \mathrm{Re}(\mathbf{v}^H \mathbf{R}_{\mathbf{x}\mathbf{x}} \mathbf{v})` for every nonzero `v`
under nonnegative source powers and positive noise variance. -/
theorem covarianceMatrix_re_quadratic_pos {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    {σSq : Fin K → ℝ} {σnSq : ℝ} (hσ : ∀ k, 0 ≤ σSq k) (hσn : 0 < σnSq)
    {v : Fin N → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (covarianceMatrix s θbar σSq σnSq *ᵥ v)).re :=
  (Complex.pos_iff.mp (covarianceMatrix_quadratic_pos s θbar hσ hσn hv)).1

/-- Difference co-array steering vector `\mathbf{b}(\bar{\theta}) = [e^{j 2\pi d \bar{\theta}}]`
indexed by `d : diffCoarray S`. -/
noncomputable def coarraySteeringVec (S : Finset ℤ) (θbar : ℝ) : diffCoarray S → ℂ :=
  fun d ↦ Complex.exp (2 * Real.pi * (d.1 : ℝ) * θbar * Complex.I)

@[simp]
theorem coarraySteeringVec_apply (S : Finset ℤ) (θbar : ℝ) (d : diffCoarray S) :
    coarraySteeringVec S θbar d = Complex.exp (2 * Real.pi * (d.1 : ℝ) * θbar * Complex.I) := by
  rfl

/-- Difference co-array manifold matrix `\mathbf{B} = [\mathbf{b}(\bar{\theta}_1), \ldots,
\mathbf{b}(\bar{\theta}_K)]` indexed by `diffCoarray S × Fin K`. -/
noncomputable def coarrayManifoldMatrix {K : ℕ} (S : Finset ℤ) (θbar : Fin K → ℝ) :
    Matrix (diffCoarray S) (Fin K) ℂ :=
  Matrix.of fun d k ↦ coarraySteeringVec S (θbar k) d

@[simp]
theorem coarrayManifoldMatrix_apply {K : ℕ} (S : Finset ℤ) (θbar : Fin K → ℝ)
    (d : diffCoarray S) (k : Fin K) :
    coarrayManifoldMatrix S θbar d k = coarraySteeringVec S (θbar k) d := by rfl

/-- Kronecker-delta unit vector `\mathbf{e}_0` on `diffCoarray S` supported at lag `0`. -/
def coarrayDeltaZero (S : Finset ℤ) : diffCoarray S → ℂ := fun d ↦ if d.1 = 0 then 1 else 0

@[simp]
theorem coarrayDeltaZero_apply (S : Finset ℤ) (d : diffCoarray S) :
    coarrayDeltaZero S d = if d.1 = 0 then 1 else 0 := by rfl

/-- Difference co-array autocorrelation vector `\mathbf{z} = \mathbf{B}\mathbf{p} +
\sigma_n^2 \mathbf{e}_0` on `diffCoarray S`. -/
noncomputable def coarrayAutocorrVec {K : ℕ} (S : Finset ℤ) (θbar : Fin K → ℝ)
    (σSq : Fin K → ℝ) (σnSq : ℝ) : diffCoarray S → ℂ :=
  coarrayManifoldMatrix S θbar *ᵥ (fun k ↦ (σSq k : ℂ)) + (σnSq : ℂ) • coarrayDeltaZero S

/-- Sum-of-steerings form `\mathbf{z} = \sum_{k=1}^K \sigma_k^2 \mathbf{b}(\bar{\theta}_k) +
\sigma_n^2 \mathbf{e}_0` of the co-array autocorrelation vector. -/
theorem coarrayAutocorrVec_eq_sum {K : ℕ} (S : Finset ℤ) (θbar : Fin K → ℝ)
    (σSq : Fin K → ℝ) (σnSq : ℝ) :
    coarrayAutocorrVec S θbar σSq σnSq =
      ∑ k : Fin K, (σSq k : ℂ) • coarraySteeringVec S (θbar k) +
        (σnSq : ℂ) • coarrayDeltaZero S := by
  ext d; simp [coarrayAutocorrVec, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

@[simp]
theorem coarrayAutocorrVec_apply {K : ℕ} (S : Finset ℤ) (θbar : Fin K → ℝ)
    (σSq : Fin K → ℝ) (σnSq : ℝ) (d : diffCoarray S) :
    coarrayAutocorrVec S θbar σSq σnSq d =
      ∑ k : Fin K, (σSq k : ℂ) * coarraySteeringVec S (θbar k) d +
        if d.1 = 0 then (σnSq : ℂ) else 0 := by
  simp [coarrayAutocorrVec, Matrix.mulVec, dotProduct, mul_comm]

/-- Every pairwise sensor difference `s i - s j` belongs to
`diffCoarray (Finset.image s Finset.univ)`. -/
theorem sub_mem_diffCoarray_image {N : ℕ} (s : Fin N → ℤ) (i j : Fin N) :
    s i - s j ∈ diffCoarray (Finset.image s Finset.univ) :=
  sub_mem_diffCoarray (Finset.mem_image_of_mem s (Finset.mem_univ i))
    (Finset.mem_image_of_mem s (Finset.mem_univ j))

/-- For distinct sensor locations (`Function.Injective s`), entry `(i, j)` of `covarianceMatrix`
equals the difference co-array autocorrelation vector at lag `s i - s j`. -/
theorem covarianceMatrix_eq_coarrayAutocorrVec {N K : ℕ} {s : Fin N → ℤ}
    (hs : Function.Injective s) (θbar : Fin K → ℝ) (σSq : Fin K → ℝ) (σnSq : ℝ) (i j : Fin N) :
    covarianceMatrix s θbar σSq σnSq i j =
      coarrayAutocorrVec (Finset.image s Finset.univ) θbar σSq σnSq
        ⟨s i - s j, sub_mem_diffCoarray_image s i j⟩ := by
  rw [covarianceMatrix_apply, coarrayAutocorrVec_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [steeringVec_mul_star_eq_exp_diff, coarraySteeringVec_apply]
  · have hzero : s i - s j = 0 ↔ i = j := by rw [sub_eq_zero, hs.eq_iff]
    simp [hzero]

/-- For injective sensor positions `s : Fin N → ℤ`, the number of index pairs `(i, j)` realizing
lag `d` equals `weight (Finset.image s Finset.univ) d`. -/
theorem card_filter_sub_eq_weight {N : ℕ} {s : Fin N → ℤ} (hs : Function.Injective s) (d : ℤ) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = d)).card =
      weight (Finset.image s Finset.univ) d := by
  rw [weight_def]
  refine Finset.card_bij (fun p _ ↦ (s p.1, s p.2)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_image] at hp ⊢
    exact ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, hp⟩
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    exact Prod.ext (hs (Prod.mk.inj h).1) (hs (Prod.mk.inj h).2)
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    obtain ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, huv⟩ := hp
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩

/-- Co-array redundancy-summation theorem: summing `covarianceMatrix s θbar σSq σnSq p.1 p.2` over
all sensor-index pairs `p = (i, j)` with `s i - s j = d` yields `\omega(d) z_d`. -/
theorem sum_covarianceMatrix_eq_weight_mul_coarrayAutocorrVec {N K : ℕ} {s : Fin N → ℤ}
    (hs : Function.Injective s) (θbar : Fin K → ℝ) (σSq : Fin K → ℝ) (σnSq : ℝ)
    (d : diffCoarray (Finset.image s Finset.univ)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = d.1),
        covarianceMatrix s θbar σSq σnSq p.1 p.2 =
      (weight (Finset.image s Finset.univ) d.1 : ℂ) *
        coarrayAutocorrVec (Finset.image s Finset.univ) θbar σSq σnSq d := by
  have hconst : ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = d.1),
      covarianceMatrix s θbar σSq σnSq p.1 p.2 =
        coarrayAutocorrVec (Finset.image s Finset.univ) θbar σSq σnSq d := fun p hp ↦ by
    rw [covarianceMatrix_eq_coarrayAutocorrVec hs]
    exact congrArg _ (Subtype.ext (Finset.mem_filter.mp hp).2)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_filter_sub_eq_weight hs]

/-- Co-array redundancy-averaging identity: dividing the lag-`d` sum of covariance entries by the
positive multiplicity `\omega(d)` recovers `coarrayAutocorrVec` at lag `d`. -/
theorem coarrayAutocorrVec_eq_redundancyAvg {N K : ℕ} {s : Fin N → ℤ}
    (hs : Function.Injective s) (θbar : Fin K → ℝ) (σSq : Fin K → ℝ) (σnSq : ℝ)
    (d : diffCoarray (Finset.image s Finset.univ)) :
    coarrayAutocorrVec (Finset.image s Finset.univ) θbar σSq σnSq d =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = d.1),
        covarianceMatrix s θbar σSq σnSq p.1 p.2) /
        (weight (Finset.image s Finset.univ) d.1 : ℂ) := by
  have hw : 1 ≤ weight (Finset.image s Finset.univ) d.1 := one_le_weight_of_mem_diffCoarray d.2
  have hw0 : (weight (Finset.image s Finset.univ) d.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_covarianceMatrix_eq_weight_mul_coarrayAutocorrVec hs, mul_div_cancel_left₀ _ hw0]

/-! ### Section II-B & Section IV: Mutual Coupling, Coupling Profiles, and Coupling Leakage -/

/-- Received signal vector `\mathbf{x}(t) = \mathbf{C}\mathbf{A}\mathbf{s}(t) + \mathbf{n}(t)` in
the presence of an `N × N` mutual coupling matrix `C`. -/
noncomputable def coupledReceivedSignal {N K : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (s : Fin N → ℤ) (θbar : Fin K → ℝ) (sig : Fin K → ℂ) (noise : Fin N → ℂ) : Fin N → ℂ :=
  (C * manifoldMatrix s θbar) *ᵥ sig + noise

/-- Specializing the mutual coupling matrix to the identity matrix `1` recovers `receivedSignal`. -/
@[simp]
theorem coupledReceivedSignal_one {N K : ℕ} (s : Fin N → ℤ) (θbar : Fin K → ℝ)
    (sig : Fin K → ℂ) (noise : Fin N → ℂ) :
    coupledReceivedSignal 1 s θbar sig noise = receivedSignal s θbar sig noise := by
  simp [coupledReceivedSignal, receivedSignal]

/-- The `B`-band mutual coupling matrix `\mathbf{C}` with `(i, j)` entry `c_{|s_i - s_j|}` when
`|s_i - s_j| \le B` and `0` otherwise. -/
def couplingMatrix {N : ℕ} (s : Fin N → ℤ) (B : ℕ) (c : ℕ → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if (s i - s j).natAbs ≤ B then c (s i - s j).natAbs else 0

@[simp]
theorem couplingMatrix_apply {N : ℕ} (s : Fin N → ℤ) (B : ℕ) (c : ℕ → ℂ) (i j : Fin N) :
    couplingMatrix s B c i j =
      if (s i - s j).natAbs ≤ B then c (s i - s j).natAbs else 0 := by rfl

/-- The `B`-band mutual coupling matrix `couplingMatrix s B c` is complex-symmetric (`Cᵀ = C`). -/
theorem isSymm_couplingMatrix {N : ℕ} (s : Fin N → ℤ) (B : ℕ) (c : ℕ → ℂ) :
    (couplingMatrix s B c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, couplingMatrix_apply]
  rw [← Int.natAbs_neg (s j - s i), neg_sub]

/-- Every diagonal entry of `couplingMatrix s B c` equals `c 0`. -/
theorem diag_couplingMatrix_apply {N : ℕ} (s : Fin N → ℤ) (B : ℕ) (c : ℕ → ℂ) (i : Fin N) :
    couplingMatrix s B c i i = c 0 := by simp

/-- Predicate characterizing a `B`-band inverse-lag mutual coupling coefficient sequence `c`:
unit self-coupling `|c_0| = 1`, strictly decreasing positive magnitudes on `[0, B]`, vanishing
for lags `≥ B + 1`, and inverse-lag proportionality `|c_k / c_l| = l / k` on `[1, B]`. -/
structure IsCouplingProfile (B : ℕ) (c : ℕ → ℂ) : Prop where
  /-- Unit magnitude at zero lag: `|c_0| = 1`. -/
  norm_zero : ‖c 0‖ = 1
  /-- Strictly decreasing magnitudes across `[0, B]`: `|c_{k+1}| < |c_k|` for `k < B`. -/
  strictAnti_on_band : ∀ k : ℕ, k < B → ‖c (k + 1)‖ < ‖c k‖
  /-- Positive magnitude at the band boundary `B`: `0 < |c_B|`. -/
  norm_band_pos : 0 < ‖c B‖
  /-- Vanishing coefficients beyond band `B`: `c_i = 0` for `B + 1 ≤ i`. -/
  eq_zero_of_gt : ∀ i : ℕ, B + 1 ≤ i → c i = 0
  /-- Inverse-distance magnitude ratio `|c_k / c_l| = l / k` for `1 ≤ k, l ≤ B`. -/
  norm_div_eq : ∀ k l : ℕ, 1 ≤ k → k ≤ B → 1 ≤ l → l ≤ B → ‖c k / c l‖ = (l : ℝ) / (k : ℝ)

private theorem IsCouplingProfile.of_norm_eq {B : ℕ} {c c' : ℕ → ℂ} (hc : IsCouplingProfile B c)
    (hnorm : ∀ i : ℕ, i ≤ B → ‖c' i‖ = ‖c i‖) (hzero : ∀ i : ℕ, B + 1 ≤ i → c' i = 0) :
    IsCouplingProfile B c' where
  norm_zero := by rw [hnorm 0 (Nat.zero_le B), hc.norm_zero]
  strictAnti_on_band k hk := by
    rw [hnorm (k + 1) hk, hnorm k (Nat.le_of_lt hk)]; exact hc.strictAnti_on_band k hk
  norm_band_pos := by rw [hnorm B le_rfl]; exact hc.norm_band_pos
  eq_zero_of_gt := hzero
  norm_div_eq k l hk1 hkB hl1 hlB := by
    rw [norm_div, hnorm k hkB, hnorm l hlB, ← norm_div]; exact hc.norm_div_eq k l hk1 hkB hl1 hlB

/-- Every lag `k ≤ B` in a coupling profile has strictly positive magnitude `0 < ‖c k‖`. -/
theorem IsCouplingProfile.norm_pos_of_le {B : ℕ} {c : ℕ → ℂ} (hc : IsCouplingProfile B c)
    {k : ℕ} (hk : k ≤ B) : 0 < ‖c k‖ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero => obtain rfl : k = B := by omega
            exact hc.norm_band_pos
  | succ d ih => exact lt_trans (ih (by omega) (by omega)) (hc.strictAnti_on_band k (by omega))

/-- In any `IsCouplingProfile B c`, `‖c k‖ = ‖c 1‖ / k` for every in-band lag `1 ≤ k ≤ B`. -/
theorem IsCouplingProfile.norm_eq_div {B : ℕ} {c : ℕ → ℂ} (hc : IsCouplingProfile B c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) : ‖c k‖ = ‖c 1‖ / (k : ℝ) := by
  have h1B : 1 ≤ B := le_trans hk1 hkB
  have hdiv := hc.norm_div_eq k 1 hk1 hkB le_rfl h1B
  rw [norm_div, div_eq_iff (ne_of_gt (hc.norm_pos_of_le h1B))] at hdiv
  push_cast at hdiv; rw [hdiv]; ring

/-- Canonical `B`-band inverse-lag coupling profile `c_0 = 1`, `c_i = c_1 / i` for `1 ≤ i ≤ B`,
and `c_i = 0` for `i > B`. -/
noncomputable def standardCouplingProfile (B : ℕ) (c1 : ℂ) (i : ℕ) : ℂ :=
  if i = 0 then 1 else if i ≤ B then c1 / (i : ℂ) else 0

/-- For `1 ≤ B` and `0 < ‖c1‖ < 1`, `standardCouplingProfile B c1` satisfies
`IsCouplingProfile B`. -/
theorem isCouplingProfile_standardCouplingProfile {B : ℕ} {c1 : ℂ} (hB : 1 ≤ B)
    (hc1_pos : 0 < ‖c1‖) (hc1_lt : ‖c1‖ < 1) :
    IsCouplingProfile B (standardCouplingProfile B c1) where
  norm_zero := by simp [standardCouplingProfile]
  strictAnti_on_band k hk := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [standardCouplingProfile, hB, hc1_lt]
    · have hk_le : k ≤ B := Nat.le_of_lt hk
      have hk1_le : k + 1 ≤ B := hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      simp only [standardCouplingProfile, hk0, Nat.succ_ne_zero, ↓reduceIte, hk_le, hk1_le,
        norm_div, Complex.norm_natCast]
      exact div_lt_div_of_pos_left hc1_pos hk_pos hlt
  norm_band_pos := by
    have hB0 : B ≠ 0 := by omega
    simp only [standardCouplingProfile, hB0, ↓reduceIte, le_rfl, norm_div, Complex.norm_natCast]
    exact div_pos hc1_pos (by positivity)
  eq_zero_of_gt i hi := by
    have hi0 : i ≠ 0 := by omega
    have hiB : ¬ i ≤ B := by omega
    simp [standardCouplingProfile, hi0, hiB]
  norm_div_eq k l hk1 hkB hl1 hlB := by
    have hk0 : k ≠ 0 := by omega
    have hl0 : l ≠ 0 := by omega
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
    have hc1_ne : ‖c1‖ ≠ 0 := ne_of_gt hc1_pos
    simp only [standardCouplingProfile, hk0, hl0, ↓reduceIte, hkB, hlB, norm_div,
      Complex.norm_natCast]
    field_simp

/-- The 100-band mutual coupling coefficient sequence with `c_0 = 1`, `c_1 = 0.3 e^{j\pi/3}`,
`c_\ell = c_1 e^{-j(\ell - 1)\pi/8} / \ell` for `1 ≤ \ell ≤ 100`, and `0` for `\ell > 100`. -/
noncomputable def simCouplingProfile (ℓ : ℕ) : ℂ :=
  if ℓ = 0 then 1
  else if ℓ ≤ 100 then
    ((3 / 10 : ℂ) * Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) *
      Complex.exp ((-(((ℓ - 1 : ℕ) : ℝ) * Real.pi / 8) : ℝ) * Complex.I) / (ℓ : ℂ)
  else 0

@[simp]
theorem simCouplingProfile_zero : simCouplingProfile 0 = 1 := by simp [simCouplingProfile]

@[simp]
theorem simCouplingProfile_one :
    simCouplingProfile 1 = (3 / 10 : ℂ) * Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  simp [simCouplingProfile]

/-- Magnitude formula `‖simCouplingProfile d‖ = (3 / 10) / d` on `1 ≤ d ≤ 100`. -/
theorem norm_simCouplingProfile {d : ℕ} (hd1 : 1 ≤ d) (hdB : d ≤ 100) :
    ‖simCouplingProfile d‖ = (3 / 10 : ℝ) / (d : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  simp only [simCouplingProfile, hd0, ↓reduceIte, hdB, norm_div, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]
  congr 1; norm_num

/-- Squared-magnitude formula `‖simCouplingProfile d‖ ^ 2 = (9 / 100) / d ^ 2` on `1 ≤ d ≤ 100`. -/
theorem norm_sq_simCouplingProfile {d : ℕ} (hd1 : 1 ≤ d) (hdB : d ≤ 100) :
    ‖simCouplingProfile d‖ ^ 2 = (9 / 100 : ℝ) / (d : ℝ) ^ 2 := by
  rw [norm_simCouplingProfile hd1 hdB]; ring

/-- The 100-band coupling sequence `simCouplingProfile` satisfies `IsCouplingProfile 100`. -/
theorem isCouplingProfile_simCouplingProfile : IsCouplingProfile 100 simCouplingProfile := by
  have hstd : IsCouplingProfile 100 (standardCouplingProfile 100 (3 / 10 : ℂ)) :=
    isCouplingProfile_standardCouplingProfile (by decide) (by norm_num) (by norm_num)
  refine hstd.of_norm_eq (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp [standardCouplingProfile]
    · rw [norm_simCouplingProfile (Nat.one_le_iff_ne_zero.mpr hi0) hi]
      simp only [standardCouplingProfile, hi0, ↓reduceIte, hi, norm_div, Complex.norm_natCast]
      congr 1; norm_num
  · have hi0 : i ≠ 0 := by omega
    have hiB : ¬ i ≤ 100 := by omega
    simp [simCouplingProfile, hi0, hiB]

/-- Off-diagonal part `\mathbf{M} - \mathrm{diag}(\mathbf{M})` of a square complex matrix `M`. -/
def offDiagMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  M - Matrix.diagonal (Matrix.diag M)

@[simp]
theorem offDiagMatrix_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    offDiagMatrix M i j = if i = j then 0 else M i j := by
  by_cases hij : i = j <;> simp [offDiagMatrix, hij]

/-- Coupling leakage `L_c = ‖M - \mathrm{diag}(M)‖_F / ‖M‖_F` stated directly on Mathlib's
canonical Frobenius norm. -/
noncomputable def couplingLeakage {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ‖offDiagMatrix M‖ / ‖M‖

theorem couplingLeakage_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    couplingLeakage M = ‖offDiagMatrix M‖ / ‖M‖ := by rfl

/-- Squared Frobenius norm equals the sum of squared entry magnitudes. -/
theorem frobenius_norm_sq_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖M‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Orthogonal Frobenius-norm decomposition into diagonal and off-diagonal energy:
`‖M‖_F^2 = \sum_i |M_{ii}|^2 + ‖M - \mathrm{diag}(M)‖_F^2`. -/
theorem frobenius_norm_sq_eq_diag_add_offDiag {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖M‖ ^ 2 = (∑ i : Fin N, ‖M i i‖ ^ 2) + ‖offDiagMatrix M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum M, frobenius_norm_sq_eq_sum (offDiagMatrix M),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ ‖offDiagMatrix M i j‖ ^ 2) (Finset.mem_univ i)]
  simp only [offDiagMatrix_apply, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm])

/-- Coupling leakage is always nonnegative: `0 ≤ couplingLeakage M`. -/
theorem couplingLeakage_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ couplingLeakage M :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Coupling leakage never exceeds `1`: `couplingLeakage M ≤ 1`. -/
theorem couplingLeakage_le_one {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : couplingLeakage M ≤ 1 := by
  rw [couplingLeakage_def]
  rcases eq_or_lt_of_le (norm_nonneg M) with hM0 | hMpos
  · rw [← hM0, div_zero]; norm_num
  · rw [div_le_one hMpos]
    have hsq : ‖offDiagMatrix M‖ ^ 2 ≤ ‖M‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_diag_add_offDiag M]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖M i i‖]
    nlinarith [norm_nonneg (offDiagMatrix M)]

private theorem card_filter_natAbs_sub_eq_two_mul_weight {N : ℕ} {s : Fin N → ℤ}
    (hs : Function.Injective s) {d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ (s p.1 - s p.2).natAbs = d)).card =
      2 * weight (Finset.image s Finset.univ) (d : ℤ) := by
  have hunion : Finset.univ.filter (fun p : Fin N × Fin N ↦ (s p.1 - s p.2).natAbs = d) =
      Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = (d : ℤ)) ∪
        Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = -(d : ℤ)) := by
    ext p; simp [Int.natAbs_eq_iff]
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = (d : ℤ)))
      (Finset.univ.filter (fun p : Fin N × Fin N ↦ s p.1 - s p.2 = -(d : ℤ))) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_filter_sub_eq_weight hs,
    card_filter_sub_eq_weight hs, weight_neg, two_mul]

/-- Exact off-diagonal Frobenius energy identity for `couplingMatrix s B c` on distinct sensors:
`‖C - \mathrm{diag}(C)‖_F^2 = 2 \sum_{d=1}^B \omega(d) |c_d|^2`. -/
theorem frobenius_norm_sq_offDiag_couplingMatrix_eq {N : ℕ} {s : Fin N → ℤ}
    (hs : Function.Injective s) (B : ℕ) (c : ℕ → ℂ) :
    ‖offDiagMatrix (couplingMatrix s B c)‖ ^ 2 =
      2 * ∑ d ∈ Finset.Icc 1 B, (weight (Finset.image s Finset.univ) (d : ℤ) : ℝ) * ‖c d‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, ← Finset.sum_product', Finset.univ_product_univ]
  have hentry : ∀ p : Fin N × Fin N,
      ‖offDiagMatrix (couplingMatrix s B c) p.1 p.2‖ ^ 2 =
        ∑ d ∈ Finset.Icc 1 B, if (s p.1 - s p.2).natAbs = d then ‖c d‖ ^ 2 else 0 := by
    rintro ⟨i, j⟩
    rw [Finset.sum_ite_eq (Finset.Icc 1 B) (s i - s j).natAbs (fun d ↦ ‖c d‖ ^ 2)]
    by_cases hij : i = j
    · subst hij; simp
    · have hpos : 1 ≤ (s i - s j).natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hs.ne hij)))
      simp only [offDiagMatrix_apply, hij, ↓reduceIte, couplingMatrix_apply, Finset.mem_Icc,
        hpos, true_and]
      split_ifs <;> simp
  simp_rw [hentry]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_natAbs_sub_eq_two_mul_weight hs (Finset.mem_Icc.mp hd).1]
  push_cast; ring

/-- Closed-form weight expression for the coupling leakage of `couplingMatrix s B c` when sensors
are distinct and `‖c 0‖ = 1`. -/
theorem couplingLeakage_couplingMatrix_eq {N : ℕ} {s : Fin N → ℤ} (hs : Function.Injective s)
    (B : ℕ) {c : ℕ → ℂ} (hc0 : ‖c 0‖ = 1) :
    couplingLeakage (couplingMatrix s B c) =
      Real.sqrt (2 * ∑ d ∈ Finset.Icc 1 B,
          (weight (Finset.image s Finset.univ) (d : ℤ) : ℝ) * ‖c d‖ ^ 2) /
        Real.sqrt ((N : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 B,
          (weight (Finset.image s Finset.univ) (d : ℤ) : ℝ) * ‖c d‖ ^ 2) := by
  rw [couplingLeakage_def, ← Real.sqrt_sq (norm_nonneg (offDiagMatrix _)),
    ← Real.sqrt_sq (norm_nonneg (couplingMatrix s B c)),
    frobenius_norm_sq_offDiag_couplingMatrix_eq hs, frobenius_norm_sq_eq_diag_add_offDiag,
    frobenius_norm_sq_offDiag_couplingMatrix_eq hs]
  congr 3; simp [hc0]

/-- For `0 < N` and `‖c 0‖ = 1`, the coupling leakage of `couplingMatrix s B c` is strictly less
than `1`. -/
theorem couplingLeakage_couplingMatrix_lt_one {N : ℕ} (hN : 0 < N) (s : Fin N → ℤ) (B : ℕ)
    {c : ℕ → ℂ} (hc0 : ‖c 0‖ = 1) : couplingLeakage (couplingMatrix s B c) < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htot_sq : ‖couplingMatrix s B c‖ ^ 2 =
      (N : ℝ) + ‖offDiagMatrix (couplingMatrix s B c)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_diag_add_offDiag]; simp [hc0]
  have hC_pos : 0 < ‖couplingMatrix s B c‖ := by
    have hsq_pos : 0 < ‖couplingMatrix s B c‖ ^ 2 := by rw [htot_sq]; positivity
    nlinarith [norm_nonneg (couplingMatrix s B c)]
  rw [couplingLeakage_def, div_lt_one hC_pos]
  nlinarith [norm_nonneg (offDiagMatrix (couplingMatrix s B c))]

private theorem sqrt_div_sqrt_add_lt {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x < y) :
    Real.sqrt x / Real.sqrt (a + x) < Real.sqrt y / Real.sqrt (a + y) := by
  have hy : 0 ≤ y := le_of_lt (lt_of_le_of_lt hx hxy)
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)),
    ← Real.sqrt_mul hx, ← Real.sqrt_mul hy]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Strict monotonicity of `couplingLeakage (couplingMatrix s B c)` with respect to the weighted
co-array coupling sum `\sum_{d=1}^B \omega(d) |c_d|^2` for `N`-sensor arrays (`0 < N`,
`‖c 0‖ = 1`). -/
theorem couplingLeakage_couplingMatrix_strictMono_of_offDiag_lt {N : ℕ} (hN : 0 < N)
    {s₁ s₂ : Fin N → ℤ} (hs₁ : Function.Injective s₁) (hs₂ : Function.Injective s₂)
    (B : ℕ) {c : ℕ → ℂ} (hc0 : ‖c 0‖ = 1)
    (hlt : ∑ d ∈ Finset.Icc 1 B,
        (weight (Finset.image s₁ Finset.univ) (d : ℤ) : ℝ) * ‖c d‖ ^ 2 <
      ∑ d ∈ Finset.Icc 1 B,
        (weight (Finset.image s₂ Finset.univ) (d : ℤ) : ℝ) * ‖c d‖ ^ 2) :
    couplingLeakage (couplingMatrix s₁ B c) < couplingLeakage (couplingMatrix s₂ B c) := by
  rw [couplingLeakage_couplingMatrix_eq hs₁ B hc0, couplingLeakage_couplingMatrix_eq hs₂ B hc0]
  have hnonneg : 0 ≤ 2 * ∑ d ∈ Finset.Icc 1 B,
      (weight (Finset.image s₁ Finset.univ) (d : ℤ) : ℝ) * ‖c d‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact sqrt_div_sqrt_add_lt (Nat.cast_pos.mpr hN) hnonneg (by linarith)

/-! ### Section IV: Root-Mean-Square Error (RMSE) of Normalized DOA Estimates -/

/-- Root-mean-square error `\mathrm{RMSE} = \sqrt{\frac{1}{QK} \sum_{q=1}^Q \sum_{k=1}^K
(\tilde{\theta}_k^q - \bar{\theta}_k)^2}` over `Q` trials and `K` sources. -/
noncomputable def doaRMSE {Q K : ℕ} (θhat : Fin Q → Fin K → ℝ) (θbar : Fin K → ℝ) : ℝ :=
  Real.sqrt ((1 / ((Q : ℝ) * (K : ℝ))) * ∑ q : Fin Q, ∑ k : Fin K, (θhat q k - θbar k) ^ 2)

theorem doaRMSE_def {Q K : ℕ} (θhat : Fin Q → Fin K → ℝ) (θbar : Fin K → ℝ) :
    doaRMSE θhat θbar =
      Real.sqrt ((1 / ((Q : ℝ) * (K : ℝ))) *
        ∑ q : Fin Q, ∑ k : Fin K, (θhat q k - θbar k) ^ 2) := by rfl

/-- The DOA root-mean-square error is nonnegative: `0 ≤ doaRMSE θhat θbar`. -/
theorem doaRMSE_nonneg {Q K : ℕ} (θhat : Fin Q → Fin K → ℝ) (θbar : Fin K → ℝ) :
    0 ≤ doaRMSE θhat θbar := Real.sqrt_nonneg _

/-- For `0 < Q` and `0 < K`, `doaRMSE θhat θbar = 0` if and only if every trial and source
estimate equals the true normalized DOA. -/
theorem doaRMSE_eq_zero_iff {Q K : ℕ} {θhat : Fin Q → Fin K → ℝ} {θbar : Fin K → ℝ}
    (hQ : 0 < Q) (hK : 0 < K) : doaRMSE θhat θbar = 0 ↔ ∀ q k, θhat q k = θbar k := by
  have hscale : (0 : ℝ) < 1 / ((Q : ℝ) * (K : ℝ)) := by positivity
  have hsum_nonneg : 0 ≤ ∑ q : Fin Q, ∑ k : Fin K, (θhat q k - θbar k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [doaRMSE_def, Real.sqrt_eq_zero (mul_nonneg (le_of_lt hscale) hsum_nonneg),
    mul_eq_zero, or_iff_right (ne_of_gt hscale),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]

end Papers.arxiv_2208_05263
