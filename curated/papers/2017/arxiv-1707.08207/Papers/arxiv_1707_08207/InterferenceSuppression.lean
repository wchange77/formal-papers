module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Lan, Wei Liu, "A Fully
   Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays", arXiv:1707.08207 (v1),
   https://arxiv.org/abs/1707.08207. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_1707_08207.CaponOptimality

/-!
# Interference Suppression, Complexity Analysis, and Domain Witnesses

Formalizes Section III.B (Eqs. (17)–(22)) and Section III.C from Xiang Lan and Wei Liu,
*A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays* (`arXiv:1707.08207v1`),
along with concrete intended-domain instantiations and counterexamples for compiled discrepancies.

## Main declarations

* `Papers.arxiv_1707_08207.signalCovarianceDecomp`,
  `Papers.arxiv_1707_08207.signalCovarianceDecomp_eq_add_mul_diag`: Covariance decomposition
  `R = R_{i+n} + σ₁² b_{01} b_{01}ᴴ + σ₂² b_{02} b_{02}ᴴ = R_{i+n} + C Σ Cᴴ` (Eq. (17)).
* `Papers.arxiv_1707_08207.fullQCaponOptWeight_eq_interferencePlusNoise_weight`:
  Sherman–Morrison–Woodbury reformulation `w_opt = R_{i+n}⁻¹ C (Cᴴ R_{i+n}⁻¹ C)⁻¹ fᴴ` (Eq. (18)).
* `Papers.arxiv_1707_08207.spectralHermitianMat`,
  `Papers.arxiv_1707_08207.spectralHermitianMat_rcInv`: Spectral decomposition
  `R_{i+n} = ∑_{n=1}^N α_n u_n u_nᴴ` and its exact inverse (Eqs. (19)–(20)).
* `Papers.arxiv_1707_08207.noiseSubspaceOptWeight_mul_interferer_eq_zero`,
  `Papers.arxiv_1707_08207.optWeight_mul_interferer_norm_le`: High-INR noise-subspace
  annihilation `w_optᴴ b_{mr} ≈ 0` and quantitative `O(α_M⁻¹)` residual bound (Eqs. (21)–(22)).
* `Papers.arxiv_1707_08207.qCaponTwoPassRealMults`,
  `Papers.arxiv_1707_08207.fullQCaponRealMults`,
  `Papers.arxiv_1707_08207.fullQCaponRealMults_lt_qCaponTwoPassRealMults`,
  `Papers.arxiv_1707_08207.tendsto_complexity_ratio_half`: Real-multiplication complexity
  counts and asymptotic `1/2` complexity reduction (Section III.C).
* `Papers.arxiv_1707_08207.exists_crossedDipole_capon_witness`,
  `Papers.arxiv_1707_08207.exists_eq8_left_factor_counterexample`,
  `Papers.arxiv_1707_08207.exists_eq17_missing_inv_counterexample`: Concrete non-vacuity
  witness and counterexamples to compiled-source discrepancies (the latter targeting compiled
  Eq. (18), line 265).

## Source correspondence

* Section III.B, Eq. (17) (lines 252–259): `signalCovarianceDecomp`,
  `signalPowerDiagMat`, `signalCovarianceDecomp_eq_add_mul_diag`.
* Section III.B, Eq. (18) (lines 260–266):
  `fullQCaponOptWeight_eq_interferencePlusNoise_weight`.
* Section III.B, Eqs. (19)–(22) (lines 268–300): `spectralHermitianMat`,
  `spectralHermitianMat_rcInv`, `noiseSubspaceInvApprox`, `noiseSubspaceOptWeight`,
  `noiseSubspaceOptWeight_mul_interferer_eq_zero`, `optWeight_mul_interferer_norm_le`.
* Section III.C (lines 302–311): `qCaponSinglePassRealMults`,
  `qCaponTwoPassRealMults`, `fullQCaponRealMults`,
  `fullQCaponRealMults_lt_qCaponTwoPassRealMults`, `tendsto_complexity_ratio_half`.

## Formalization notes

* In Section III.B, Eq. (18) (line 265), the text defines `β = (Cᴴ R_{i+n} C)⁻¹ fᴴ` with
  `R_{i+n}` instead of `R_{i+n}⁻¹`; `fullQCaponOptWeight_eq_interferencePlusNoise_weight` proves
  the identity with `R_{i+n}⁻¹`, and `exists_eq17_missing_inv_counterexample` (targeting compiled
  Eq. (18), line 265) exhibits a concrete counterexample to the uninverted expression.
* In Section III.C (lines 306–310), the linear `O(N)` coefficient of Q-Capon is written `(80/3) N`
  instead of `(32/3) N` (doubled to `(160/3) N` instead of `(64/3) N`), and lines 309–310 write
  `M` instead of `N` and `64 M²` / `+ 96` instead of `32 N²` / `+ 160` in the full Q-Capon total.
-/

@[expose] public section

namespace Papers.arxiv_1707_08207

open Quaternion Matrix Filter Topology

private lemma mul_rcInv_ns {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ} (hA : A.IsRcNonsingular) : A * A.rcInv = 1 :=
  (Matrix.rcMul_eq_mul A A.rcInv).symm.trans hA.rcMul_rcInv

private lemma rcInv_mul_ns {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ} (hA : A.IsRcNonsingular) : A.rcInv * A = 1 :=
  (Matrix.rcMul_eq_mul A.rcInv A).symm.trans hA.rcInv_rcMul

private lemma real_coe_mul_quat (r : ℝ) (q : ℍ) : (r : ℍ) * q = r • q := by
  ext <;> simp

private lemma quat_mul_real_coe (q : ℍ) (r : ℝ) : q * (r : ℍ) = r • q := by
  ext <;> simp <;> ring

private lemma conjTranspose_real_smul {m n : Type*} (r : ℝ) (A : Matrix m n ℍ) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j <;> simp

/-- Signal-plus-interference-plus-noise covariance expansion (Eq. (17)):
`R = R_{i+n} + σ₁² b_{01} b_{01}ᴴ + σ₂² b_{02} b_{02}ᴴ`. -/
def signalCovarianceDecomp {N : ℕ} (R_in : Matrix (Fin N) (Fin N) ℍ)
    (b₀₁ b₀₂ : Matrix (Fin N) (Fin 1) ℍ) (σ₁Sq σ₂Sq : ℝ) : Matrix (Fin N) (Fin N) ℍ :=
  R_in + σ₁Sq • (b₀₁ * b₀₁ᴴ) + σ₂Sq • (b₀₂ * b₀₂ᴴ)

/-- `2 × 2` real diagonal SOI sub-signal power matrix `Σ = diag(σ₁², σ₂²)`. -/
def signalPowerDiagMat (σ₁Sq σ₂Sq : ℝ) : Matrix (Fin 2) (Fin 2) ℍ :=
  Matrix.diagonal ![QuaternionAlgebra.coe σ₁Sq, QuaternionAlgebra.coe σ₂Sq]

/-- Matrix factorization `R_{i+n} + σ₁² b_{01} b_{01}ᴴ + σ₂² b_{02} b_{02}ᴴ = R_{i+n} + C Σ Cᴴ`
(Eq. (17)). -/
theorem signalCovarianceDecomp_eq_add_mul_diag {N : ℕ} (R_in : Matrix (Fin N) (Fin N) ℍ)
    (b₀₁ b₀₂ : Matrix (Fin N) (Fin 1) ℍ) (σ₁Sq σ₂Sq : ℝ) :
    signalCovarianceDecomp R_in b₀₁ b₀₂ σ₁Sq σ₂Sq =
      R_in + caponConstraintMat b₀₁ b₀₂ * signalPowerDiagMat σ₁Sq σ₂Sq *
        (caponConstraintMat b₀₁ b₀₂)ᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [signalCovarianceDecomp, signalPowerDiagMat,
    Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma diag2_mul_diag2 (a b c d : ℍ) :
    Matrix.diagonal ![a, b] * Matrix.diagonal ![c, d] = Matrix.diagonal ![a * c, b * d] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Nonsingularity and explicit inverse of `Σ = diag(σ₁², σ₂²)` when `σ₁Sq ≠ 0` and `σ₂Sq ≠ 0`. -/
theorem signalPowerDiagMat_isRcNonsingular {σ₁Sq σ₂Sq : ℝ}
    (h₁ : σ₁Sq ≠ 0) (h₂ : σ₂Sq ≠ 0) :
    (signalPowerDiagMat σ₁Sq σ₂Sq).IsRcNonsingular := by
  refine ⟨signalPowerDiagMat σ₁Sq⁻¹ σ₂Sq⁻¹, ?_, ?_⟩
  · rw [Matrix.rcMul_eq_mul, signalPowerDiagMat, signalPowerDiagMat, diag2_mul_diag2]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Matrix.one_apply] <;>
      ext <;> simp [mul_inv_cancel₀, h₁, h₂]
  · rw [Matrix.rcMul_eq_mul, signalPowerDiagMat, signalPowerDiagMat, diag2_mul_diag2]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Matrix.one_apply] <;>
      ext <;> simp [h₁, h₂]

theorem signalPowerDiagMat_rcInv {σ₁Sq σ₂Sq : ℝ}
    (h₁ : σ₁Sq ≠ 0) (h₂ : σ₂Sq ≠ 0) :
    (signalPowerDiagMat σ₁Sq σ₂Sq).rcInv = signalPowerDiagMat σ₁Sq⁻¹ σ₂Sq⁻¹ := by
  symm
  refine Matrix.eq_rcInv_of_rcMul_eq_one ?_ ?_
  · rw [Matrix.rcMul_eq_mul, signalPowerDiagMat, signalPowerDiagMat, diag2_mul_diag2]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Matrix.one_apply] <;>
      ext <;> simp [mul_inv_cancel₀, h₁, h₂]
  · rw [Matrix.rcMul_eq_mul, signalPowerDiagMat, signalPowerDiagMat, diag2_mul_diag2]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Matrix.one_apply] <;>
      ext <;> simp [h₁, h₂]

/-- **Sherman–Morrison–Woodbury Weight Equivalence (Eq. (18))**:
for `R = R_{i+n} + C Σ Cᴴ`, whenever `R_{i+n}`, `Σ`, `G_{i+n} = Cᴴ R_{i+n}⁻¹ C`, and the
capacitance matrix `S = Σ⁻¹ + Cᴴ R_{i+n}⁻¹ C` are nonsingular, `R` and `Cᴴ R⁻¹ C` are
nonsingular and the optimal weight vector satisfies
`w_opt = R⁻¹ C (Cᴴ R⁻¹ C)⁻¹ fᴴ = R_{i+n}⁻¹ C (Cᴴ R_{i+n}⁻¹ C)⁻¹ fᴴ`. -/
theorem fullQCaponOptWeight_eq_interferencePlusNoise_weight {N : ℕ}
    {R_in : Matrix (Fin N) (Fin N) ℍ} (hRin : R_in.IsRcNonsingular)
    (C : Matrix (Fin N) (Fin 2) ℍ) (f : Matrix (Fin 1) (Fin 2) ℍ)
    {sigmaMat : Matrix (Fin 2) (Fin 2) ℍ} (hSigma : sigmaMat.IsRcNonsingular)
    (hGin : (Cᴴ * R_in.rcInv * C).IsRcNonsingular)
    (hCap : (sigmaMat.rcInv + Cᴴ * R_in.rcInv * C).IsRcNonsingular) :
    (R_in + C * sigmaMat * Cᴴ).IsRcNonsingular ∧
      (Cᴴ * (R_in + C * sigmaMat * Cᴴ).rcInv * C).IsRcNonsingular ∧
      fullQCaponOptWeight (R_in + C * sigmaMat * Cᴴ) C f =
        R_in.rcInv * C * ((Cᴴ * R_in.rcInv * C).rcInv * fᴴ) := by
  set R := R_in + C * sigmaMat * Cᴴ
  set S := sigmaMat.rcInv + Cᴴ * R_in.rcInv * C
  set G_in := Cᴴ * R_in.rcInv * C
  let u : (Matrix (Fin N) (Fin N) ℍ)ˣ :=
    Matrix.woodburyUnit C Cᴴ
      (mul_rcInv_ns hRin) (rcInv_mul_ns hRin)
      (mul_rcInv_ns hSigma) (rcInv_mul_ns hSigma)
      (mul_rcInv_ns hCap) (rcInv_mul_ns hCap)
  have hu_val : (u : Matrix (Fin N) (Fin N) ℍ) = R := rfl
  have hu_inv : u.inv = R_in.rcInv - R_in.rcInv * C * S.rcInv * Cᴴ * R_in.rcInv := rfl
  have hR_ns : R.IsRcNonsingular :=
    (Matrix.isRcNonsingular_iff_isUnit R).mpr ⟨u, hu_val⟩
  have hRinv : R.rcInv = R_in.rcInv - R_in.rcInv * C * S.rcInv * Cᴴ * R_in.rcInv := by
    symm
    refine Matrix.eq_rcInv_of_rcMul_eq_one ?_ ?_
    · rw [Matrix.rcMul_eq_mul, ← hu_val, ← hu_inv]; exact u.val_inv
    · rw [Matrix.rcMul_eq_mul, ← hu_val, ← hu_inv]; exact u.inv_val
  have hRinvC : R.rcInv * C = R_in.rcInv * C * S.rcInv * sigmaMat.rcInv := by
    calc
      R.rcInv * C = (R_in.rcInv - R_in.rcInv * C * S.rcInv * Cᴴ * R_in.rcInv) * C := by
        rw [hRinv]
      _ = R_in.rcInv * C - R_in.rcInv * C * S.rcInv * G_in := by
        rw [Matrix.sub_mul]
        congr 1
        simp only [G_in, Matrix.mul_assoc]
      _ = R_in.rcInv * C * S.rcInv * (S - G_in) := by
        rw [Matrix.mul_sub, Matrix.mul_assoc (R_in.rcInv * C) S.rcInv S,
          rcInv_mul_ns hCap, Matrix.mul_one]
      _ = R_in.rcInv * C * S.rcInv * sigmaMat.rcInv := by
        have hSG : S - G_in = sigmaMat.rcInv := add_sub_cancel_right _ _
        rw [hSG]
  have hGR : Cᴴ * R.rcInv * C = G_in * S.rcInv * sigmaMat.rcInv := by
    calc
      Cᴴ * R.rcInv * C = Cᴴ * (R.rcInv * C) := Matrix.mul_assoc _ _ _
      _ = Cᴴ * (R_in.rcInv * C * S.rcInv * sigmaMat.rcInv) := by rw [hRinvC]
      _ = G_in * S.rcInv * sigmaMat.rcInv := by simp only [G_in, Matrix.mul_assoc]
  have hGR_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular := by
    rw [hGR]
    exact (hGin.rcMul hCap.rcInv).rcMul hSigma.rcInv
  have hGR_inv : (Cᴴ * R.rcInv * C).rcInv = sigmaMat * S * G_in.rcInv := by
    rw [hGR, ← Matrix.rcMul_eq_mul (G_in * S.rcInv), ← Matrix.rcMul_eq_mul G_in,
      Matrix.rcInv_rcMul (hGin.rcMul hCap.rcInv) hSigma.rcInv,
      Matrix.rcInv_rcMul hGin hCap.rcInv]
    have h1 : (sigmaMat.rcInv).rcInv = sigmaMat :=
      (Matrix.eq_rcInv_of_rcMul_eq_one (rcInv_mul_ns hSigma) (mul_rcInv_ns hSigma)).symm
    have h2 : (S.rcInv).rcInv = S :=
      (Matrix.eq_rcInv_of_rcMul_eq_one (rcInv_mul_ns hCap) (mul_rcInv_ns hCap)).symm
    rw [h1, h2, Matrix.rcMul_eq_mul, Matrix.rcMul_eq_mul, Matrix.mul_assoc]
  refine ⟨hR_ns, hGR_ns, ?_⟩
  rw [fullQCaponOptWeight_def, hRinvC, hGR_inv]
  calc
    R_in.rcInv * C * S.rcInv * sigmaMat.rcInv * (sigmaMat * S * G_in.rcInv) * fᴴ
        = R_in.rcInv * C * S.rcInv * (sigmaMat.rcInv * sigmaMat) * S * G_in.rcInv * fᴴ := by
          simp only [Matrix.mul_assoc]
    _ = R_in.rcInv * C * (S.rcInv * S) * G_in.rcInv * fᴴ := by
          rw [rcInv_mul_ns hSigma, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = R_in.rcInv * C * (G_in.rcInv * fᴴ) := by
          rw [rcInv_mul_ns hCap, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- Spectral sum `∑_{n=1}^N α_n u_n u_nᴴ` of a quaternion Hermitian matrix (Eq. (19)). -/
def spectralHermitianMat {N : ℕ} (α : Fin N → ℝ)
    (u : Fin N → Matrix (Fin N) (Fin 1) ℍ) : Matrix (Fin N) (Fin N) ℍ :=
  ∑ n : Fin N, α n • (u n * (u n)ᴴ)

theorem spectralHermitianMat_hermitian {N : ℕ} (α : Fin N → ℝ)
    (u : Fin N → Matrix (Fin N) (Fin 1) ℍ) :
    (spectralHermitianMat α u)ᴴ = spectralHermitianMat α u := by
  simp only [spectralHermitianMat, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [conjTranspose_real_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Product identity for two spectral sums over an orthonormal family `u_1, ..., u_N`. -/
theorem spectralHermitianMat_mul_spectralHermitianMat {N : ℕ} (α β : Fin N → ℝ)
    (u : Fin N → Matrix (Fin N) (Fin 1) ℍ)
    (horth : ∀ k l : Fin N, (u k)ᴴ * u l = if k = l then 1 else 0) :
    spectralHermitianMat α u * spectralHermitianMat β u =
      spectralHermitianMat (fun n ↦ α n * β n) u := by
  simp only [spectralHermitianMat, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hinner : ∀ k : Fin N,
      (α k • (u k * (u k)ᴴ)) * (β l • (u l * (u l)ᴴ)) =
        if k = l then (α l * β l) • (u l * (u l)ᴴ) else 0 := by
    intro k
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (u k)ᴴ, horth k l]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp only [hkl, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Exact inverse `R_{i+n}⁻¹ = ∑_{n=1}^N α_n⁻¹ u_n u_nᴴ` of a nonsingular orthonormal spectral
decomposition (Eq. (20) exact form). -/
theorem spectralHermitianMat_rcInv {N : ℕ} {α : Fin N → ℝ} (hα : ∀ n, α n ≠ 0)
    {u : Fin N → Matrix (Fin N) (Fin 1) ℍ}
    (horth : ∀ k l : Fin N, (u k)ᴴ * u l = if k = l then 1 else 0)
    (hcomp : ∑ n : Fin N, u n * (u n)ᴴ = 1) :
    (spectralHermitianMat α u).IsRcNonsingular ∧
      (spectralHermitianMat α u).rcInv = spectralHermitianMat (fun n ↦ (α n)⁻¹) u := by
  have hone : spectralHermitianMat (fun _ ↦ (1 : ℝ)) u = 1 := by
    simpa [spectralHermitianMat] using hcomp
  have hmul1 : spectralHermitianMat α u * spectralHermitianMat (fun n ↦ (α n)⁻¹) u = 1 := by
    rw [spectralHermitianMat_mul_spectralHermitianMat α _ u horth]
    have h1 : (fun n ↦ α n * (α n)⁻¹) = fun _ ↦ (1 : ℝ) := funext fun n ↦ mul_inv_cancel₀ (hα n)
    rw [h1, hone]
  have hmul2 : spectralHermitianMat (fun n ↦ (α n)⁻¹) u * spectralHermitianMat α u = 1 := by
    rw [spectralHermitianMat_mul_spectralHermitianMat _ α u horth]
    have h2 : (fun n ↦ (α n)⁻¹ * α n) = fun _ ↦ (1 : ℝ) := funext fun n ↦ inv_mul_cancel₀ (hα n)
    rw [h2, hone]
  refine ⟨⟨spectralHermitianMat (fun n ↦ (α n)⁻¹) u, hmul1, hmul2⟩, ?_⟩
  symm
  exact Matrix.eq_rcInv_of_rcMul_eq_one hmul1 hmul2

/-- High-INR noise-subspace inverse approximation
`P_n = ∑_{n=M+1}^N (1 / (2 σ₀²)) u_n u_nᴴ` (Eq. (20)). -/
noncomputable def noiseSubspaceInvApprox {N : ℕ} (M : ℕ) (hMN : M ≤ N) (σ₀Sq : ℝ)
    (u : Fin N → Matrix (Fin N) (Fin 1) ℍ) : Matrix (Fin N) (Fin N) ℍ :=
  ∑ k : Fin (N - M),
    (2 * σ₀Sq)⁻¹ • (u ⟨M + k.1, by omega⟩ * (u ⟨M + k.1, by omega⟩)ᴴ)

/-- High-INR noise-subspace weight vector `w_ns = P_n C β` (Eq. (21)). -/
noncomputable def noiseSubspaceOptWeight {N : ℕ} (M : ℕ) (hMN : M ≤ N) (σ₀Sq : ℝ)
    (u : Fin N → Matrix (Fin N) (Fin 1) ℍ)
    (C : Matrix (Fin N) (Fin 2) ℍ) (β : Matrix (Fin 2) (Fin 1) ℍ) :
    Matrix (Fin N) (Fin 1) ℍ :=
  noiseSubspaceInvApprox M hMN σ₀Sq u * C * β

/-- Right-span expansion `w_ns = ∑_{n=M+1}^N u_n ρ_n` of `noiseSubspaceOptWeight` (Eq. (21)). -/
theorem noiseSubspaceOptWeight_eq_rightSpan {N : ℕ} (M : ℕ) (hMN : M ≤ N) (σ₀Sq : ℝ)
    (u : Fin N → Matrix (Fin N) (Fin 1) ℍ)
    (C : Matrix (Fin N) (Fin 2) ℍ) (β : Matrix (Fin 2) (Fin 1) ℍ) :
    noiseSubspaceOptWeight M hMN σ₀Sq u C β =
      ∑ k : Fin (N - M),
        u ⟨M + k.1, by omega⟩ *
          ((2 * σ₀Sq)⁻¹ • ((u ⟨M + k.1, by omega⟩)ᴴ * C * β)) := by
  simp only [noiseSubspaceOptWeight, noiseSubspaceInvApprox, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- **Exact Interference Annihilation in the Noise-Subspace Limit (Eq. (22))**:
for any interfering steering vector `b_m = ∑_{j=1}^M u_j c_j` in the right span of the `M`
interference eigenvectors, `w_nsᴴ b_m = 0`. -/
theorem noiseSubspaceOptWeight_mul_interferer_eq_zero {N : ℕ} (M : ℕ) (hMN : M ≤ N) (σ₀Sq : ℝ)
    {u : Fin N → Matrix (Fin N) (Fin 1) ℍ}
    (horth : ∀ k l : Fin N, (u k)ᴴ * u l = if k = l then 1 else 0)
    (C : Matrix (Fin N) (Fin 2) ℍ) (β : Matrix (Fin 2) (Fin 1) ℍ)
    (c : Fin M → Matrix (Fin 1) (Fin 1) ℍ) :
    (noiseSubspaceOptWeight M hMN σ₀Sq u C β)ᴴ *
      (∑ j : Fin M, u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)) * c j) = 0 := by
  rw [noiseSubspaceOptWeight_eq_rightSpan, Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : (⟨M + k.1, by omega⟩ : Fin N) ≠
      Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (u ⟨M + k.1, _⟩)ᴴ, horth _ _,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    Matrix.zero_mul, Matrix.mul_zero]

/-- **Exact Finite-INR Residual Interference Formula (Eq. (22))**:
for `R_{i+n} = ∑_{n=1}^N α_n u_n u_nᴴ` and `w_opt = R_{i+n}⁻¹ C β`, the inner product with any
interference steering vector `b_m = ∑_{j=1}^M u_j c_j` depends only on the `M` interference
eigenvalues `α_1, ..., α_M`. -/
theorem optWeight_mul_interferer_eq {N : ℕ} (M : ℕ) (hMN : M ≤ N)
    {α : Fin N → ℝ} (hα : ∀ n, α n ≠ 0)
    {u : Fin N → Matrix (Fin N) (Fin 1) ℍ}
    (horth : ∀ k l : Fin N, (u k)ᴴ * u l = if k = l then 1 else 0)
    (hcomp : ∑ n : Fin N, u n * (u n)ᴴ = 1)
    (C : Matrix (Fin N) (Fin 2) ℍ) (β : Matrix (Fin 2) (Fin 1) ℍ)
    (c : Fin M → Matrix (Fin 1) (Fin 1) ℍ) :
    ((spectralHermitianMat α u).rcInv * C * β)ᴴ *
      (∑ j : Fin M, u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)) * c j) =
    ∑ j : Fin M,
      (α (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)))⁻¹ •
        (βᴴ * Cᴴ * u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)) * c j) := by
  rw [(spectralHermitianMat_rcInv hα horth hcomp).2]
  simp only [spectralHermitianMat, Matrix.sum_mul, Matrix.smul_mul, Matrix.conjTranspose_sum]
  simp only [conjTranspose_real_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_congr rfl fun n _ ↦ Matrix.mul_sum _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ n : Fin N,
      ((α n)⁻¹ • (βᴴ * (Cᴴ * (u n * (u n)ᴴ)))) *
        (u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)) * c j) =
        if n = Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN) then
          (α (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)))⁻¹ •
            (βᴴ * Cᴴ * u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)) * c j)
        else 0 := by
    intro n
    rw [Matrix.smul_mul]
    have hassoc : βᴴ * (Cᴴ * (u n * (u n)ᴴ)) *
          (u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)) * c j) =
        βᴴ * Cᴴ * u n *
          ((u n)ᴴ * u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN))) * c j := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, horth n _]
    split_ifs with hni
    · subst hni; simp
    · simp
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **Quantitative Finite-INR Residual Norm Bound (Eq. (22))**:
`‖(w_optᴴ b_m)_{0,0}‖ ≤ ∑_{j=1}^M |α_j|⁻¹ ‖(βᴴ Cᴴ u_j)_{0,0}‖ ‖(c_j)_{0,0}‖`, tending to `0`
as the interference eigenvalues `α_j → ∞`. -/
theorem optWeight_mul_interferer_norm_le {N : ℕ} (M : ℕ) (hMN : M ≤ N)
    {α : Fin N → ℝ} (hα : ∀ n, α n ≠ 0)
    {u : Fin N → Matrix (Fin N) (Fin 1) ℍ}
    (horth : ∀ k l : Fin N, (u k)ᴴ * u l = if k = l then 1 else 0)
    (hcomp : ∑ n : Fin N, u n * (u n)ᴴ = 1)
    (C : Matrix (Fin N) (Fin 2) ℍ) (β : Matrix (Fin 2) (Fin 1) ℍ)
    (c : Fin M → Matrix (Fin 1) (Fin 1) ℍ) :
    ‖(((spectralHermitianMat α u).rcInv * C * β)ᴴ *
        (∑ j : Fin M, u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)) * c j)) 0 0‖ ≤
      ∑ j : Fin M,
        |(α (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN)))⁻¹| *
          ‖(βᴴ * Cᴴ * u (Fin.castLT j (Nat.lt_of_lt_of_le j.2 hMN))) 0 0‖ *
          ‖c j 0 0‖ := by
  rw [optWeight_mul_interferer_eq M hMN hα horth hcomp C β c, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one,
    norm_smul, Real.norm_eq_abs, norm_mul]
  exact le_of_eq (mul_assoc _ _ _).symm

/-- Real-valued multiplications for a single complex-SOI Q-Capon pass (Section III.C, line 306):
`(16/3)(N³ - N) + 16 N² + 16 (N² + N)`. -/
def qCaponSinglePassRealMults (N : ℚ) : ℚ :=
  (16 / 3) * (N ^ 3 - N) + 16 * N ^ 2 + 16 * (N ^ 2 + N)

/-- Real-valued multiplications for two-pass Q-Capon processing a quaternion SOI (Section III.C,
line 306). -/
def qCaponTwoPassRealMults (N : ℚ) : ℚ :=
  2 * qCaponSinglePassRealMults N

/-- Real-valued multiplications for the full Q-Capon beamformer (Section III.C, lines 308–310):
`(16/3)(N³ - N) + 32 N² + 64 N + 96 + 64 + 32 N`. -/
def fullQCaponRealMults (N : ℚ) : ℚ :=
  (16 / 3) * (N ^ 3 - N) + 32 * N ^ 2 + 96 * N + 160

theorem qCaponTwoPassRealMults_eq (N : ℚ) :
    qCaponTwoPassRealMults N = (32 / 3) * N ^ 3 + 64 * N ^ 2 + (64 / 3) * N := by
  simp only [qCaponTwoPassRealMults, qCaponSinglePassRealMults]
  ring

theorem fullQCaponRealMults_eq (N : ℚ) :
    fullQCaponRealMults N = (16 / 3) * N ^ 3 + 32 * N ^ 2 + (272 / 3) * N + 160 := by
  simp only [fullQCaponRealMults]
  ring

/-- **Strict Complexity Reduction (Section III.C)**: for every array with `N ≥ 7` sensors
(including the `N = 10` simulation array in Section IV), the full Q-Capon beamformer requires
strictly fewer real multiplications than two-pass Q-Capon. -/
theorem fullQCaponRealMults_lt_qCaponTwoPassRealMults {N : ℚ} (hN : 7 ≤ N) :
    fullQCaponRealMults N < qCaponTwoPassRealMults N := by
  rw [fullQCaponRealMults_eq, qCaponTwoPassRealMults_eq]
  have hdiff : ((32 / 3) * N ^ 3 + 64 * N ^ 2 + (64 / 3) * N) -
      ((16 / 3) * N ^ 3 + 32 * N ^ 2 + (272 / 3) * N + 160) =
      (16 / 3) * (N - 7) * (N ^ 2 + 13 * N + 78) + 2752 := by ring
  have h1 : 0 ≤ N - 7 := sub_nonneg.mpr hN
  have h2 : 0 ≤ N ^ 2 + 13 * N + 78 := by nlinarith
  have h3 : 0 ≤ (16 / 3 : ℚ) * (N - 7) * (N ^ 2 + 13 * N + 78) := by positivity
  linarith

/-- **Asymptotic Half-Complexity Limit (Section III.C, line 310)**:
as `N → ∞`, the ratio of real multiplications of the full Q-Capon beamformer to two-pass
Q-Capon converges to `1 / 2`. -/
theorem tendsto_complexity_ratio_half :
    Tendsto (fun N : ℕ ↦ (fullQCaponRealMults N : ℝ) / (qCaponTwoPassRealMults N : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have heq : (fun N : ℕ ↦ (fullQCaponRealMults N : ℝ) / (qCaponTwoPassRealMults N : ℝ)) =ᶠ[atTop]
      fun N : ℕ ↦ (1 / 2) *
        ((1 + 6 * ((N : ℝ)⁻¹) + 17 * ((N : ℝ)⁻¹) ^ 2 + 30 * ((N : ℝ)⁻¹) ^ 3) /
         (1 + 6 * ((N : ℝ)⁻¹) + 2 * ((N : ℝ)⁻¹) ^ 2)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    dsimp only
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum : (fullQCaponRealMults N : ℝ) =
        (16 / 3) * (N : ℝ) ^ 3 *
          (1 + 6 * ((N : ℝ)⁻¹) + 17 * ((N : ℝ)⁻¹) ^ 2 + 30 * ((N : ℝ)⁻¹) ^ 3) := by
      simp only [fullQCaponRealMults, Rat.cast_add, Rat.cast_mul, Rat.cast_sub,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat]
      field_simp [hNr]
      ring
    have hden : (qCaponTwoPassRealMults N : ℝ) =
        (32 / 3) * (N : ℝ) ^ 3 *
          (1 + 6 * ((N : ℝ)⁻¹) + 2 * ((N : ℝ)⁻¹) ^ 2) := by
      simp only [qCaponTwoPassRealMults, qCaponSinglePassRealMults, Rat.cast_add,
        Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div,
        Rat.cast_ofNat]
      field_simp [hNr]
      ring
    rw [hnum, hden]
    field_simp [hNr]
    ring
  rw [Filter.tendsto_congr' heq]
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum_lim : Tendsto
      (fun N : ℕ ↦ 1 + 6 * ((N : ℝ)⁻¹) + 17 * ((N : ℝ)⁻¹) ^ 2 + 30 * ((N : ℝ)⁻¹) ^ 3)
      atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds.add (hinv.const_mul 6)).add
      ((hinv.pow 2).const_mul 17)).add ((hinv.pow 3).const_mul 30))
  have hden_lim : Tendsto
      (fun N : ℕ ↦ 1 + 6 * ((N : ℝ)⁻¹) + 2 * ((N : ℝ)⁻¹) ^ 2)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.add (hinv.const_mul 6)).add ((hinv.pow 2).const_mul 2))
  simpa using (tendsto_const_nhds.mul (hnum_lim.div hden_lim one_ne_zero))

private lemma re_star_mul_self_eq (q : ℍ) :
    (star q * q).re = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp [sq]

private lemma re_star_mul_self_pos {q : ℍ} (hq : q ≠ 0) :
    0 < (star q * q).re := by
  rw [re_star_mul_self_eq]
  by_contra hle
  push Not at hle
  have h0 : q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI,
      sq_nonneg q.imJ, sq_nonneg q.imK]
  apply hq
  ext <;> simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]

/-- **Intended-Domain Non-Vacuity Witness**:
a concrete 2-sensor (`N = 2`) half-wavelength crossed-dipole ULA at `(θ, φ) = (π / 2, π / 6)` with
orthogonal polarizations `(γ₁, η₁) = (0, 0)`, `(γ₂, η₂) = (π / 2, 0)` and white quaternion
covariance `R = 1`, jointly satisfying `IsQuatHermitianPosDef R`, nonsingularity of
`Cᴴ R⁻¹ C = diag(2, 3 / 2)`, distortionless feasibility `w_optᴴ C = f`, and strictly positive
minimum output power `7 / 6`. -/
theorem exists_crossedDipole_capon_witness :
    let a := ulaSteeringVec 2 (1 / 2) (Real.pi / 2) (Real.pi / 6)
    let b₀₁ := compositeQuatSteering a
      (crossedDipolePolX (Real.pi / 2) (Real.pi / 6) 0 0)
      (crossedDipolePolY (Real.pi / 2) (Real.pi / 6) 0 0)
    let b₀₂ := compositeQuatSteering a
      (crossedDipolePolX (Real.pi / 2) (Real.pi / 6) (Real.pi / 2) 0)
      (crossedDipolePolY (Real.pi / 2) (Real.pi / 6) (Real.pi / 2) 0)
    let C := caponConstraintMat b₀₁ b₀₂
    let R : Matrix (Fin 2) (Fin 2) ℍ := 1
    IsQuatHermitianPosDef R ∧
      (Cᴴ * R.rcInv * C).IsRcNonsingular ∧
      (fullQCaponOptWeight R C caponResponseVec)ᴴ * C = caponResponseVec ∧
      (((fullQCaponOptWeight R C caponResponseVec)ᴴ * R *
        fullQCaponOptWeight R C caponResponseVec) 0 0).re = 7 / 6 := by
  intro a b₀₁ b₀₂ C R
  have ha0 : a 0 = 1 := ulaSteeringVec_zero 2 (1 / 2) (Real.pi / 2) (Real.pi / 6)
  have ha1 : a 1 = -Complex.I := by
    rw [show a 1 = ulaSteeringVec 2 (1 / 2) (Real.pi / 2) (Real.pi / 6) 1 from rfl,
      ulaSteeringVec_halfWavelength]
    simp only [Fin.val_one, Nat.cast_one, Real.sin_pi_div_two, Real.sin_pi_div_six]
    have harg : ((-(1 : ℝ) * Real.pi * 1 * (1 / 2) : ℝ) : ℂ) * Complex.I =
        (↑(-(Real.pi / 2)) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    simp
  have hb₀₁ : b₀₁ = Matrix.of fun n _ ↦ if n = 0 then (-1 : ℍ) else unitJ := by
    refine Matrix.ext fun n k ↦ ?_
    fin_cases k
    fin_cases n <;>
      ext <;> simp [b₀₁, compositeQuatSteering_apply, ha0, ha1, jSlice_components]
  have hb₀₂ : b₀₂ = Matrix.of fun n _ ↦
      if n = 0 then (Real.cos (Real.pi / 6)) • unitI else -(Real.cos (Real.pi / 6)) • unitK := by
    refine Matrix.ext fun n k ↦ ?_
    fin_cases k
    fin_cases n <;>
      ext <;> simp [b₀₂, compositeQuatSteering_apply, ha0, ha1, jSlice_components]
  have hC : C = Matrix.of fun n k ↦
      if n = 0 then (if k = 0 then (-1 : ℍ) else (Real.cos (Real.pi / 6)) • unitI)
      else (if k = 0 then unitJ else -(Real.cos (Real.pi / 6)) • unitK) := by
    refine Matrix.ext fun n k ↦ ?_
    fin_cases n <;> fin_cases k <;> simp [C, hb₀₁, hb₀₂]
  have hR_pd : IsQuatHermitianPosDef R := by
    refine ⟨Matrix.conjTranspose_one, fun v hv ↦ ?_⟩
    have hex : ∃ n : Fin 2, v n 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      refine Matrix.ext fun n k ↦ ?_
      fin_cases k
      exact hall n
    obtain ⟨n₀, hn₀⟩ := hex
    have hsum : ((vᴴ * R * v) 0 0).re =
        (star (v 0 0) * v 0 0).re + (star (v 1 0) * v 1 0).re := by
      simp [R, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : 0 ≤ (star (v 0 0) * v 0 0).re := by
      rw [re_star_mul_self_eq]; positivity
    have h1 : 0 ≤ (star (v 1 0) * v 1 0).re := by
      rw [re_star_mul_self_eq]; positivity
    have hpos0 := re_star_mul_self_pos hn₀
    rw [hsum]
    simp only [re_star_mul_self_eq] at h0 h1 hpos0 ⊢
    fin_cases n₀ <;> simp at hpos0 ⊢ <;> linarith
  have hRinv : R.rcInv = 1 := Matrix.rcInv_one
  let gram : Matrix (Fin 2) (Fin 2) ℍ :=
    Matrix.diagonal ![QuaternionAlgebra.coe (2 : ℝ), QuaternionAlgebra.coe (3 / 2 : ℝ)]
  let gramInv : Matrix (Fin 2) (Fin 2) ℍ :=
    Matrix.diagonal ![QuaternionAlgebra.coe (1 / 2 : ℝ), QuaternionAlgebra.coe (2 / 3 : ℝ)]
  have hGram : Cᴴ * R.rcInv * C = gram := by
    rw [hRinv, Matrix.mul_one]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      ext <;> simp [hC, gram, Matrix.mul_apply, Matrix.conjTranspose_apply,
        QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
        QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hGram_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular := by
    rw [hGram]
    refine ⟨gramInv, ?_, ?_⟩ <;>
    · rw [Matrix.rcMul_eq_mul, diag2_mul_diag2]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        ext <;> simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
          QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]
  have hGram_inv : (Cᴴ * R.rcInv * C).rcInv = gramInv := by
    symm
    refine Matrix.eq_rcInv_of_rcMul_eq_one ?_ ?_ <;>
    · rw [Matrix.rcMul_eq_mul, hGram, diag2_mul_diag2]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        ext <;> simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
          QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]
  refine ⟨hR_pd, hGram_ns,
    fullQCaponOptWeight_feasible hR_pd.hermitian hR_pd.isRcNonsingular C caponResponseVec hGram_ns,
    ?_⟩
  rw [fullQCapon_min_power hR_pd.hermitian hR_pd.isRcNonsingular hGram_ns, hGram_inv]
  simp [gramInv, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- **Formalization Note Counterexample 1 (Section II, Eqs. (7)–(8), lines 172–175)**:
factoring the complex steering entry `a = j` to the left as `a * (p_x + i * p_y)` does NOT equal
`a * p_x + i * a * p_y` when `p_y = 1`, because `i * j = -j * i ≠ j * i`. -/
theorem exists_eq8_left_factor_counterexample :
    ∃ (a pX pY : ℂ),
      jSlice a * (jSlice pX + unitI * jSlice pY) ≠
        jSlice (a * pX) + unitI * jSlice (a * pY) := by
  refine ⟨Complex.I, 0, 1, ?_⟩
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp [jSlice_components] at hk
  norm_num at hk

/-- **Formalization Note Counterexample 2 (Section III.B, Eq. (18), line 265)**:
using `(Cᴴ * R_{i+n} * C)⁻¹` instead of `(Cᴴ * R_{i+n}⁻¹ * C)⁻¹` in `β` fails to equal
`w_opt` even for `N = 2`, `R_{i+n} = 2 • I`, `Σ = I` (this declaration targets compiled
Eq. (18), line 265). -/
theorem exists_eq17_missing_inv_counterexample :
    let R_in : Matrix (Fin 2) (Fin 2) ℍ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)
    let C : Matrix (Fin 2) (Fin 2) ℍ := 1
    let f := caponResponseVec
    let R := R_in + C * (1 : Matrix (Fin 2) (Fin 2) ℍ) * Cᴴ
    fullQCaponOptWeight R C f ≠ R_in.rcInv * C * ((Cᴴ * R_in * C).rcInv * fᴴ) := by
  intro R_in C f R h
  have hRin_inv : R_in.rcInv =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
    symm
    refine Matrix.eq_rcInv_of_rcMul_eq_one ?_ ?_ <;>
    · rw [Matrix.rcMul_eq_mul]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> ext <;> simp [R_in]
  have hR_eq : R = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> ext <;> simp [R, R_in, C] <;> norm_num
  have hR_inv : R.rcInv =
      (3⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
    symm
    refine Matrix.eq_rcInv_of_rcMul_eq_one ?_ ?_ <;>
    · rw [Matrix.rcMul_eq_mul, hR_eq]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> ext <;> simp
  have hGram_inv : (R.rcInv).rcInv =
      (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
    symm
    refine Matrix.eq_rcInv_of_rcMul_eq_one ?_ ?_ <;>
    · rw [Matrix.rcMul_eq_mul, hR_inv]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> ext <;> simp
  have hC1 : Cᴴ * R_in * C = R_in := by simp [C]
  have hC2 : Cᴴ * R.rcInv * C = R.rcInv := by simp [C]
  rw [fullQCaponOptWeight_def, hC2, hC1, hGram_inv, hR_inv, hRin_inv] at h
  have h00 := congrArg QuaternionAlgebra.re (congr_fun (congr_fun h 0) 0)
  simp [C, f, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

end Papers.arxiv_1707_08207
