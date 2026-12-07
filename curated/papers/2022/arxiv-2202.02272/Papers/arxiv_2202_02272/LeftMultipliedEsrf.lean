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

public import Papers.arxiv_2202_02272.Defs
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Normalized Ensemble Anomalies, Localization, and Left-Multiplied ESRF

Section 2.5 deterministic ensemble square root filter (ESRF) update with Hadamard covariance
localization for `arXiv:2202.02272v1`:
1. Normalized ensemble perturbation matrix `normalizedAnomalyMatrix` ($N \ge 2$) and Hadamard
   Schur-product localized sample covariance `localizedEnsembleCov`.
2. Sakov–Bertino principal left-multiplied ESRF square-root transform `leftEsrfTransform` using
   symmetric positive-definite matrix square roots (`CFC.sqrt`) solely on observation space.
3. Full `leftEsrfStep` update with exact posterior mean, normalized anomaly update, and
   rank-deficient Kalman covariance update preservation
   (`ensembleCovarianceMatrix_leftEsrfStep_of_one`).

## Main declarations

* `Papers.arxiv_2202_02272.normalizedAnomalyMatrix`,
  `Papers.arxiv_2202_02272.localizedEnsembleCov`,
  `Papers.arxiv_2202_02272.leftEsrfTransform`,
  `Papers.arxiv_2202_02272.leftEsrfTransform_mul_self`,
  `Papers.arxiv_2202_02272.leftEsrfTransform_mul_cov_mul_transpose`,
  `Papers.arxiv_2202_02272.leftEsrfStep`,
  `Papers.arxiv_2202_02272.ensembleMean_leftEsrfStep`,
  `Papers.arxiv_2202_02272.normalizedAnomalyMatrix_leftEsrfStep`,
  `Papers.arxiv_2202_02272.ensembleCovarianceMatrix_leftEsrfStep_of_one`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`, Section 2.5,
  lines 437–459).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02272

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

/-! ### Normalized anomalies, covariance localization, and left-multiplied ESRF -/

section AnomaliesAndLocalization
variable {N : ℕ} {nx : Type*}

private lemma cast_sub_one_pos (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma sqrt_cast_sub_one_ne_zero (hN : 2 ≤ N) : Real.sqrt ((N : ℝ) - 1) ≠ 0 :=
  (Real.sqrt_pos.mpr (cast_sub_one_pos hN)).ne'

/-- Normalized ensemble perturbation matrix
$\mathbf{X} = (N - 1)^{-1/2}(\mathbf{E} - \overline{\mathbf{x}} \mathbf{1}^\top)$. -/
noncomputable def normalizedAnomalyMatrix (E : Fin N → nx → ℝ) : Matrix nx (Fin N) ℝ :=
  (Real.sqrt ((N : ℝ) - 1))⁻¹ • ensembleAnomalyMatrix E

/-- Definitional unfolding of `normalizedAnomalyMatrix`. -/
lemma normalizedAnomalyMatrix_def (E : Fin N → nx → ℝ) :
    normalizedAnomalyMatrix E = (Real.sqrt ((N : ℝ) - 1))⁻¹ • ensembleAnomalyMatrix E := by rfl

@[simp, grind =]
lemma normalizedAnomalyMatrix_apply (E : Fin N → nx → ℝ) (x : nx) (i : Fin N) :
    normalizedAnomalyMatrix E x i =
      (Real.sqrt ((N : ℝ) - 1))⁻¹ * (E i x - ensembleMean E x) := by
  rw [normalizedAnomalyMatrix_def, Matrix.smul_apply, smul_eq_mul, ensembleAnomalyMatrix_apply]

/-- For $N \ge 2$, $\mathbf{X}\mathbf{X}^\top$ equals `ensembleCovarianceMatrix`. -/
theorem normalizedAnomalyMatrix_mul_transpose (hN : 2 ≤ N) (E : Fin N → nx → ℝ) :
    normalizedAnomalyMatrix E * (normalizedAnomalyMatrix E)ᵀ = ensembleCovarianceMatrix E := by
  rw [normalizedAnomalyMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← mul_inv, Real.mul_self_sqrt (cast_sub_one_pos hN).le,
    ← ensembleCovarianceMatrix_def]

/-- Centering identity $\mathbf{X} \mathbf{1}_N = 0$ for `normalizedAnomalyMatrix` ($N \ge 2$). -/
theorem normalizedAnomalyMatrix_mulVec_ones (hN : 2 ≤ N) (E : Fin N → nx → ℝ) :
    normalizedAnomalyMatrix E *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
  rw [normalizedAnomalyMatrix_def, Matrix.smul_mulVec,
    ensembleAnomalyMatrix_mulVec_ones (by omega : 0 < N) E, smul_zero]

/-- Ensemble member reconstruction $\mathbf{E}_{i, x} = \overline{\mathbf{x}}_x +
(N - 1)^{1/2} \mathbf{X}_{x, i}$ ($N \ge 2$). -/
theorem ensemble_eq_ensembleMean_add_sqrt_mul_normalizedAnomalyMatrix (hN : 2 ≤ N)
    (E : Fin N → nx → ℝ) (i : Fin N) (x : nx) :
    E i x = ensembleMean E x + Real.sqrt ((N : ℝ) - 1) * normalizedAnomalyMatrix E x i := by
  rw [normalizedAnomalyMatrix_apply, ← mul_assoc,
    mul_inv_cancel₀ (sqrt_cast_sub_one_ne_zero hN), one_mul, add_sub_cancel]

/-- Hadamard-localized forecast sample covariance
$\mathbf{P}^{\mathrm{f}} = \bm{\rho} \odot (\mathbf{X}\mathbf{X}^\top)$. -/
noncomputable def localizedEnsembleCov (ρ : Matrix nx nx ℝ) (E : Fin N → nx → ℝ) :
    Matrix nx nx ℝ :=
  ρ ⊙ (normalizedAnomalyMatrix E * (normalizedAnomalyMatrix E)ᵀ)

/-- Definitional unfolding of `localizedEnsembleCov`. -/
lemma localizedEnsembleCov_def (ρ : Matrix nx nx ℝ) (E : Fin N → nx → ℝ) :
    localizedEnsembleCov ρ E =
      ρ ⊙ (normalizedAnomalyMatrix E * (normalizedAnomalyMatrix E)ᵀ) := by rfl

@[simp, grind =]
lemma localizedEnsembleCov_apply (ρ : Matrix nx nx ℝ) (E : Fin N → nx → ℝ) (x y : nx) :
    localizedEnsembleCov ρ E x y =
      ρ x y * (normalizedAnomalyMatrix E * (normalizedAnomalyMatrix E)ᵀ) x y := by rfl

/-- With all-ones localization, `localizedEnsembleCov` equals `ensembleCovarianceMatrix`
($N \ge 2$). -/
theorem localizedEnsembleCov_of_one (hN : 2 ≤ N) (E : Fin N → nx → ℝ) :
    localizedEnsembleCov (Matrix.of fun _ _ ↦ 1) E = ensembleCovarianceMatrix E := by
  ext x y
  rw [localizedEnsembleCov_apply, Matrix.of_apply, one_mul,
    normalizedAnomalyMatrix_mul_transpose hN E]

/-- Symmetry of `localizedEnsembleCov` when $\bm{\rho}$ is symmetric. -/
theorem isSymm_localizedEnsembleCov {ρ : Matrix nx nx ℝ} (hρ : ρ.IsSymm) (E : Fin N → nx → ℝ) :
    (localizedEnsembleCov ρ E).IsSymm := by
  ext x y
  have hρxy : ρ y x = ρ x y := congr_fun (congr_fun hρ x) y
  simp only [Matrix.transpose_apply, localizedEnsembleCov_apply, hρxy, Matrix.mul_apply]
  exact congrArg (ρ x y * ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- Schur-product positive semidefiniteness of `localizedEnsembleCov` when
$\bm{\rho} \succeq 0$. -/
theorem posSemidef_localizedEnsembleCov [Finite nx] {ρ : Matrix nx nx ℝ} (hρ : ρ.PosSemidef)
    (E : Fin N → nx → ℝ) : (localizedEnsembleCov ρ E).PosSemidef := by
  cases nonempty_fintype nx
  rw [localizedEnsembleCov_def]
  have hGram : (normalizedAnomalyMatrix E * (normalizedAnomalyMatrix E)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (normalizedAnomalyMatrix E)
  exact hρ.hadamard hGram

end AnomaliesAndLocalization

section LeftMultipliedEsrf
variable {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

private lemma esrf_inner_factors (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} {Pf : Matrix nx nx ℝ}
    (hP : Pf.PosSemidef) (hR : R.PosDef) :
    let sRe := (CFC.sqrt (kalmanInnovCov H R Pf))⁻¹
    let U := Pf * Hᵀ * sRe
    let V := sRe * H
    let D := (1 + CFC.sqrt (sRe * R * sRe))⁻¹
    sRe.IsSymm ∧ D.IsSymm ∧ U * V = kalmanFilterGain H R Pf * H ∧
      D + D - D * (V * U) * D = 1 := by
  intro sRe U V D
  set Re := kalmanInnovCov H R Pf; set W := CFC.sqrt (sRe * R * sRe)
  have hRe : Re.PosDef := posDef_kalmanInnovCov H hP hR
  have hsReEq : sRe = CFC.sqrt Re⁻¹ := hRe.posSemidef.inv_sqrt
  have hsReSymm : sRe.IsSymm := hsReEq ▸
    Matrix.isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg Re⁻¹).posSemidef.isHermitian
  have hsReSq : sRe * sRe = Re⁻¹ := hsReEq ▸ CFC.sqrt_mul_sqrt_self Re⁻¹ hRe.inv.posSemidef.nonneg
  have hSqrtSq : CFC.sqrt Re * CFC.sqrt Re = Re := CFC.sqrt_mul_sqrt_self Re hRe.posSemidef.nonneg
  have hSqrtDet : IsUnit (CFC.sqrt Re).det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul <| by
    rw [← Matrix.det_mul, hSqrtSq]; exact hRe.det_pos.ne')
  have hUV : U * V = kalmanFilterGain H R Pf * H := by
    dsimp only [U, V]
    rw [Matrix.mul_assoc (Pf * Hᵀ), ← Matrix.mul_assoc sRe sRe H, hsReSq, ← Matrix.mul_assoc,
      ← kalmanFilterGain_eq_mul_inv_kalmanInnovCov]
  have hMRPsd : (sRe * R * sRe).PosSemidef := by
    have h1 := hR.posSemidef.mul_mul_conjTranspose_same sRe
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsReSymm.eq] at h1
  have hWSq : W * W = sRe * R * sRe := CFC.sqrt_mul_sqrt_self (sRe * R * sRe) hMRPsd.nonneg
  have h1WPos : (1 + W).PosDef :=
    Matrix.PosDef.one.add_posSemidef (CFC.sqrt_nonneg (sRe * R * sRe)).posSemidef
  have h1WDet : IsUnit (1 + W).det := (Matrix.isUnit_iff_isUnit_det _).mp h1WPos.isUnit
  have hDSymm : D.IsSymm := by
    have h1WSymm : (1 + W).IsSymm := Matrix.isHermitian_iff_isSymm.mp h1WPos.isHermitian
    dsimp only [D]; rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, h1WSymm.eq]
  have hVU : V * U = (1 + W) * (1 - W) := by
    have hHPfH : H * Pf * Hᵀ = Re - R := by
      dsimp only [Re]; rw [kalmanInnovCov_def, add_sub_cancel_right]
    have hstep : sRe * Re * sRe = (sRe * CFC.sqrt Re) * (CFC.sqrt Re * sRe) := by
      calc sRe * Re * sRe = sRe * (CFC.sqrt Re * CFC.sqrt Re) * sRe :=
              congrArg (fun M ↦ sRe * M * sRe) hSqrtSq.symm
        _ = (sRe * CFC.sqrt Re) * (CFC.sqrt Re * sRe) := by simp only [Matrix.mul_assoc]
    calc V * U = sRe * (H * Pf * Hᵀ) * sRe := by dsimp only [U, V]; simp only [Matrix.mul_assoc]
      _ = sRe * Re * sRe - sRe * R * sRe := by rw [hHPfH, Matrix.mul_sub, Matrix.sub_mul]
      _ = 1 - W * W := by
          rw [hstep, Matrix.nonsing_inv_mul _ hSqrtDet, Matrix.mul_nonsing_inv _ hSqrtDet,
            Matrix.mul_one, hWSq]
      _ = (1 + W) * (1 - W) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  have hDVD : D * (V * U) * D = D - W * D := by
    rw [hVU, ← Matrix.mul_assoc D (1 + W), Matrix.nonsing_inv_mul (1 + W) h1WDet, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul]
  refine ⟨hsReSymm, hDSymm, hUV, ?_⟩
  calc D + D - D * (V * U) * D = D + W * D := by rw [hDVD]; abel
    _ = (1 + W) * D := by rw [Matrix.add_mul, Matrix.one_mul]
    _ = 1 := Matrix.mul_nonsing_inv (1 + W) h1WDet

variable [DecidableEq nx]

/-- Principal left square-root transform $\mathbf{T} = \mathbf{I} - \mathbf{P}^{\mathrm{f}}
\mathbf{H}^\top \mathbf{S}_{R_e}(\mathbf{I} + (\mathbf{S}_{R_e} \mathbf{R}
\mathbf{S}_{R_e})^{1/2})^{-1} \mathbf{S}_{R_e} \mathbf{H}$ with $\mathbf{S}_{R_e} =
(\mathbf{H}\mathbf{P}^{\mathrm{f}}\mathbf{H}^\top + \mathbf{R})^{-1/2}$, applying `CFC.sqrt`
exclusively to symmetric positive definite observation-space matrices. -/
noncomputable def leftEsrfTransform (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (Pf : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  let sRe := (CFC.sqrt (kalmanInnovCov H R Pf))⁻¹
  1 - (Pf * Hᵀ * sRe) * (1 + CFC.sqrt (sRe * R * sRe))⁻¹ * (sRe * H)

/-- Definitional unfolding of `leftEsrfTransform`. -/
lemma leftEsrfTransform_def (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (Pf : Matrix nx nx ℝ) :
    leftEsrfTransform H R Pf =
      let sRe := (CFC.sqrt (kalmanInnovCov H R Pf))⁻¹
      1 - (Pf * Hᵀ * sRe) * (1 + CFC.sqrt (sRe * R * sRe))⁻¹ * (sRe * H) := by rfl

/-- Exact matrix square-root identity $\mathbf{T}^2 = \mathbf{I} - \mathbf{K}\mathbf{H}$ for
`leftEsrfTransform` under $\mathbf{P}^{\mathrm{f}} \succeq 0$ and $\mathbf{R} \succ 0$. -/
theorem leftEsrfTransform_mul_self (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ}
    {Pf : Matrix nx nx ℝ} (hP : Pf.PosSemidef) (hR : R.PosDef) :
    leftEsrfTransform H R Pf * leftEsrfTransform H R Pf =
      1 - kalmanFilterGain H R Pf * H := by
  obtain ⟨_, _, hUV, hCancel⟩ := esrf_inner_factors H hP hR
  set sRe := (CFC.sqrt (kalmanInnovCov H R Pf))⁻¹
  set U := Pf * Hᵀ * sRe; set V := sRe * H; set D := (1 + CFC.sqrt (sRe * R * sRe))⁻¹
  rw [leftEsrfTransform_def]
  calc (1 - U * D * V) * (1 - U * D * V)
      = 1 - U * (D + D - D * (V * U) * D) * V := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    _ = 1 - kalmanFilterGain H R Pf * H := by rw [hCancel, Matrix.mul_one, hUV]

/-- Exact Kalman covariance update $\mathbf{T} \mathbf{P}^{\mathrm{f}} \mathbf{T}^\top =
(\mathbf{I} - \mathbf{K}\mathbf{H}) \mathbf{P}^{\mathrm{f}}$ for `leftEsrfTransform` under
arbitrary $\mathbf{P}^{\mathrm{f}} \succeq 0$ and $\mathbf{R} \succ 0$. -/
theorem leftEsrfTransform_mul_cov_mul_transpose (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ}
    {Pf : Matrix nx nx ℝ} (hP : Pf.PosSemidef) (hR : R.PosDef) :
    leftEsrfTransform H R Pf * Pf * (leftEsrfTransform H R Pf)ᵀ =
      kalmanMeasUpdateCov H R Pf := by
  obtain ⟨hsReSymm, hDSymm, hUV, hCancel⟩ := esrf_inner_factors H hP hR
  have hPSymm : Pf.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  set sRe := (CFC.sqrt (kalmanInnovCov H R Pf))⁻¹
  set U := Pf * Hᵀ * sRe; set V := sRe * H; set D := (1 + CFC.sqrt (sRe * R * sRe))⁻¹
  have hPfVt : Pf * Vᵀ = U := by
    dsimp only [U, V]; rw [Matrix.transpose_mul, hsReSymm.eq, ← Matrix.mul_assoc]
  have hVPf : V * Pf = Uᵀ := by
    dsimp only [U, V]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsReSymm.eq, hPSymm.eq, Matrix.mul_assoc]
  have hUtVt : Uᵀ * Vᵀ = V * U := by rw [← hVPf, Matrix.mul_assoc, hPfVt]
  have hUUt : U * Uᵀ = kalmanFilterGain H R Pf * H * Pf := by rw [← hVPf, ← Matrix.mul_assoc, hUV]
  have hTrans : (1 - U * D * V)ᵀ = 1 - Vᵀ * D * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul (U * D) V,
      Matrix.transpose_mul U D, hDSymm.eq, Matrix.mul_assoc]
  rw [leftEsrfTransform_def, hTrans]
  calc (1 - U * D * V) * Pf * (1 - Vᵀ * D * Uᵀ)
      = (Pf - U * D * Uᵀ) * (1 - Vᵀ * D * Uᵀ) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVPf]
    _ = Pf - U * (D + D - D * (V * U) * D) * Uᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add,
            Matrix.add_mul, ← Matrix.mul_assoc, hPfVt]
          simp only [Matrix.mul_assoc, hUtVt]; abel
    _ = kalmanMeasUpdateCov H R Pf := by
          rw [hCancel, Matrix.mul_one, hUUt, ← kalmanMeasUpdateCov_eq_sub]

/-- Deterministic left-multiplied ESRF step with Hadamard covariance localization $\bm{\rho}$,
mapping $\mathbf{E}^{\mathrm{f}}$ to $\overline{\mathbf{x}}^{\mathrm{a}} \mathbf{1}^\top +
(N - 1)^{1/2} \mathbf{T} \mathbf{X}$. -/
noncomputable def leftEsrfStep (ρ : Matrix nx nx ℝ) (Ef : Fin N → nx → ℝ) (y : ny → ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (i : Fin N) (x : nx) : ℝ :=
  let Pf := localizedEnsembleCov ρ Ef; let xfBar := ensembleMean Ef
  (xfBar + kalmanFilterGain H R Pf *ᵥ (y - H *ᵥ xfBar)) x +
    Real.sqrt ((N : ℝ) - 1) * (leftEsrfTransform H R Pf * normalizedAnomalyMatrix Ef) x i

@[simp, grind =]
lemma leftEsrfStep_apply (ρ : Matrix nx nx ℝ) (Ef : Fin N → nx → ℝ) (y : ny → ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (i : Fin N) (x : nx) :
    leftEsrfStep ρ Ef y R H i x =
      (ensembleMean Ef + kalmanFilterGain H R (localizedEnsembleCov ρ Ef) *ᵥ
        (y - H *ᵥ ensembleMean Ef)) x +
      Real.sqrt ((N : ℝ) - 1) *
        (leftEsrfTransform H R (localizedEnsembleCov ρ Ef) *
          normalizedAnomalyMatrix Ef) x i := by rfl

/-- Exact posterior ensemble mean of `leftEsrfStep` ($N \ge 2$). -/
theorem ensembleMean_leftEsrfStep (hN : 2 ≤ N) (ρ : Matrix nx nx ℝ) (Ef : Fin N → nx → ℝ)
    (y : ny → ℝ) (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) :
    ensembleMean (leftEsrfStep ρ Ef y R H) =
      ensembleMean Ef + kalmanFilterGain H R (localizedEnsembleCov ρ Ef) *ᵥ
        (y - H *ᵥ ensembleMean Ef) := by
  have hTX1 : (leftEsrfTransform H R (localizedEnsembleCov ρ Ef) *
      normalizedAnomalyMatrix Ef) *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, normalizedAnomalyMatrix_mulVec_ones hN Ef, Matrix.mulVec_zero]
  ext x
  have hsum : ∑ i : Fin N, (leftEsrfTransform H R (localizedEnsembleCov ρ Ef) *
      normalizedAnomalyMatrix Ef) x i = 0 := by
    have hx := congr_fun hTX1 x
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hx; exact hx
  rw [ensembleMean_apply]
  simp only [leftEsrfStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, mul_zero, add_zero, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : N ≠ 0)), one_mul]

/-- Exact posterior normalized anomaly update $\mathbf{X}^{\mathrm{a}} = \mathbf{T} \mathbf{X}$
under `leftEsrfStep` ($N \ge 2$). -/
theorem normalizedAnomalyMatrix_leftEsrfStep (hN : 2 ≤ N) (ρ : Matrix nx nx ℝ)
    (Ef : Fin N → nx → ℝ) (y : ny → ℝ) (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) :
    normalizedAnomalyMatrix (leftEsrfStep ρ Ef y R H) =
      leftEsrfTransform H R (localizedEnsembleCov ρ Ef) * normalizedAnomalyMatrix Ef := by
  ext x i
  rw [normalizedAnomalyMatrix_apply, ensembleMean_leftEsrfStep hN ρ Ef y R H, leftEsrfStep_apply,
    add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ (sqrt_cast_sub_one_ne_zero hN), one_mul]

/-- Unlocalized (`ρ = Matrix.of fun _ _ ↦ 1`) `leftEsrfStep` reproduces the exact Kalman posterior
sample covariance `kalmanMeasUpdateCov H R (ensembleCovarianceMatrix Ef)` for $N \ge 2$ and
$\mathbf{R} \succ 0$, including rank-deficient ensembles ($N \le |\mathrm{nx}|$). -/
theorem ensembleCovarianceMatrix_leftEsrfStep_of_one (hN : 2 ≤ N) (Ef : Fin N → nx → ℝ)
    (y : ny → ℝ) {R : Matrix ny ny ℝ} (hR : R.PosDef) (H : Matrix ny nx ℝ) :
    ensembleCovarianceMatrix (leftEsrfStep (Matrix.of fun _ _ ↦ 1) Ef y R H) =
      kalmanMeasUpdateCov H R (ensembleCovarianceMatrix Ef) := by
  rw [← normalizedAnomalyMatrix_mul_transpose hN, normalizedAnomalyMatrix_leftEsrfStep hN,
    localizedEnsembleCov_of_one hN Ef, Matrix.transpose_mul,
    Matrix.mul_assoc (leftEsrfTransform H R (ensembleCovarianceMatrix Ef))
      (normalizedAnomalyMatrix Ef),
    ← Matrix.mul_assoc (normalizedAnomalyMatrix Ef), normalizedAnomalyMatrix_mul_transpose hN Ef,
    ← Matrix.mul_assoc]
  exact leftEsrfTransform_mul_cov_mul_transpose H (posSemidef_ensembleCovarianceMatrix hN Ef) hR

end LeftMultipliedEsrf

end Papers.arxiv_2202_02272
