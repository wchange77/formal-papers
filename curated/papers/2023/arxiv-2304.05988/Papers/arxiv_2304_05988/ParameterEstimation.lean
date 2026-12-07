module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Online Parameter Estimation for Dynamic Range-Bearing Localization

Formalizes the variance and von Mises–Fisher concentration parameter estimators from Section 5 and
Algorithm 2 (`ML_DynRangeBearing.tex`, `arXiv:2304.05988v2`):

1. **Sample and online residual variance estimators**: bridges between canonical upstream
   `ProbabilityTheory.sampleMean` / `ProbabilityTheory.centeredL2Norm` (Eq. `(19)`) and
   both the Algorithm 2 online residual variance `residualVarEst` (`1 / t` divisor) and the
   Section 5.1 Bessel-denominator variant `residualVarEstBessel` (`1 / (t - 1)` divisor), with
   nonnegativity, constant-input vanishing, `residualVarEst < residualVarEstBessel`, and the
   online cumulative recurrence for Algorithm 2.
2. **Von Mises–Fisher concentration estimator**: `vmfMeanResultantLength` ($\bar{\gamma}$) and the
   Banerjee–Dhillon–Ghosh–Sra concentration estimator `vmfKappaEst`, with closed-ball bounds,
   positivity, linear lower bound $p \bar{\gamma} \le \hat{\varkappa}$, strict monotonicity on
   $[0, 1)$ for $p \ge 2$, and divergence to $+\infty$ as $\bar{\gamma} \uparrow 1$.
3. **Normalized directional residuals and the unnormalized velocity discrepancy**: `unitDiff`,
   `bearingResidMeanNorm`, `velResidMeanNorm`, and `unnormalizedVelMeanNorm`, proving the exact
   saturation characterization for unit residuals and explicit counterexamples where unnormalized
   unit-vector differences reach $\bar{\gamma}_i \ge 1$ and negative $\hat{\varkappa}_i$.
4. **Holoborodko central finite-difference velocity estimator and Algorithm 2 updates**:
   `centralDiffVel` (`ℤ`-indexed) and `centralDiffVelNat` (`ℕ`-indexed for $t \ge 7$), exactness
   on constant, linear, and quadratic trajectories (yielding the exact velocity at $t - 4$), and
   the causal speed, direction, variance (`estVelVar` and `estVelVarBessel`), and concentration
   updates `estVelSpeed`, `estVelDir`, `estVelMeanNorm`, and `estVelKappa`.

## Main declarations

* `Papers.arxiv_2304_05988.residualVarEst`,
  `Papers.arxiv_2304_05988.residualVarEst_succ_mul`,
  `Papers.arxiv_2304_05988.residualVarEst_eq_centeredL2Norm_sq_div_add_sq_sampleMean`,
  `Papers.arxiv_2304_05988.residualVarEst_eq_centeredL2Norm_sq_div_bessel_add_sq_sampleMean`,
  `Papers.arxiv_2304_05988.centeredL2Norm_sq_div_bessel_mul_le_residualVarEst`,
  `Papers.arxiv_2304_05988.residualVarEstBessel`,
  `Papers.arxiv_2304_05988.residualVarEstBessel_eq_mul_residualVarEst`,
  `Papers.arxiv_2304_05988.residualVarEst_lt_residualVarEstBessel`,
  `Papers.arxiv_2304_05988.residualVarEstBessel_eq_centeredL2Norm_sq_div_add_mul_sq_sampleMean`.
* `Papers.arxiv_2304_05988.vmfMeanResultantLength`, `Papers.arxiv_2304_05988.vmfKappaEst`,
  `Papers.arxiv_2304_05988.vmfKappaEst_ge_mul`,
  `Papers.arxiv_2304_05988.vmfKappaEst_strictMonoOn`,
  `Papers.arxiv_2304_05988.tendsto_vmfKappaEst_atTop`.
* `Papers.arxiv_2304_05988.unitDiff`, `Papers.arxiv_2304_05988.bearingResidMeanNorm`,
  `Papers.arxiv_2304_05988.bearingResidMeanNorm_le_one`,
  `Papers.arxiv_2304_05988.bearingResidMeanNorm_lt_one_of_ne`,
  `Papers.arxiv_2304_05988.bearingResidMeanNorm_eq_one_iff`,
  `Papers.arxiv_2304_05988.velResidMeanNorm`, `Papers.arxiv_2304_05988.unnormalizedVelMeanNorm`,
  `Papers.arxiv_2304_05988.exists_unnormalizedVelMeanNorm_gt_one`,
  `Papers.arxiv_2304_05988.exists_unnormalizedVelMeanNorm_eq_one`,
  `Papers.arxiv_2304_05988.exists_unnormalizedVelMeanNorm_neg_kappa`.
* `Papers.arxiv_2304_05988.centralDiffVel`, `Papers.arxiv_2304_05988.centralDiffVelNat`,
  `Papers.arxiv_2304_05988.centralDiffVel_const`,
  `Papers.arxiv_2304_05988.centralDiffVel_linear`,
  `Papers.arxiv_2304_05988.centralDiffVel_quadratic`,
  `Papers.arxiv_2304_05988.centralDiffVelNat_eq_centralDiffVel`.
* `Papers.arxiv_2304_05988.estVelSpeed`, `Papers.arxiv_2304_05988.estVelDir`,
  `Papers.arxiv_2304_05988.estVelVar`, `Papers.arxiv_2304_05988.estVelVarBessel`,
  `Papers.arxiv_2304_05988.estVelVarBessel_eq_mul_estVelVar`,
  `Papers.arxiv_2304_05988.estVelVar_lt_estVelVarBessel`,
  `Papers.arxiv_2304_05988.estVelMeanNorm`, `Papers.arxiv_2304_05988.estVelKappa`.

## Source correspondence

`ML_DynRangeBearing.tex` (`arXiv:2304.05988v2`):
* Section 5 (`\label{sec:parameters}`, lines 363–380):
  - Eq. `(19)` `\eqref{variance_estimate}` (line 372): modeled directly by upstream
    `ProbabilityTheory.sampleMean` and `ProbabilityTheory.centeredL2Norm`
    (`PaperLib.Statistics.Clustering.Standardization`), bridged to `residualVarEst` and
    `residualVarEstBessel` via `residualVarEst_eq_centeredL2Norm_sq_div_add_sq_sampleMean`,
    `residualVarEst_eq_centeredL2Norm_sq_div_bessel_add_sq_sampleMean`, and
    `residualVarEstBessel_eq_centeredL2Norm_sq_div_add_mul_sq_sampleMean`.
  - Eq. `(20)` `\eqref{kappa_estimate}` (line 377): `vmfMeanResultantLength`, `vmfKappaEst`,
    `vmfMeanResultantLength_le_one`, `vmfKappaEst_nonneg`, `vmfKappaEst_pos`,
    `vmfKappaEst_ge_mul`, `vmfKappaEst_strictMonoOn`, `tendsto_vmfKappaEst_atTop`.
* Section 5.1 (lines 382–410):
  - Bessel-denominator `\frac{1}{t-1}` distance and speed variance formulas (lines 392, 404):
    `residualVarEstBessel`, `residualVarEstBessel_zero`, `residualVarEstBessel_one`,
    `residualVarEstBessel_nonneg`, `residualVarEstBessel_eq_mul_residualVarEst`,
    `residualVarEst_lt_residualVarEstBessel`, `estVelVarBessel`,
    `estVelVarBessel_eq_zero_of_le_seven`, `estVelVarBessel_nonneg`,
    `estVelVarBessel_eq_mul_estVelVar`, `estVelVar_lt_estVelVarBessel`.
  - Normalized bearing residual direction, Eq. `(21)` (line 395): `unitDiff`,
    `norm_unitDiff_le_one`, `norm_unitDiff_eq_one`, `bearingResidMeanNorm`,
    `bearingResidMeanNorm_le_one`, `bearingResidMeanNorm_lt_one_of_ne`,
    `bearingResidMeanNorm_eq_one_iff`.
  - Holoborodko central finite difference velocity estimator, Eq. `(22)` (line 400):
    `centralDiffVel`, `centralDiffVel_const`, `centralDiffVel_linear`,
    `centralDiffVel_quadratic`.
  - Normalized vs. unnormalized velocity heading mean norm `\bar{\gamma}_i(t)` (line 406):
    `velResidMeanNorm`, `unnormalizedVelMeanNorm`, `exists_unnormalizedVelMeanNorm_gt_one`,
    `exists_unnormalizedVelMeanNorm_eq_one`, `exists_unnormalizedVelMeanNorm_neg_kappa`.
* Appendix C (`\label{appendix_B}`, Algorithm 2 `\label{alg:ALGEstimation}`, lines 762–827):
  - Online `1 / t` variance recurrences and normalized bearing updates (lines 801–804, 808–811):
    `residualVarEst`, `residualVarEst_nonneg`, `residualVarEst_eq_zero_of_eq`,
    `residualVarEst_eq_zero_iff`, `residualVarEst_succ_mul`, `residualVarEst_succ`,
    `bearingResidMeanNorm`, `vmfKappaEst`.
  - Causal velocity estimator and parameter updates (lines 813–820): `centralDiffVelNat`,
    `centralDiffVelNat_eq_centralDiffVel`, `estVelSpeed`, `estVelDir`, `estVelVar`,
    `estVelMeanNorm`, `estVelKappa`.

## Formalization notes

* **Bessel-denominator vs. `1 / t` variance divisor (Section 5.1 lines 392, 404 vs. Algorithm 2
  lines 802, 809, 818)**: Section 5.1 defines `\hat{\sigma}_{ij}^2(t)` (line 392) and
  `\hat{\sigma}_i^2(t)` (line 404) with the Bessel divisor `1 / (t - 1)` (`residualVarEstBessel`,
  `estVelVarBessel`), whereas Algorithm 2 updates `\hat{\sigma}_{ij}^2(t+1)`,
  `\hat{\varsigma}_{ik}^2(t+1)`, and `\hat{\sigma}_i^2(t+1)` with divisor `1 / t`
  (`residualVarEst`, `estVelVar`) at lines 802, 809, and 818. At `t = 1`, `1 / (t - 1)` divides
  by `0` (`residualVarEstBessel_one`, `estVelVarBessel_eq_zero_of_le_seven`), and for any `t ≥ 2`
  with a nonzero residual (`t ≥ 8` for velocity speeds), there is a strict gap
  `residualVarEst < residualVarEstBessel` (`residualVarEst_lt_residualVarEstBessel`) and
  `estVelVar < estVelVarBessel` (`estVelVar_lt_estVelVarBessel`), scaled by `t / (t - 1)`
  (`residualVarEstBessel_eq_mul_residualVarEst`, `estVelVarBessel_eq_mul_estVelVar`).
* **Unnormalized velocity heading residuals (Section 5.1 line 406, Algorithm 2 line 817)**:
  Unlike the normalized bearing residual sums in Section 5.1 line 395 (Eq. `(21)`) and Algorithm 2
  lines 801, 808, the velocity heading residual sum uses the unnormalized differences
  `v_i(τ) - vHat_i(τ)`. For unit vectors `v_i(τ), vHat_i(τ)`, the mean norm
  `unnormalizedVelMeanNorm` can attain `1` (the singularity of `vmfKappaEst`) or exceed `1` up to
  `2` (`exists_unnormalizedVelMeanNorm_gt_one`), yielding negative concentration estimates
  `vmfKappaEst p rBar < 0` for `p ≥ 3` (`exists_unnormalizedVelMeanNorm_neg_kappa`). Using
  `unitDiff` (`velResidMeanNorm`, `estVelMeanNorm`) restores `[0, 1]` bounds.
* **Coincidence division and alignment boundary (Section 5.1 lines 388, 395; Algorithm 2 lines
  800–801, 807–808)**: When `u(τ) = uHat(τ)`, the normalized residual `(u - uHat) / ‖u - uHat‖`
  has zero denominator; `unitDiff` defaults to `0` (`0⁻¹ • 0 = 0`). When all residuals over `1..t`
  are nonzero and share a common unit direction, `bearingResidMeanNorm` equals `1`
  (`bearingResidMeanNorm_eq_one_iff`), hitting the pole of `vmfKappaEst`.
* **Time lag and sample-count divisor in velocity estimation (Section 5.1 lines 400–406,
  Algorithm 2 lines 813–820)**: `centralDiffVel` evaluates the exact velocity at the lagged
  midpoint `t - 4` (`centralDiffVel_quadratic`), whereas Algorithm 2 compares against `V_i(t)`
  and `v_i(t)` at time `t`. Moreover, Algorithm 2 accumulates velocity residuals only for `t > 7`
  (`t - 7` samples) while dividing by `t` rather than `t - 7`, which causes `estVelMeanNorm` to
  remain strictly below `1` for all finite `t` (`estVelMeanNorm_lt_one`) while scaling finite-time
  estimates by `(t - 7) / t`.
-/

public section

namespace Papers.arxiv_2304_05988

/-! ### 1. Online Residual Variance and Bessel-Corrected Variance Bridge -/

section OnlineResidualVariance

/-- Online residual variance estimate over time steps `1..t`. -/
noncomputable def residualVarEst (r rHat : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ τ ∈ Finset.Icc 1 t, (r τ - rHat τ) ^ 2) / t

/-- Definitional unfolding of `residualVarEst`. -/
theorem residualVarEst_def (r rHat : ℕ → ℝ) (t : ℕ) :
    residualVarEst r rHat t = (∑ τ ∈ Finset.Icc 1 t, (r τ - rHat τ) ^ 2) / t := by rfl

/-- At `t = 0`, the online residual variance estimate is `0`. -/
@[simp] theorem residualVarEst_zero (r rHat : ℕ → ℝ) :
    residualVarEst r rHat 0 = 0 := by
  simp [residualVarEst_def]

/-- The online residual variance estimate is always nonnegative. -/
theorem residualVarEst_nonneg (r rHat : ℕ → ℝ) (t : ℕ) :
    0 ≤ residualVarEst r rHat t := by
  rw [residualVarEst_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg t)

/-- If estimated values agree with observations on `1..t`, `residualVarEst` is `0`. -/
theorem residualVarEst_eq_zero_of_eq {r rHat : ℕ → ℝ} {t : ℕ}
    (h : ∀ τ ∈ Finset.Icc 1 t, r τ = rHat τ) :
    residualVarEst r rHat t = 0 := by
  rw [residualVarEst_def]
  have hsum : ∑ τ ∈ Finset.Icc 1 t, (r τ - rHat τ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun τ hτ ↦ by rw [h τ hτ, sub_self, sq_eq_zero_iff]
  rw [hsum, zero_div]

/-- For `1 ≤ t`, the online residual variance estimate vanishes if and only if all residuals on
`1..t` vanish. -/
theorem residualVarEst_eq_zero_iff {r rHat : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    residualVarEst r rHat t = 0 ↔ ∀ τ ∈ Finset.Icc 1 t, r τ = rHat τ := by
  refine ⟨fun h τ hτ ↦ ?_, residualVarEst_eq_zero_of_eq⟩
  rw [residualVarEst_def] at h
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ k ∈ Finset.Icc 1 t, (r k - rHat k) ^ 2 = 0 :=
    (div_eq_zero_iff.mp h).resolve_right ht0
  have hsq : (r τ - rHat τ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum τ hτ
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Online cumulative sum recurrence for `residualVarEst`. -/
theorem residualVarEst_succ_mul (r rHat : ℕ → ℝ) (t : ℕ) :
    ((t + 1 : ℕ) : ℝ) * residualVarEst r rHat (t + 1) =
      (t : ℝ) * residualVarEst r rHat t + (r (t + 1) - rHat (t + 1)) ^ 2 := by
  rw [residualVarEst_def, residualVarEst_def]
  have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  rw [mul_div_cancel₀ _ ht1, Finset.sum_Icc_succ_top (by omega)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ ht0]

/-- Explicit online update formula for `residualVarEst` at step `t + 1`. -/
theorem residualVarEst_succ (r rHat : ℕ → ℝ) (t : ℕ) :
    residualVarEst r rHat (t + 1) =
      ((t : ℝ) * residualVarEst r rHat t + (r (t + 1) - rHat (t + 1)) ^ 2) /
        ((t + 1 : ℕ) : ℝ) := by
  have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  exact eq_div_of_mul_eq ht1 (by rw [mul_comm, residualVarEst_succ_mul])

/-- For every `t : ℕ`, `residualVarEst r rHat t` decomposes into the normalized squared centered
L2 norm `ProbabilityTheory.centeredL2Norm _ ^ 2 / t` plus the squared
`ProbabilityTheory.sampleMean` of the residuals `r (τ + 1) - rHat (τ + 1)`. -/
theorem residualVarEst_eq_centeredL2Norm_sq_div_add_sq_sampleMean (r rHat : ℕ → ℝ) (t : ℕ) :
    residualVarEst r rHat t =
      ProbabilityTheory.centeredL2Norm (fun τ : Fin t ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 / t +
        ProbabilityTheory.sampleMean (fun τ : Fin t ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 := by
  let res : Fin t → ℝ := fun τ ↦ r (τ.1 + 1) - rHat (τ.1 + 1)
  change residualVarEst r rHat t =
    ProbabilityTheory.centeredL2Norm res ^ 2 / t + ProbabilityTheory.sampleMean res ^ 2
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [res, ProbabilityTheory.sampleMean_apply]
  · have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hsum_sq :
        ∑ τ ∈ Finset.Icc 1 t, (r τ - rHat τ) ^ 2 = ∑ τ : Fin t, res τ ^ 2 := by
      refine (Finset.sum_bij (fun (τ : Fin t) _ ↦ τ.1 + 1)
        (fun τ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a _ b _ h ↦ Fin.ext (by omega))
        (fun b hb ↦ ⟨⟨b - 1, by rw [Finset.mem_Icc] at hb; omega⟩, Finset.mem_univ _,
          by rw [Finset.mem_Icc] at hb; simp; omega⟩)
        (fun _ _ ↦ rfl)).symm
    have hmean_mul : (t : ℝ) * ProbabilityTheory.sampleMean res = ∑ τ : Fin t, res τ := by
      rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
      exact mul_div_cancel₀ _ ht0
    have hsum_center :
        ProbabilityTheory.centeredL2Norm res ^ 2 =
          ∑ τ : Fin t, res τ ^ 2 - (t : ℝ) * ProbabilityTheory.sampleMean res ^ 2 := by
      rw [← ProbabilityTheory.sum_sq_centerVec res]
      have hexpand :
          ∑ τ : Fin t, ProbabilityTheory.centerVec res τ ^ 2 =
            ∑ τ : Fin t, (res τ ^ 2 - 2 * ProbabilityTheory.sampleMean res * res τ +
              ProbabilityTheory.sampleMean res ^ 2) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [ProbabilityTheory.centerVec_apply]
        ring
      rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← hmean_mul]
      ring
    rw [residualVarEst_def, hsum_sq, hsum_center, sub_div,
      mul_div_cancel_left₀ _ ht0, sub_add_cancel]

/-- For every `t : ℕ`, `residualVarEst r rHat t` decomposes into the scaled Bessel-normalized
squared centered L2 norm `((t - 1) / t) * (ProbabilityTheory.centeredL2Norm _ ^ 2 / (t - 1))`
plus the squared `ProbabilityTheory.sampleMean` of the residuals `r (τ + 1) - rHat (τ + 1)`. -/
theorem residualVarEst_eq_centeredL2Norm_sq_div_bessel_add_sq_sampleMean
    (r rHat : ℕ → ℝ) (t : ℕ) :
    residualVarEst r rHat t =
      (((t : ℝ) - 1) / t) *
          (ProbabilityTheory.centeredL2Norm
              (fun τ : Fin t ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 /
            ((t : ℝ) - 1)) +
        ProbabilityTheory.sampleMean
          (fun τ : Fin t ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 := by
  let res : Fin t → ℝ := fun τ ↦ r (τ.1 + 1) - rHat (τ.1 + 1)
  change residualVarEst r rHat t =
    (((t : ℝ) - 1) / t) * (ProbabilityTheory.centeredL2Norm res ^ 2 / ((t : ℝ) - 1)) +
      ProbabilityTheory.sampleMean res ^ 2
  rw [residualVarEst_eq_centeredL2Norm_sq_div_add_sq_sampleMean]
  change ProbabilityTheory.centeredL2Norm res ^ 2 / t + ProbabilityTheory.sampleMean res ^ 2 = _
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
  · have ht : t = 0 := by omega
    subst ht
    simp [res]
  · have hzero : ProbabilityTheory.centeredL2Norm res = 0 :=
      (ProbabilityTheory.centeredL2Norm_eq_zero_iff_const res).mpr fun i j ↦
        by rw [Subsingleton.elim i j]
    rw [hzero]
    simp
  · have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht1 : (t : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : t ≠ 1))
    congr 1
    field_simp

/-- The scaled Bessel-normalized squared centered L2 norm
`((t - 1) / t) * (ProbabilityTheory.centeredL2Norm _ ^ 2 / (t - 1))` of the residuals on
`1..t` never exceeds the online residual variance `residualVarEst r rHat t`. -/
theorem centeredL2Norm_sq_div_bessel_mul_le_residualVarEst (r rHat : ℕ → ℝ) (t : ℕ) :
    (((t : ℝ) - 1) / t) *
        (ProbabilityTheory.centeredL2Norm
            (fun τ : Fin t ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 /
          ((t : ℝ) - 1)) ≤
      residualVarEst r rHat t := by
  rw [residualVarEst_eq_centeredL2Norm_sq_div_bessel_add_sq_sampleMean]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Bessel-denominator (`1 / (t - 1)`) residual variance estimate over time steps `1..t`
(Section 5.1, defaulting to `0` at `t = 0` and `t = 1`). -/
noncomputable def residualVarEstBessel (r rHat : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ τ ∈ Finset.Icc 1 t, (r τ - rHat τ) ^ 2) / ((t : ℝ) - 1)

/-- Definitional unfolding of `residualVarEstBessel`. -/
theorem residualVarEstBessel_def (r rHat : ℕ → ℝ) (t : ℕ) :
    residualVarEstBessel r rHat t =
      (∑ τ ∈ Finset.Icc 1 t, (r τ - rHat τ) ^ 2) / ((t : ℝ) - 1) := by rfl

/-- At `t = 0`, `residualVarEstBessel` is `0`. -/
@[simp] theorem residualVarEstBessel_zero (r rHat : ℕ → ℝ) :
    residualVarEstBessel r rHat 0 = 0 := by
  rw [residualVarEstBessel_def, Finset.Icc_eq_empty (by omega)]
  simp

/-- At `t = 1`, `residualVarEstBessel` evaluates to `0` by Lean's division-by-zero convention. -/
@[simp] theorem residualVarEstBessel_one (r rHat : ℕ → ℝ) :
    residualVarEstBessel r rHat 1 = 0 := by
  rw [residualVarEstBessel_def]
  simp

/-- The Bessel-denominator residual variance estimate is always nonnegative. -/
theorem residualVarEstBessel_nonneg (r rHat : ℕ → ℝ) (t : ℕ) :
    0 ≤ residualVarEstBessel r rHat t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [residualVarEstBessel_def]
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
      linarith
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ht1

/-- Exact scaling relation between `residualVarEstBessel` (`1 / (t - 1)`) and `residualVarEst`
(`1 / t`). -/
theorem residualVarEstBessel_eq_mul_residualVarEst (r rHat : ℕ → ℝ) (t : ℕ) :
    residualVarEstBessel r rHat t = ((t : ℝ) / ((t : ℝ) - 1)) * residualVarEst r rHat t := by
  rw [residualVarEstBessel_def, residualVarEst_def]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Finset.Icc_eq_empty (by omega)]
    simp
  · have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    exact (div_mul_div_cancel₀' ht0 ((t : ℝ) - 1) _).symm

/-- For `2 ≤ t`, any nonzero residual on `1..t` makes `residualVarEst` strictly smaller than
`residualVarEstBessel`. -/
theorem residualVarEst_lt_residualVarEstBessel {r rHat : ℕ → ℝ} {t : ℕ} (ht : 2 ≤ t)
    (hne : ∃ τ ∈ Finset.Icc 1 t, r τ ≠ rHat τ) :
    residualVarEst r rHat t < residualVarEstBessel r rHat t := by
  rcases hne with ⟨τ, hτ, hτne⟩
  have hterm : 0 < (r τ - rHat τ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hτne)
  have hsum : 0 < ∑ k ∈ Finset.Icc 1 t, (r k - rHat k) ^ 2 :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (fun k _ ↦ sq_nonneg (r k - rHat k)) hτ)
  have ht_real : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hlt : (t : ℝ) - 1 < (t : ℝ) := by linarith
  rw [residualVarEst_def, residualVarEstBessel_def]
  exact div_lt_div_of_pos_left hsum hden hlt

/-- For `2 ≤ t`, `residualVarEstBessel r rHat t` equals
`ProbabilityTheory.centeredL2Norm _ ^ 2 / (t - 1)` plus
`((t : ℝ) / ((t : ℝ) - 1)) * ProbabilityTheory.sampleMean ^ 2` of the residuals
`r (τ + 1) - rHat (τ + 1)`. -/
theorem residualVarEstBessel_eq_centeredL2Norm_sq_div_add_mul_sq_sampleMean
    (r rHat : ℕ → ℝ) {t : ℕ} (ht : 2 ≤ t) :
    residualVarEstBessel r rHat t =
      ProbabilityTheory.centeredL2Norm
          (fun τ : Fin t ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 / ((t : ℝ) - 1) +
        ((t : ℝ) / ((t : ℝ) - 1)) *
          ProbabilityTheory.sampleMean
            (fun τ : Fin t ↦ r (τ.1 + 1) - rHat (τ.1 + 1)) ^ 2 := by
  rw [residualVarEstBessel_eq_mul_residualVarEst,
    residualVarEst_eq_centeredL2Norm_sq_div_bessel_add_sq_sampleMean, mul_add]
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : (t : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : t ≠ 1))
  congr 1
  rw [← mul_assoc, div_mul_div_cancel₀ ht1, div_self ht0, one_mul]

end OnlineResidualVariance

/-! ### 2. Von Mises–Fisher Concentration Estimator and Normalized Residual Direction -/

section VmfEstimation

/-- Mean resultant length `\bar{\gamma}` of `n` vectors in `ℝ^p`. -/
noncomputable def vmfMeanResultantLength {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖∑ i, x i‖ / n

/-- Definitional unfolding of `vmfMeanResultantLength`. -/
theorem vmfMeanResultantLength_def {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    vmfMeanResultantLength x = ‖∑ i, x i‖ / n := by rfl

/-- Mean resultant length on an empty sample is `0`. -/
@[simp] theorem vmfMeanResultantLength_zero {p : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin p)) :
    vmfMeanResultantLength x = 0 := by
  simp [vmfMeanResultantLength_def]

/-- The mean resultant length is nonnegative. -/
theorem vmfMeanResultantLength_nonneg {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    0 ≤ vmfMeanResultantLength x :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg n)

/-- For `1 ≤ n`, vectors of norm at most `1` have mean resultant length at most `1`. -/
theorem vmfMeanResultantLength_le_one_of_norm_le_one {n p : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (hn : 1 ≤ n) (hx : ∀ i, ‖x i‖ ≤ 1) :
    vmfMeanResultantLength x ≤ 1 := by
  rw [vmfMeanResultantLength_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (div_le_one hn_pos).mpr ?_
  calc
    ‖∑ i, x i‖ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hx i
    _ = n := by simp

/-- For `1 ≤ n`, unit vectors in `ℝ^p` have mean resultant length at most `1`. -/
theorem vmfMeanResultantLength_le_one {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hn : 1 ≤ n) (hx : ∀ i, ‖x i‖ = 1) :
    vmfMeanResultantLength x ≤ 1 :=
  vmfMeanResultantLength_le_one_of_norm_le_one x hn fun i ↦ (hx i).le

/-- A constant nonempty sample of a unit vector has mean resultant length equal to `1`. -/
theorem vmfMeanResultantLength_const_eq_one {n p : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin p)} (hv : ‖v‖ = 1) :
    vmfMeanResultantLength (fun _ : Fin n ↦ v) = 1 := by
  rw [vmfMeanResultantLength_def, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), hv, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hn0]

/-- Banerjee–Dhillon–Ghosh–Sra approximation for the von Mises–Fisher concentration parameter
`\hat{\varkappa}` as a function of ambient dimension `p` and mean resultant length `rBar`. -/
noncomputable def vmfKappaEst (p : ℕ) (rBar : ℝ) : ℝ :=
  rBar * ((p : ℝ) - rBar ^ 2) / (1 - rBar ^ 2)

/-- Definitional unfolding of `vmfKappaEst`. -/
theorem vmfKappaEst_def (p : ℕ) (rBar : ℝ) :
    vmfKappaEst p rBar = rBar * ((p : ℝ) - rBar ^ 2) / (1 - rBar ^ 2) := by rfl

/-- At `rBar = 0`, the vMF concentration estimate is `0`. -/
@[simp] theorem vmfKappaEst_zero (p : ℕ) :
    vmfKappaEst p 0 = 0 := by
  simp [vmfKappaEst_def]

/-- For `1 ≤ p` and `0 ≤ rBar < 1`, `vmfKappaEst p rBar` is nonnegative. -/
theorem vmfKappaEst_nonneg {p : ℕ} (hp : 1 ≤ p) {rBar : ℝ} (hr0 : 0 ≤ rBar) (hr1 : rBar < 1) :
    0 ≤ vmfKappaEst p rBar := by
  rw [vmfKappaEst_def]
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < 1 - rBar ^ 2 := by nlinarith
  have hnum : 0 ≤ rBar * ((p : ℝ) - rBar ^ 2) := mul_nonneg hr0 (by nlinarith)
  exact div_nonneg hnum hden.le

/-- For `2 ≤ p` and `0 < rBar < 1`, `vmfKappaEst p rBar` is strictly positive. -/
theorem vmfKappaEst_pos {p : ℕ} (hp : 2 ≤ p) {rBar : ℝ} (hr0 : 0 < rBar) (hr1 : rBar < 1) :
    0 < vmfKappaEst p rBar := by
  rw [vmfKappaEst_def]
  have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < 1 - rBar ^ 2 := by nlinarith
  have hnum : 0 < rBar * ((p : ℝ) - rBar ^ 2) := mul_pos hr0 (by nlinarith)
  exact div_pos hnum hden

/-- Linear lower bound `(p : ℝ) * rBar ≤ vmfKappaEst p rBar` for `1 ≤ p` and `0 ≤ rBar < 1`. -/
theorem vmfKappaEst_ge_mul {p : ℕ} (hp : 1 ≤ p) {rBar : ℝ} (hr0 : 0 ≤ rBar) (hr1 : rBar < 1) :
    (p : ℝ) * rBar ≤ vmfKappaEst p rBar := by
  rw [vmfKappaEst_def]
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < 1 - rBar ^ 2 := by nlinarith
  refine (le_div_iff₀ hden).mpr ?_
  have hdiff : rBar * ((p : ℝ) - rBar ^ 2) - (p : ℝ) * rBar * (1 - rBar ^ 2) =
      ((p : ℝ) - 1) * rBar ^ 3 := by ring
  have hnonneg : 0 ≤ ((p : ℝ) - 1) * rBar ^ 3 := mul_nonneg (by linarith) (pow_nonneg hr0 3)
  linarith

/-- For `2 ≤ p`, `vmfKappaEst p` is strictly increasing on `[0, 1)`. -/
theorem vmfKappaEst_strictMonoOn {p : ℕ} (hp : 2 ≤ p) :
    StrictMonoOn (vmfKappaEst p) (Set.Ico 0 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ico] at ha hb
  rw [vmfKappaEst_def, vmfKappaEst_def]
  have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha_den : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hb_den : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  rw [div_lt_div_iff₀ ha_den hb_den]
  have hid :
      b * ((p : ℝ) - b ^ 2) * (1 - a ^ 2) - a * ((p : ℝ) - a ^ 2) * (1 - b ^ 2) =
        (b - a) * (((p : ℝ) - 2) * (1 + a * b) + (1 - a ^ 2) + (1 - b ^ 2) +
          a * b * (1 + a * b)) := by ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ ((p : ℝ) - 2) * (1 + a * b) := mul_nonneg (by linarith) (by nlinarith [ha.1, hb.1])
  have h2 : 0 ≤ a * b * (1 + a * b) := mul_nonneg (mul_nonneg ha.1 hb.1) (by nlinarith [ha.1, hb.1])
  have hpos : 0 < ((p : ℝ) - 2) * (1 + a * b) + (1 - a ^ 2) + (1 - b ^ 2) +
      a * b * (1 + a * b) := by linarith
  have hmul : 0 < b * ((p : ℝ) - b ^ 2) * (1 - a ^ 2) - a * ((p : ℝ) - a ^ 2) * (1 - b ^ 2) := by
    rw [hid]
    exact mul_pos hba hpos
  linarith

/-- For `2 ≤ p`, `vmfKappaEst p rBar` tends to `+∞` as `rBar → 1⁻`. -/
theorem tendsto_vmfKappaEst_atTop {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (vmfKappaEst p) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hfn : vmfKappaEst p = fun rBar : ℝ ↦ (rBar * ((p : ℝ) - rBar ^ 2)) * (1 - rBar ^ 2)⁻¹ := by
    ext rBar
    rw [vmfKappaEst_def, div_eq_mul_inv]
  rw [hfn]
  have hnum : Filter.Tendsto (fun rBar : ℝ ↦ rBar * ((p : ℝ) - rBar ^ 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 * ((p : ℝ) - 1 ^ 2))) :=
    (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hden0 : Filter.Tendsto (fun rBar : ℝ ↦ 1 - rBar ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - (1 : ℝ) ^ 2)) :=
    (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun rBar : ℝ ↦ 1 - rBar ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hden0) ?_
    have h1 : ∀ᶠ rBar : ℝ in nhdsWithin 1 (Set.Iio 1), rBar < 1 := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ rBar : ℝ in nhdsWithin 1 (Set.Iio 1), (-1 : ℝ) < rBar :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [h1, h2] with r hr1 hr2
    rw [Set.mem_Ioi]
    nlinarith
  have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact hnum.pos_mul_atTop (by linarith) (tendsto_inv_nhdsGT_zero.comp hden)

end VmfEstimation

section NormalizedResiduals

/-- Normalized difference direction `NormedSpace.normalize (u - uHat)` (equals
`(‖u - uHat‖)⁻¹ • (u - uHat)`, defaulting to `0` when `u = uHat`). -/
noncomputable def unitDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u uHat : E) : E :=
  NormedSpace.normalize (u - uHat)

/-- Definitional unfolding of `unitDiff`. -/
theorem unitDiff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u uHat : E) :
    unitDiff u uHat = NormedSpace.normalize (u - uHat) := by rfl

/-- Normalized difference of identical vectors is `0`. -/
@[simp] theorem unitDiff_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    unitDiff u u = 0 := by
  simp [unitDiff_def]

/-- Norm of `unitDiff u uHat` is always at most `1`. -/
theorem norm_unitDiff_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u uHat : E) :
    ‖unitDiff u uHat‖ ≤ 1 := by
  rw [unitDiff_def]
  by_cases h : u - uHat = 0
  · simp [h]
  · exact (NormedSpace.norm_normalize h).le

/-- When `u ≠ uHat`, `unitDiff u uHat` is a unit vector. -/
theorem norm_unitDiff_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u uHat : E} (h : u ≠ uHat) :
    ‖unitDiff u uHat‖ = 1 := by
  rw [unitDiff_def]
  exact NormedSpace.norm_normalize (sub_ne_zero.mpr h)

/-- `unitDiff u uHat = 0` if and only if `u = uHat`. -/
@[simp] theorem unitDiff_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u uHat : E} :
    unitDiff u uHat = 0 ↔ u = uHat := by
  rw [unitDiff_def, NormedSpace.normalize_eq_zero_iff, sub_eq_zero]

private lemma norm_add_lt_two_of_ne {p : ℕ} {a b : EuclideanSpace ℝ (Fin p)}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hne : a ≠ b) :
    ‖a + b‖ < 2 := by
  have hpar := parallelogram_law_with_norm ℝ a b
  have hsub_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq : ‖a + b‖ ^ 2 < 4 := by
    have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
    have hsub2 : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos hsub_pos
    linarith
  nlinarith [norm_nonneg (a + b)]

private lemma norm_sum_unitDiff_div_le_one {p : ℕ}
    (f g : ℕ → EuclideanSpace ℝ (Fin p)) (s : Finset ℕ) (t : ℕ) (hs : s.card ≤ t) :
    ‖∑ τ ∈ s, unitDiff (f τ) (g τ)‖ / t ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    refine (div_le_one ht_pos).mpr ?_
    calc
      ‖∑ τ ∈ s, unitDiff (f τ) (g τ)‖ ≤ ∑ τ ∈ s, ‖unitDiff (f τ) (g τ)‖ := norm_sum_le _ _
      _ ≤ ∑ _τ ∈ s, (1 : ℝ) := Finset.sum_le_sum fun τ _ ↦ norm_unitDiff_le_one _ _
      _ = s.card := by simp
      _ ≤ t := by exact_mod_cast hs

private lemma norm_sum_unitDiff_div_lt_one_of_ne {p : ℕ}
    (f g : ℕ → EuclideanSpace ℝ (Fin p)) {s : Finset ℕ} {t : ℕ}
    (ht : 1 ≤ t) (hs : s.card ≤ t) {τ₁ τ₂ : ℕ}
    (h1 : τ₁ ∈ s) (h2 : τ₂ ∈ s) (hne : unitDiff (f τ₁) (g τ₁) ≠ unitDiff (f τ₂) (g τ₂)) :
    ‖∑ τ ∈ s, unitDiff (f τ) (g τ)‖ / t < 1 := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  refine (div_lt_one ht_pos).mpr ?_
  let d : ℕ → EuclideanSpace ℝ (Fin p) := fun τ ↦ unitDiff (f τ) (g τ)
  have hτ12 : τ₁ ≠ τ₂ := fun h ↦ hne (by subst h; rfl)
  have h2' : τ₂ ∈ s.erase τ₁ := Finset.mem_erase.mpr ⟨hτ12.symm, h2⟩
  have hsplit : ∑ τ ∈ s, d τ = (d τ₁ + d τ₂) + ∑ τ ∈ (s.erase τ₁).erase τ₂, d τ := by
    rw [← Finset.add_sum_erase s d h1, ← Finset.add_sum_erase (s.erase τ₁) d h2', ← add_assoc]
  have hpair : ‖d τ₁ + d τ₂‖ < 2 :=
    norm_add_lt_two_of_ne (norm_unitDiff_le_one _ _) (norm_unitDiff_le_one _ _) hne
  have hrest : ‖∑ τ ∈ (s.erase τ₁).erase τ₂, d τ‖ ≤ (((s.erase τ₁).erase τ₂).card : ℝ) := by
    calc
      ‖∑ τ ∈ (s.erase τ₁).erase τ₂, d τ‖ ≤ ∑ τ ∈ (s.erase τ₁).erase τ₂, ‖d τ‖ := norm_sum_le _ _
      _ ≤ ∑ _τ ∈ (s.erase τ₁).erase τ₂, (1 : ℝ) :=
          Finset.sum_le_sum fun τ _ ↦ norm_unitDiff_le_one _ _
      _ = (((s.erase τ₁).erase τ₂).card : ℝ) := by simp
  have hcard1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨τ₁, h1⟩
  have hcard2 : 2 ≤ s.card := by
    have hpos : 1 ≤ (s.erase τ₁).card := Finset.card_pos.mpr ⟨τ₂, h2'⟩
    rw [Finset.card_erase_of_mem h1] at hpos
    omega
  have hcard_rest : ((s.erase τ₁).erase τ₂).card + 2 = s.card := by
    rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1]
    omega
  have hsum_lt : ‖∑ τ ∈ s, d τ‖ < (s.card : ℝ) := by
    rw [hsplit]
    have htri := norm_add_le (d τ₁ + d τ₂) (∑ τ ∈ (s.erase τ₁).erase τ₂, d τ)
    have hcard_r : (((s.erase τ₁).erase τ₂).card : ℝ) + 2 = (s.card : ℝ) := by
      exact_mod_cast hcard_rest
    linarith
  have hst : (s.card : ℝ) ≤ t := by exact_mod_cast hs
  exact lt_of_lt_of_le hsum_lt hst

private lemma norm_sum_unitDiff_div_lt_one_of_eq {p : ℕ}
    (f g : ℕ → EuclideanSpace ℝ (Fin p)) {s : Finset ℕ} {t : ℕ}
    (ht : 1 ≤ t) (hs : s.card ≤ t) {τ₀ : ℕ} (h0 : τ₀ ∈ s) (heq : f τ₀ = g τ₀) :
    ‖∑ τ ∈ s, unitDiff (f τ) (g τ)‖ / t < 1 := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  refine (div_lt_one ht_pos).mpr ?_
  let d : ℕ → EuclideanSpace ℝ (Fin p) := fun τ ↦ unitDiff (f τ) (g τ)
  have hsplit : ∑ τ ∈ s, d τ = ∑ τ ∈ s.erase τ₀, d τ := by
    rw [← Finset.add_sum_erase s d h0]
    simp [d, heq]
  have hcard_pos : 1 ≤ s.card := Finset.card_pos.mpr ⟨τ₀, h0⟩
  have hcard_lt : ((s.erase τ₀).card : ℝ) < t := by
    rw [Finset.card_erase_of_mem h0]
    have hlt : s.card - 1 < t := by omega
    exact_mod_cast hlt
  calc
    ‖∑ τ ∈ s, d τ‖ = ‖∑ τ ∈ s.erase τ₀, d τ‖ := by rw [hsplit]
    _ ≤ ∑ τ ∈ s.erase τ₀, ‖d τ‖ := norm_sum_le _ _
    _ ≤ ∑ _τ ∈ s.erase τ₀, (1 : ℝ) := Finset.sum_le_sum fun τ _ ↦ norm_unitDiff_le_one _ _
    _ = ((s.erase τ₀).card : ℝ) := by simp
    _ < t := hcard_lt

private lemma norm_sum_unitDiff_div_eq_one_of_aligned {p : ℕ}
    (f g : ℕ → EuclideanSpace ℝ (Fin p)) {t : ℕ} (ht : 1 ≤ t)
    (hne : ∀ τ ∈ Finset.Icc 1 t, f τ ≠ g τ)
    (halign : ∀ τ₁ ∈ Finset.Icc 1 t, ∀ τ₂ ∈ Finset.Icc 1 t,
      unitDiff (f τ₁) (g τ₁) = unitDiff (f τ₂) (g τ₂)) :
    ‖∑ τ ∈ Finset.Icc 1 t, unitDiff (f τ) (g τ)‖ / t = 1 := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
  let d₀ := unitDiff (f 1) (g 1)
  have hd₀ : ‖d₀‖ = 1 := norm_unitDiff_eq_one (hne 1 h1)
  have hsum : ∑ τ ∈ Finset.Icc 1 t, unitDiff (f τ) (g τ) =
      ∑ _τ ∈ Finset.Icc 1 t, d₀ :=
    Finset.sum_congr rfl fun τ hτ ↦ halign τ hτ 1 h1
  rw [hsum, Finset.sum_const, Nat.card_Icc]
  have hcard : t + 1 - 1 = t := by omega
  rw [hcard, ← Nat.cast_smul_eq_nsmul ℝ t, norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg t), hd₀, mul_one]
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [ht0]

/-- Mean resultant length `\bar{\gamma}_{ij}(t)` of normalized bearing residual directions over
`1..t`. -/
noncomputable def bearingResidMeanNorm {p : ℕ}
    (u uHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  ‖∑ τ ∈ Finset.Icc 1 t, unitDiff (u τ) (uHat τ)‖ / t

/-- Definitional unfolding of `bearingResidMeanNorm`. -/
theorem bearingResidMeanNorm_def {p : ℕ} (u uHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    bearingResidMeanNorm u uHat t =
      ‖∑ τ ∈ Finset.Icc 1 t, unitDiff (u τ) (uHat τ)‖ / t := by rfl

/-- At `t = 0`, `bearingResidMeanNorm` is `0`. -/
@[simp] theorem bearingResidMeanNorm_zero {p : ℕ} (u uHat : ℕ → EuclideanSpace ℝ (Fin p)) :
    bearingResidMeanNorm u uHat 0 = 0 := by
  simp [bearingResidMeanNorm_def]

/-- `bearingResidMeanNorm` is always nonnegative. -/
theorem bearingResidMeanNorm_nonneg {p : ℕ} (u uHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    0 ≤ bearingResidMeanNorm u uHat t :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg t)

/-- `bearingResidMeanNorm` is unconditionally at most `1`. -/
theorem bearingResidMeanNorm_le_one {p : ℕ} (u uHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    bearingResidMeanNorm u uHat t ≤ 1 := by
  rw [bearingResidMeanNorm_def]
  exact norm_sum_unitDiff_div_le_one u uHat (Finset.Icc 1 t) t (by rw [Nat.card_Icc]; omega)

/-- For `1 ≤ t`, if two normalized bearing residuals in `1..t` have distinct directions, then
`bearingResidMeanNorm u uHat t < 1`. -/
theorem bearingResidMeanNorm_lt_one_of_ne {p : ℕ} (u uHat : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} (ht : 1 ≤ t) {τ₁ τ₂ : ℕ} (h1 : τ₁ ∈ Finset.Icc 1 t) (h2 : τ₂ ∈ Finset.Icc 1 t)
    (hne : unitDiff (u τ₁) (uHat τ₁) ≠ unitDiff (u τ₂) (uHat τ₂)) :
    bearingResidMeanNorm u uHat t < 1 := by
  rw [bearingResidMeanNorm_def]
  exact norm_sum_unitDiff_div_lt_one_of_ne u uHat ht (by rw [Nat.card_Icc]; omega) h1 h2 hne

/-- For `1 ≤ t`, if any bearing estimate equals the observation on `1..t`, then
`bearingResidMeanNorm u uHat t < 1`. -/
theorem bearingResidMeanNorm_lt_one_of_eq {p : ℕ} (u uHat : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} (ht : 1 ≤ t) {τ₀ : ℕ} (h0 : τ₀ ∈ Finset.Icc 1 t) (heq : u τ₀ = uHat τ₀) :
    bearingResidMeanNorm u uHat t < 1 := by
  rw [bearingResidMeanNorm_def]
  exact norm_sum_unitDiff_div_lt_one_of_eq u uHat ht (by rw [Nat.card_Icc]; omega) h0 heq

/-- For `1 ≤ t`, `bearingResidMeanNorm u uHat t = 1` if and only if all residuals on `1..t` are
nonzero and share a common unit direction. -/
theorem bearingResidMeanNorm_eq_one_iff {p : ℕ} (u uHat : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} (ht : 1 ≤ t) :
    bearingResidMeanNorm u uHat t = 1 ↔
      (∀ τ ∈ Finset.Icc 1 t, u τ ≠ uHat τ) ∧
        (∀ τ₁ ∈ Finset.Icc 1 t, ∀ τ₂ ∈ Finset.Icc 1 t,
          unitDiff (u τ₁) (uHat τ₁) = unitDiff (u τ₂) (uHat τ₂)) := by
  refine ⟨fun h ↦ ⟨fun τ hτ heq ↦ ?_, fun τ₁ h1 τ₂ h2 ↦ ?_⟩, fun ⟨hne, halign⟩ ↦ ?_⟩
  · exact (bearingResidMeanNorm_lt_one_of_eq u uHat ht hτ heq).ne h
  · by_contra hne
    exact (bearingResidMeanNorm_lt_one_of_ne u uHat ht h1 h2 hne).ne h
  · rw [bearingResidMeanNorm_def]
    exact norm_sum_unitDiff_div_eq_one_of_aligned u uHat ht hne halign

/-- Mean resultant length of normalized velocity heading residuals `unitDiff (v τ) (vHat τ)`
over `1..t`. -/
noncomputable def velResidMeanNorm {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  ‖∑ τ ∈ Finset.Icc 1 t, unitDiff (v τ) (vHat τ)‖ / t

/-- Definitional unfolding of `velResidMeanNorm`. -/
theorem velResidMeanNorm_def {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    velResidMeanNorm v vHat t = ‖∑ τ ∈ Finset.Icc 1 t, unitDiff (v τ) (vHat τ)‖ / t := by rfl

/-- At `t = 0`, `velResidMeanNorm` is `0`. -/
@[simp] theorem velResidMeanNorm_zero {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) :
    velResidMeanNorm v vHat 0 = 0 := by
  simp [velResidMeanNorm_def]

/-- `velResidMeanNorm` is always nonnegative. -/
theorem velResidMeanNorm_nonneg {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    0 ≤ velResidMeanNorm v vHat t :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg t)

/-- `velResidMeanNorm` is unconditionally at most `1`. -/
theorem velResidMeanNorm_le_one {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    velResidMeanNorm v vHat t ≤ 1 :=
  bearingResidMeanNorm_le_one v vHat t

/-- For `1 ≤ t`, `velResidMeanNorm v vHat t = 1` if and only if all residuals on `1..t` are nonzero
and share a common unit direction. -/
theorem velResidMeanNorm_eq_one_iff {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} (ht : 1 ≤ t) :
    velResidMeanNorm v vHat t = 1 ↔
      (∀ τ ∈ Finset.Icc 1 t, v τ ≠ vHat τ) ∧
        (∀ τ₁ ∈ Finset.Icc 1 t, ∀ τ₂ ∈ Finset.Icc 1 t,
          unitDiff (v τ₁) (vHat τ₁) = unitDiff (v τ₂) (vHat τ₂)) :=
  bearingResidMeanNorm_eq_one_iff v vHat ht

/-- Unnormalized velocity residual mean norm `‖∑_{τ=1}^t (v τ - vHat τ)‖ / t` computed directly
from raw vector differences rather than unit-normalized residuals. -/
noncomputable def unnormalizedVelMeanNorm {p : ℕ}
    (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  ‖∑ τ ∈ Finset.Icc 1 t, (v τ - vHat τ)‖ / t

/-- Definitional unfolding of `unnormalizedVelMeanNorm`. -/
theorem unnormalizedVelMeanNorm_def {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    unnormalizedVelMeanNorm v vHat t = ‖∑ τ ∈ Finset.Icc 1 t, (v τ - vHat τ)‖ / t := by rfl

/-- At `t = 0`, `unnormalizedVelMeanNorm` is `0`. -/
@[simp] theorem unnormalizedVelMeanNorm_zero {p : ℕ}
    (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) :
    unnormalizedVelMeanNorm v vHat 0 = 0 := by
  simp [unnormalizedVelMeanNorm_def]

/-- `unnormalizedVelMeanNorm` is always nonnegative. -/
theorem unnormalizedVelMeanNorm_nonneg {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    0 ≤ unnormalizedVelMeanNorm v vHat t :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg t)

/-- For sub-unit velocity directions, `unnormalizedVelMeanNorm` is bounded by `2` (rather than
`1`). -/
theorem unnormalizedVelMeanNorm_le_two {p : ℕ} (v vHat : ℕ → EuclideanSpace ℝ (Fin p))
    {t : ℕ} (ht : 1 ≤ t)
    (hv : ∀ τ ∈ Finset.Icc 1 t, ‖v τ‖ ≤ 1)
    (hvHat : ∀ τ ∈ Finset.Icc 1 t, ‖vHat τ‖ ≤ 1) :
    unnormalizedVelMeanNorm v vHat t ≤ 2 := by
  rw [unnormalizedVelMeanNorm_def]
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  refine (div_le_iff₀ ht_pos).mpr ?_
  have hcard : (Finset.Icc 1 t).card = t := by rw [Nat.card_Icc]; omega
  calc
    ‖∑ τ ∈ Finset.Icc 1 t, (v τ - vHat τ)‖
      ≤ ∑ τ ∈ Finset.Icc 1 t, ‖v τ - vHat τ‖ := norm_sum_le _ _
    _ ≤ ∑ τ ∈ Finset.Icc 1 t, (‖v τ‖ + ‖vHat τ‖) :=
        Finset.sum_le_sum fun τ _ ↦ norm_sub_le _ _
    _ ≤ ∑ _τ ∈ Finset.Icc 1 t, (2 : ℝ) :=
        Finset.sum_le_sum fun τ hτ ↦
          (add_le_add (hv τ hτ) (hvHat τ hτ)).trans_eq (by norm_num)
    _ = 2 * t := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring

/-- For any dimension `1 ≤ p` and horizon `1 ≤ t`, there exist unit vectors `v, vHat` whose
unnormalized mean norm exceeds `1` (attaining `2`). -/
theorem exists_unnormalizedVelMeanNorm_gt_one {p : ℕ} (hp : 1 ≤ p) {t : ℕ} (ht : 1 ≤ t) :
    ∃ v vHat : ℕ → EuclideanSpace ℝ (Fin p),
      (∀ τ, ‖v τ‖ = 1) ∧ (∀ τ, ‖vHat τ‖ = 1) ∧ 1 < unnormalizedVelMeanNorm v vHat t := by
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)
  refine ⟨fun _ ↦ e₀, fun _ ↦ -e₀, fun _ ↦ by simp [e₀], fun _ ↦ by simp [e₀], ?_⟩
  rw [unnormalizedVelMeanNorm_def]
  have hsum : ∑ _τ ∈ Finset.Icc 1 t, (e₀ - -e₀) = (t : ℝ) • ((2 : ℝ) • e₀) := by
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : t + 1 - 1 = t := by omega
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℝ t]
    congr 1
    rw [sub_neg_eq_add, two_smul]
  rw [hsum, norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg t),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [he₀, mul_one, mul_div_cancel_left₀ _ ht0]
  norm_num

/-- For `3 ≤ p` and `1 ≤ t`, orthogonal unit vectors make `unnormalizedVelMeanNorm` equal `√2 > 1`
and force `vmfKappaEst p` to be strictly negative. -/
theorem exists_unnormalizedVelMeanNorm_neg_kappa {p : ℕ} (hp : 3 ≤ p) {t : ℕ} (ht : 1 ≤ t) :
    ∃ v vHat : ℕ → EuclideanSpace ℝ (Fin p),
      (∀ τ, ‖v τ‖ = 1) ∧ (∀ τ, ‖vHat τ‖ = 1) ∧
      1 < unnormalizedVelMeanNorm v vHat t ∧
      vmfKappaEst p (unnormalizedVelMeanNorm v vHat t) < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  refine ⟨fun _ ↦ e₀, fun _ ↦ e₁, fun _ ↦ by simp [e₀], fun _ ↦ by simp [e₁], ?_⟩
  have hdiff : ‖e₀ - e₁‖ = Real.sqrt 2 := by
    have hsq : ‖e₀ - e₁‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real]
      have h0 : ‖e₀‖ = 1 := by simp [e₀]
      have h1 : ‖e₁‖ = 1 := by simp [e₁]
      have hin : @inner ℝ _ _ e₀ e₁ = 0 := by
        simp [e₀, e₁, EuclideanSpace.inner_single_left]
      rw [h0, h1, hin]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hmean : unnormalizedVelMeanNorm (fun _ ↦ e₀) (fun _ ↦ e₁) t = Real.sqrt 2 := by
    rw [unnormalizedVelMeanNorm_def, Finset.sum_const, Nat.card_Icc]
    have hcard : t + 1 - 1 = t := by omega
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℝ t, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg t), hdiff]
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [ht0]
  rw [hmean]
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hsqrt_gt, ?_⟩
  rw [vmfKappaEst_def, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hnum : 0 < Real.sqrt 2 * ((p : ℝ) - 2) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  exact div_neg_of_pos_of_neg hnum (by norm_num)

/-- For `1 ≤ p` and `t = 2`, there exist unit vectors `v, vHat` whose unnormalized mean norm
equals `1`, hitting the singularity `1 - rBar ^ 2 = 0` of `vmfKappaEst`. -/
theorem exists_unnormalizedVelMeanNorm_eq_one {p : ℕ} (hp : 1 ≤ p) :
    ∃ v vHat : ℕ → EuclideanSpace ℝ (Fin p),
      (∀ τ, ‖v τ‖ = 1) ∧ (∀ τ, ‖vHat τ‖ = 1) ∧ unnormalizedVelMeanNorm v vHat 2 = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)
  refine ⟨fun _ ↦ e₀, fun τ ↦ if τ = 1 then -e₀ else e₀, fun _ ↦ by simp [e₀],
    fun τ ↦ by by_cases hτ : τ = 1 <;> simp [hτ, e₀], ?_⟩
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [unnormalizedVelMeanNorm_def, hIcc, Finset.sum_pair (by decide)]
  simp only [↓reduceIte, OfNat.ofNat_ne_one, sub_self, add_zero, sub_neg_eq_add]
  rw [← two_smul ℝ e₀, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀]
  norm_num

end NormalizedResiduals

/-! ### 3. Holoborodko Central Finite Difference Velocity Estimator and Algorithm 2 Updates -/

section VelocityEstimation

/-- Holoborodko 7-point smooth central finite difference velocity estimator on `ℤ`-indexed
positions with sampling interval `ΔT`. -/
noncomputable def centralDiffVel {p : ℕ} (x : ℤ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin p) :=
  (32 * ΔT)⁻¹ •
    ((5 : ℝ) • (x (t - 3) - x (t - 5)) +
      (4 : ℝ) • (x (t - 2) - x (t - 6)) +
      (x (t - 1) - x (t - 7)))

/-- Definitional unfolding of `centralDiffVel`. -/
theorem centralDiffVel_def {p : ℕ} (x : ℤ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℤ) :
    centralDiffVel x ΔT t =
      (32 * ΔT)⁻¹ •
        ((5 : ℝ) • (x (t - 3) - x (t - 5)) +
          (4 : ℝ) • (x (t - 2) - x (t - 6)) +
          (x (t - 1) - x (t - 7))) := by rfl

/-- Additivity of `centralDiffVel` in the trajectory. -/
theorem centralDiffVel_add {p : ℕ} (x y : ℤ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℤ) :
    centralDiffVel (fun τ ↦ x τ + y τ) ΔT t = centralDiffVel x ΔT t + centralDiffVel y ΔT t := by
  simp only [centralDiffVel_def]
  rw [← smul_add]
  congr 1
  module

/-- Scalar homogeneity of `centralDiffVel` in the trajectory. -/
theorem centralDiffVel_smul {p : ℕ} (c : ℝ) (x : ℤ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℤ) :
    centralDiffVel (fun τ ↦ c • x τ) ΔT t = c • centralDiffVel x ΔT t := by
  simp only [centralDiffVel_def]
  rw [smul_comm c (32 * ΔT)⁻¹]
  congr 1
  module

/-- On any constant trajectory, `centralDiffVel` evaluates to `0`. -/
@[simp] theorem centralDiffVel_const {p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℤ) :
    centralDiffVel (fun _ ↦ x₀) ΔT t = 0 := by
  simp [centralDiffVel_def]

/-- On a constant-velocity trajectory `x(τ) = x₀ + (τ * ΔT) • v`, `centralDiffVel` recovers `v`
exactly whenever `ΔT ≠ 0`. -/
theorem centralDiffVel_linear {p : ℕ} (x₀ v : EuclideanSpace ℝ (Fin p))
    {ΔT : ℝ} (hΔT : ΔT ≠ 0) (t : ℤ) :
    centralDiffVel (fun τ ↦ x₀ + ((τ : ℝ) * ΔT) • v) ΔT t = v := by
  rw [centralDiffVel_add, centralDiffVel_const, zero_add, centralDiffVel_def]
  have hcombine :
      (5 : ℝ) • ((((t - 3 : ℤ) : ℝ) * ΔT) • v - (((t - 5 : ℤ) : ℝ) * ΔT) • v) +
        (4 : ℝ) • ((((t - 2 : ℤ) : ℝ) * ΔT) • v - (((t - 6 : ℤ) : ℝ) * ΔT) • v) +
        ((((t - 1 : ℤ) : ℝ) * ΔT) • v - (((t - 7 : ℤ) : ℝ) * ΔT) • v) = (32 * ΔT) • v := by
    push_cast
    rw [← sub_smul, ← sub_smul, ← sub_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    ring
  rw [hcombine, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hΔT), one_smul]

/-- On a constant-acceleration trajectory `x(τ) = x₀ + (τ * ΔT) • v + (1/2 * (τ * ΔT)^2) • a`,
`centralDiffVel` recovers the exact velocity `v + ((t - 4) * ΔT) • a` at the lagged midpoint
`t - 4`. -/
theorem centralDiffVel_quadratic {p : ℕ} (x₀ v a : EuclideanSpace ℝ (Fin p))
    {ΔT : ℝ} (hΔT : ΔT ≠ 0) (t : ℤ) :
    centralDiffVel
      (fun τ ↦ x₀ + ((τ : ℝ) * ΔT) • v + ((1 / 2 : ℝ) * ((τ : ℝ) * ΔT) ^ 2) • a) ΔT t =
      v + (((t : ℝ) - 4) * ΔT) • a := by
  rw [centralDiffVel_add, centralDiffVel_linear x₀ v hΔT t, centralDiffVel_def]
  have hcombine :
      (5 : ℝ) • (((1 / 2 : ℝ) * (((t - 3 : ℤ) : ℝ) * ΔT) ^ 2) • a -
          ((1 / 2 : ℝ) * (((t - 5 : ℤ) : ℝ) * ΔT) ^ 2) • a) +
        (4 : ℝ) • (((1 / 2 : ℝ) * (((t - 2 : ℤ) : ℝ) * ΔT) ^ 2) • a -
          ((1 / 2 : ℝ) * (((t - 6 : ℤ) : ℝ) * ΔT) ^ 2) • a) +
        (((1 / 2 : ℝ) * (((t - 1 : ℤ) : ℝ) * ΔT) ^ 2) • a -
          ((1 / 2 : ℝ) * (((t - 7 : ℤ) : ℝ) * ΔT) ^ 2) • a) =
        ((32 * ΔT) * (((t : ℝ) - 4) * ΔT)) • a := by
    push_cast
    rw [← sub_smul, ← sub_smul, ← sub_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    ring
  rw [hcombine, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) hΔT), one_mul]

/-- Causal `ℕ`-indexed version of the Holoborodko central finite difference velocity estimator
(valid without `ℕ`-subtraction truncation for `7 ≤ t`). -/
noncomputable def centralDiffVelNat {p : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  (32 * ΔT)⁻¹ •
    ((5 : ℝ) • (x (t - 3) - x (t - 5)) +
      (4 : ℝ) • (x (t - 2) - x (t - 6)) +
      (x (t - 1) - x (t - 7)))

/-- Definitional unfolding of `centralDiffVelNat`. -/
theorem centralDiffVelNat_def {p : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    centralDiffVelNat x ΔT t =
      (32 * ΔT)⁻¹ •
        ((5 : ℝ) • (x (t - 3) - x (t - 5)) +
          (4 : ℝ) • (x (t - 2) - x (t - 6)) +
          (x (t - 1) - x (t - 7))) := by rfl

/-- For `7 ≤ t`, `centralDiffVelNat` agrees with `centralDiffVel` whenever `xℤ` extends `x`. -/
theorem centralDiffVelNat_eq_centralDiffVel {p : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (xℤ : ℤ → EuclideanSpace ℝ (Fin p))
    (hx : ∀ k : ℕ, xℤ k = x k) (ΔT : ℝ) {t : ℕ} (ht : 7 ≤ t) :
    centralDiffVelNat x ΔT t = centralDiffVel xℤ ΔT t := by
  rw [centralDiffVelNat_def, centralDiffVel_def]
  have h1 : (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) := (Int.ofNat_sub (by omega : 1 ≤ t)).symm
  have h2 : (t : ℤ) - 2 = ((t - 2 : ℕ) : ℤ) := (Int.ofNat_sub (by omega : 2 ≤ t)).symm
  have h3 : (t : ℤ) - 3 = ((t - 3 : ℕ) : ℤ) := (Int.ofNat_sub (by omega : 3 ≤ t)).symm
  have h5 : (t : ℤ) - 5 = ((t - 5 : ℕ) : ℤ) := (Int.ofNat_sub (by omega : 5 ≤ t)).symm
  have h6 : (t : ℤ) - 6 = ((t - 6 : ℕ) : ℤ) := (Int.ofNat_sub (by omega : 6 ≤ t)).symm
  have h7 : (t : ℤ) - 7 = ((t - 7 : ℕ) : ℤ) := (Int.ofNat_sub ht).symm
  rw [h1, h2, h3, h5, h6, h7, hx, hx, hx, hx, hx, hx]

/-- On any constant trajectory, `centralDiffVelNat` evaluates to `0`. -/
@[simp] theorem centralDiffVelNat_const {p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p)) (ΔT : ℝ)
    (t : ℕ) :
    centralDiffVelNat (fun _ ↦ x₀) ΔT t = 0 := by
  simp [centralDiffVelNat_def]

/-- For `7 ≤ t` and `ΔT ≠ 0`, `centralDiffVelNat` recovers `v` on a constant-velocity
trajectory. -/
theorem centralDiffVelNat_linear {p : ℕ} (x₀ v : EuclideanSpace ℝ (Fin p))
    {ΔT : ℝ} (hΔT : ΔT ≠ 0) {t : ℕ} (ht : 7 ≤ t) :
    centralDiffVelNat (fun τ ↦ x₀ + ((τ : ℝ) * ΔT) • v) ΔT t = v := by
  rw [centralDiffVelNat_eq_centralDiffVel _ (fun τ : ℤ ↦ x₀ + ((τ : ℝ) * ΔT) • v)
    (fun k ↦ by simp) ΔT ht]
  exact centralDiffVel_linear x₀ v hΔT t

/-- For `7 ≤ t` and `ΔT ≠ 0`, `centralDiffVelNat` recovers `v + ((t - 4) * ΔT) • a` on a
constant-acceleration trajectory. -/
theorem centralDiffVelNat_quadratic {p : ℕ} (x₀ v a : EuclideanSpace ℝ (Fin p))
    {ΔT : ℝ} (hΔT : ΔT ≠ 0) {t : ℕ} (ht : 7 ≤ t) :
    centralDiffVelNat
      (fun τ ↦ x₀ + ((τ : ℝ) * ΔT) • v + ((1 / 2 : ℝ) * ((τ : ℝ) * ΔT) ^ 2) • a) ΔT t =
      v + (((t : ℝ) - 4) * ΔT) • a := by
  rw [centralDiffVelNat_eq_centralDiffVel _
    (fun τ : ℤ ↦ x₀ + ((τ : ℝ) * ΔT) • v + ((1 / 2 : ℝ) * ((τ : ℝ) * ΔT) ^ 2) • a)
    (fun k ↦ by simp) ΔT ht]
  exact centralDiffVel_quadratic x₀ v a hΔT t

/-- Online estimated speed `\hat{V}_i(t) = ‖centralDiffVelNat xHat ΔT t‖`. -/
noncomputable def estVelSpeed {p : ℕ} (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) : ℝ :=
  ‖centralDiffVelNat xHat ΔT t‖

/-- Definitional unfolding of `estVelSpeed`. -/
theorem estVelSpeed_def {p : ℕ} (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    estVelSpeed xHat ΔT t = ‖centralDiffVelNat xHat ΔT t‖ := by rfl

/-- `estVelSpeed` is always nonnegative. -/
theorem estVelSpeed_nonneg {p : ℕ} (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    0 ≤ estVelSpeed xHat ΔT t :=
  norm_nonneg _

/-- Online estimated unit heading `\hat{v}_i(t)`, defaulting to `0` when the estimated velocity
vector vanishes. -/
noncomputable def estVelDir {p : ℕ} (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  NormedSpace.normalize (centralDiffVelNat xHat ΔT t)

/-- Definitional unfolding of `estVelDir`. -/
theorem estVelDir_def {p : ℕ} (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    estVelDir xHat ΔT t = NormedSpace.normalize (centralDiffVelNat xHat ΔT t) := by rfl

/-- The estimated heading direction has norm at most `1`. -/
theorem norm_estVelDir_le_one {p : ℕ} (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    ‖estVelDir xHat ΔT t‖ ≤ 1 := by
  simpa [estVelDir_def, unitDiff_def] using norm_unitDiff_le_one (centralDiffVelNat xHat ΔT t) 0

/-- When `centralDiffVelNat xHat ΔT t ≠ 0`, `estVelDir xHat ΔT t` is a unit vector. -/
theorem norm_estVelDir_eq_one {p : ℕ} {xHat : ℕ → EuclideanSpace ℝ (Fin p)} {ΔT : ℝ} {t : ℕ}
    (h : centralDiffVelNat xHat ΔT t ≠ 0) :
    ‖estVelDir xHat ΔT t‖ = 1 := by
  simpa [estVelDir_def, unitDiff_def] using norm_unitDiff_eq_one h

/-- Polar decomposition identity `\hat{V}_i(t) \hat{v}_i(t) = centralDiffVelNat xHat ΔT t`. -/
theorem estVelSpeed_smul_estVelDir {p : ℕ} (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    estVelSpeed xHat ΔT t • estVelDir xHat ΔT t = centralDiffVelNat xHat ΔT t := by
  rw [estVelSpeed_def, estVelDir_def, NormedSpace.norm_smul_normalize]

/-- Online speed residual variance `\hat{\sigma}_i^2(t+1)` accumulated for `τ > 7` and divided by
`t`. -/
noncomputable def estVelVar {p : ℕ} (V : ℕ → ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) : ℝ :=
  (∑ τ ∈ Finset.Icc 8 t, (V τ - estVelSpeed xHat ΔT τ) ^ 2) / t

/-- Definitional unfolding of `estVelVar`. -/
theorem estVelVar_def {p : ℕ} (V : ℕ → ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    estVelVar V xHat ΔT t = (∑ τ ∈ Finset.Icc 8 t, (V τ - estVelSpeed xHat ΔT τ) ^ 2) / t := by rfl

/-- For `t ≤ 7`, no velocity residual terms are accumulated in `estVelVar`. -/
theorem estVelVar_eq_zero_of_le_seven {p : ℕ} (V : ℕ → ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) {t : ℕ} (ht : t ≤ 7) :
    estVelVar V xHat ΔT t = 0 := by
  rw [estVelVar_def, Finset.Icc_eq_empty (by omega)]
  simp

/-- `estVelVar` is always nonnegative. -/
theorem estVelVar_nonneg {p : ℕ} (V : ℕ → ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    0 ≤ estVelVar V xHat ΔT t := by
  rw [estVelVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg t)

/-- Online cumulative recurrence for `estVelVar` when `7 ≤ t`. -/
theorem estVelVar_succ_mul {p : ℕ} (V : ℕ → ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) {t : ℕ} (ht : 7 ≤ t) :
    ((t + 1 : ℕ) : ℝ) * estVelVar V xHat ΔT (t + 1) =
      (t : ℝ) * estVelVar V xHat ΔT t + (V (t + 1) - estVelSpeed xHat ΔT (t + 1)) ^ 2 := by
  rw [estVelVar_def, estVelVar_def]
  have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ ht1, mul_div_cancel₀ _ ht0, Finset.sum_Icc_succ_top (by omega)]

/-- Bessel-denominator (`1 / (t - 1)`) online speed residual variance accumulated for `τ > 7`
(Section 5.1). -/
noncomputable def estVelVarBessel {p : ℕ} (V : ℕ → ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) : ℝ :=
  (∑ τ ∈ Finset.Icc 8 t, (V τ - estVelSpeed xHat ΔT τ) ^ 2) / ((t : ℝ) - 1)

/-- Definitional unfolding of `estVelVarBessel`. -/
theorem estVelVarBessel_def {p : ℕ} (V : ℕ → ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    estVelVarBessel V xHat ΔT t =
      (∑ τ ∈ Finset.Icc 8 t, (V τ - estVelSpeed xHat ΔT τ) ^ 2) / ((t : ℝ) - 1) := by rfl

/-- For `t ≤ 7`, no velocity residual terms are accumulated in `estVelVarBessel`. -/
theorem estVelVarBessel_eq_zero_of_le_seven {p : ℕ} (V : ℕ → ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) {t : ℕ} (ht : t ≤ 7) :
    estVelVarBessel V xHat ΔT t = 0 := by
  rw [estVelVarBessel_def, Finset.Icc_eq_empty (by omega)]
  simp

/-- `estVelVarBessel` is always nonnegative. -/
theorem estVelVarBessel_nonneg {p : ℕ} (V : ℕ → ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    0 ≤ estVelVarBessel V xHat ΔT t := by
  rcases le_or_gt t 7 with ht | ht
  · rw [estVelVarBessel_eq_zero_of_le_seven V xHat ΔT ht]
  · rw [estVelVarBessel_def]
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (8 : ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
      linarith
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ht1

/-- Exact scaling relation between `estVelVarBessel` (`1 / (t - 1)`) and `estVelVar`
(`1 / t`). -/
theorem estVelVarBessel_eq_mul_estVelVar {p : ℕ} (V : ℕ → ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    estVelVarBessel V xHat ΔT t = ((t : ℝ) / ((t : ℝ) - 1)) * estVelVar V xHat ΔT t := by
  rcases le_or_gt t 7 with ht | ht
  · rw [estVelVarBessel_eq_zero_of_le_seven V xHat ΔT ht,
      estVelVar_eq_zero_of_le_seven V xHat ΔT ht, mul_zero]
  · rw [estVelVarBessel_def, estVelVar_def]
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_mul_div_cancel₀' ht0 ((t : ℝ) - 1) _).symm

/-- For `8 ≤ t`, any nonzero speed residual on `8..t` makes `estVelVar` strictly smaller than
`estVelVarBessel`. -/
theorem estVelVar_lt_estVelVarBessel {p : ℕ} {V : ℕ → ℝ}
    {xHat : ℕ → EuclideanSpace ℝ (Fin p)} {ΔT : ℝ} {t : ℕ} (ht : 8 ≤ t)
    (hne : ∃ τ ∈ Finset.Icc 8 t, V τ ≠ estVelSpeed xHat ΔT τ) :
    estVelVar V xHat ΔT t < estVelVarBessel V xHat ΔT t := by
  rcases hne with ⟨τ, hτ, hτne⟩
  have hterm : 0 < (V τ - estVelSpeed xHat ΔT τ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hτne)
  have hsum : 0 < ∑ k ∈ Finset.Icc 8 t, (V k - estVelSpeed xHat ΔT k) ^ 2 :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (V k - estVelSpeed xHat ΔT k)) hτ)
  have ht_real : (8 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hlt : (t : ℝ) - 1 < (t : ℝ) := by linarith
  rw [estVelVar_def, estVelVarBessel_def]
  exact div_lt_div_of_pos_left hsum hden hlt

/-- Normalized velocity heading mean resultant length `\bar{\gamma}_i(t)` accumulated for
`τ > 7` and divided by `t`. -/
noncomputable def estVelMeanNorm {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) : ℝ :=
  ‖∑ τ ∈ Finset.Icc 8 t, unitDiff (v τ) (estVelDir xHat ΔT τ)‖ / t

/-- Definitional unfolding of `estVelMeanNorm`. -/
theorem estVelMeanNorm_def {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    estVelMeanNorm v xHat ΔT t =
      ‖∑ τ ∈ Finset.Icc 8 t, unitDiff (v τ) (estVelDir xHat ΔT τ)‖ / t := by rfl

/-- For `t ≤ 7`, `estVelMeanNorm` vanishes. -/
theorem estVelMeanNorm_eq_zero_of_le_seven {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) {t : ℕ} (ht : t ≤ 7) :
    estVelMeanNorm v xHat ΔT t = 0 := by
  rw [estVelMeanNorm_def, Finset.Icc_eq_empty (by omega)]
  simp

/-- `estVelMeanNorm` is always nonnegative. -/
theorem estVelMeanNorm_nonneg {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    0 ≤ estVelMeanNorm v xHat ΔT t :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg t)

/-- `estVelMeanNorm` is strictly less than `1` for every `t : ℕ` because at most `t - 7` terms
contribute while dividing by `t`. -/
theorem estVelMeanNorm_lt_one {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    estVelMeanNorm v xHat ΔT t < 1 := by
  rcases le_or_gt t 7 with ht | ht
  · rw [estVelMeanNorm_eq_zero_of_le_seven v xHat ΔT ht]
    norm_num
  · rw [estVelMeanNorm_def]
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    refine (div_lt_one ht_pos).mpr ?_
    have hcard_lt : ((Finset.Icc 8 t).card : ℝ) < t := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : t + 1 - 8 < t)
    calc
      ‖∑ τ ∈ Finset.Icc 8 t, unitDiff (v τ) (estVelDir xHat ΔT τ)‖
        ≤ ∑ τ ∈ Finset.Icc 8 t, ‖unitDiff (v τ) (estVelDir xHat ΔT τ)‖ := norm_sum_le _ _
      _ ≤ ∑ _τ ∈ Finset.Icc 8 t, (1 : ℝ) :=
          Finset.sum_le_sum fun τ _ ↦ norm_unitDiff_le_one _ _
      _ = ((Finset.Icc 8 t).card : ℝ) := by simp
      _ < t := hcard_lt

/-- Online estimated velocity vMF concentration parameter `\hat{\varkappa}_i(t+1)` using the
normalized residual mean norm `estVelMeanNorm`. -/
noncomputable def estVelKappa {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) : ℝ :=
  vmfKappaEst p (estVelMeanNorm v xHat ΔT t)

/-- Definitional unfolding of `estVelKappa`. -/
theorem estVelKappa_def {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p)) (ΔT : ℝ) (t : ℕ) :
    estVelKappa v xHat ΔT t = vmfKappaEst p (estVelMeanNorm v xHat ΔT t) := by rfl

/-- For `t ≤ 7`, `estVelKappa` vanishes. -/
theorem estVelKappa_eq_zero_of_le_seven {p : ℕ} (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) {t : ℕ} (ht : t ≤ 7) :
    estVelKappa v xHat ΔT t = 0 := by
  rw [estVelKappa_def, estVelMeanNorm_eq_zero_of_le_seven v xHat ΔT ht, vmfKappaEst_zero]

/-- For `1 ≤ p`, `estVelKappa` is unconditionally nonnegative. -/
theorem estVelKappa_nonneg {p : ℕ} (hp : 1 ≤ p) (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    0 ≤ estVelKappa v xHat ΔT t :=
  vmfKappaEst_nonneg hp (estVelMeanNorm_nonneg v xHat ΔT t) (estVelMeanNorm_lt_one v xHat ΔT t)

/-- For `1 ≤ p`, `estVelKappa` satisfies the linear lower bound
`(p : ℝ) * estVelMeanNorm v xHat ΔT t ≤ estVelKappa v xHat ΔT t`. -/
theorem estVelKappa_ge_mul {p : ℕ} (hp : 1 ≤ p) (v xHat : ℕ → EuclideanSpace ℝ (Fin p))
    (ΔT : ℝ) (t : ℕ) :
    (p : ℝ) * estVelMeanNorm v xHat ΔT t ≤ estVelKappa v xHat ΔT t :=
  vmfKappaEst_ge_mul hp (estVelMeanNorm_nonneg v xHat ΔT t) (estVelMeanNorm_lt_one v xHat ΔT t)

end VelocityEstimation

end Papers.arxiv_2304_05988
