module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12876.MatrixPullback
public import Papers.arxiv_2606_12876.SakrisonCodebooks
public import Papers.arxiv_2606_12876.TallGaussianLift
public import Papers.arxiv_2606_12876.WaterFilling

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Successive Refinability of Gaussian Weight Matrices Under Weighted Mean Squared Error

Formalizes the main theoretical results of Liza Babaoglu, Shuangyi Chen, and Ashish Khisti,
*"Multi-Bitwidth Quantization for LLMs Using Additive Codebooks"*, `arXiv:2606.12876v2`, under
standard Lean axioms:

1. **Theorem 4 (`\label{thm:Sakrison}`, Appendix F.1)**: Unified WMSE rate-distortion equivalence
   (`sakrison_wmse_rate_distortion_equivalence` for arbitrary shapes/ranks and
   `sakrison_wmse_rate_distortion_equivalence_square` for square invertible $\boldsymbol{X}$),
   combining output-law and Bochner/Lebesgue distortion equivalence, exact `rateDistortion` and
   `rateDistortionBits` equality with closed-form reverse water-filling, nonneg-spectrum KKT
   optimality, codebook pullback, operational rate correspondence, and structural recovery.
2. **Multi-Stage Matrix Gaussian Test Channel**: `OutputTestChannelSpace`,
   `outputTestChannelMeasure`, `outputVecSource`, `outputVecStageRecon`, `outputMatrixSource`,
   `outputMatrixStageRecon`, exact laws, stage-$k$ Frobenius MSE, and prefix error independence.
3. **Theorem 1 (`\label{thm:WMSE-SR-main}`, Section 4) and Theorem 5 (`\label{thm:WMSE-SR}`,
   Appendix F.2)**: Multi-stage successive refinement lifted to $\boldsymbol{\mathsf{W}}$ under
   $d_{\mathrm{WMSE}}$ across Case 1 (square invertible $\boldsymbol{X}$), Case 2 (tall
   full-column-rank $\boldsymbol{X}$ with orthogonal-complement Gaussian lift
   `tallTestChannelMeasure`, `weightMatrixSourceTallFull`, `hasLaw_weightMatrixSourceTallFull`),
   and Case 3 (wide full-row-rank $\boldsymbol{X}$ via compact SVD), plus the concrete
   $2 \times 2$ non-degenerate witness `exists_fin_two_wmse_successive_refinement_witness`.

## Main definitions

- `wmseWaterFillDistortion`, `wmseWaterFillRate`, `wmseWaterFillRateBase2`
- `OutputTestChannelSpace`, `outputTestChannelMeasure`, `outputVecSource`, `outputVecStageRecon`,
  `outputMatrixSource`, `outputMatrixStageRecon`
- `weightMatrixSourceSquare`, `weightMatrixStageReconSquare`, `weightMatrixSourceTall`,
  `weightMatrixStageReconTall`, `tallTestChannelMeasure`, `weightMatrixSourceTallFull`,
  `weightMatrixStageReconTallFull`, `CompactSVDFactorization.weightMatrixSourceWide`,
  `CompactSVDFactorization.weightMatrixStageReconWide`, `witnessDataMatrix`

## Main results

- `sakrison_wmse_rate_distortion_equivalence`, `sakrison_wmse_rate_distortion_equivalence_square`
- `hasLaw_outputMatrixSource`, `expectedMSE_outputMatrixStageRecon_succ`,
  `indepFun_outputMatrixStageError_prefix`, `hasLaw_weightMatrixSourceSquare`,
  `hasLaw_weightMatrixSourceTallFull`, `expectedWMSE_weightMatrixSourceTallFull_succ`,
  `indepFun_weightMatrixStageErrorTallFull_prefix`, `indepFun_weightedStageErrorTallFull_prefix`,
  `CompactSVDFactorization.hasLaw_weightMatrixSourceWide`
- `wmse_output_gaussian_successively_refinable`, `wmse_gaussian_successively_refinable`,
  `wmse_gaussian_successively_refinable_tall`, `wmse_gaussian_successively_refinable_wide`,
  `exists_fin_two_wmse_successive_refinement_witness`
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix InformationTheory InformationTheory.RateDistortion
open scoped BigOperators Kronecker Matrix ENNReal NNReal RealInnerProductSpace
  Papers.arxiv_2606_12876

namespace Papers.arxiv_2606_12876

/-! ### 1. Unified WMSE Rate-Distortion Equivalence Package -/

section SakrisonEquivalence

variable (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq ν]

/-- Reverse water-filling total distortion $\sum_p \min(\mu, \lambda_p)$ over the eigenvalues
$\{\lambda_p\}$ of $\boldsymbol{\Sigma}_{\mathsf{y}} = (\sigma_w^2 \boldsymbol{X}^\top
\boldsymbol{X}) \otimes \boldsymbol{I}_{d_{\mathrm{out}}}$ at water level `μ`. -/
noncomputable def wmseWaterFillDistortion (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) : ℝ :=
  waterFillTotalDistortion (outputEigenvalues ι σ_w X) μ
/-- Definitional unfolding of `wmseWaterFillDistortion`. -/
lemma wmseWaterFillDistortion_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) :
    wmseWaterFillDistortion ι σ_w X μ =
      waterFillTotalDistortion (outputEigenvalues ι σ_w X) μ := by rfl
/-- Reverse water-filling total rate (in nats) over the eigenvalues of
$\boldsymbol{\Sigma}_{\mathsf{y}}$ at water level `μ`. -/
noncomputable def wmseWaterFillRate (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) : ℝ :=
  waterFillRate (outputEigenvalues ι σ_w X) μ
/-- Definitional unfolding of `wmseWaterFillRate`. -/
lemma wmseWaterFillRate_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) :
    wmseWaterFillRate ι σ_w X μ = waterFillRate (outputEigenvalues ι σ_w X) μ := by rfl
/-- Reverse water-filling total rate (in bits, base 2) over the eigenvalues of
$\boldsymbol{\Sigma}_{\mathsf{y}}$ at water level `μ`. -/
noncomputable def wmseWaterFillRateBase2 (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) : ℝ :=
  waterFillRateBase2 (outputEigenvalues ι σ_w X) μ
/-- Definitional unfolding of `wmseWaterFillRateBase2`. -/
lemma wmseWaterFillRateBase2_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) :
    wmseWaterFillRateBase2 ι σ_w X μ = waterFillRateBase2 (outputEigenvalues ι σ_w X) μ := by rfl
/-- Conversion from `wmseWaterFillRate` (nats) to `wmseWaterFillRateBase2` (bits). -/
theorem wmseWaterFillRateBase2_eq_div_log_two (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) :
    wmseWaterFillRateBase2 ι σ_w X μ = wmseWaterFillRate ι σ_w X μ / Real.log 2 := by
  exact waterFillRateBase2_eq_div_log_two (outputEigenvalues ι σ_w X) μ
/-- Nonnegativity of `wmseWaterFillDistortion ι σ_w X μ` for `0 ≤ μ`. -/
theorem wmseWaterFillDistortion_nonneg (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ wmseWaterFillDistortion ι σ_w X μ := by
  rw [wmseWaterFillDistortion_def, waterFillTotalDistortion_def]
  exact Finset.sum_nonneg fun p _ ↦
    waterFillDistortion_nonneg hμ (outputEigenvalues_nonneg ι σ_w X p)
/-- Nonnegativity of `wmseWaterFillRate ι σ_w X μ` for `0 < μ`. -/
theorem wmseWaterFillRate_nonneg (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ wmseWaterFillRate ι σ_w X μ := by
  exact waterFillRate_nonneg (outputEigenvalues ι σ_w X) hμ
/-- Nonnegativity of `wmseWaterFillRateBase2 ι σ_w X μ` for `0 < μ`. -/
theorem wmseWaterFillRateBase2_nonneg (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ wmseWaterFillRateBase2 ι σ_w X μ := by
  exact waterFillRateBase2_nonneg (outputEigenvalues ι σ_w X) hμ
/-- At water level `μ = 0`, `wmseWaterFillDistortion ι σ_w X 0 = 0`. -/
@[simp, grind =]
theorem wmseWaterFillDistortion_zero (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    wmseWaterFillDistortion ι σ_w X 0 = 0 := by
  exact waterFillTotalDistortion_zero (outputEigenvalues_nonneg ι σ_w X)
/-- The reverse water-filling distortion `wmseWaterFillDistortion ι σ_w X μ` never exceeds
$\mathrm{tr}(\boldsymbol{\Sigma}_{\mathsf{y}}) = \sum_p \lambda_p$. -/
theorem wmseWaterFillDistortion_le_trace (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : ℝ) :
    wmseWaterFillDistortion ι σ_w X μ ≤ (outputCovMatrix ι σ_w X).trace := by
  rw [wmseWaterFillDistortion_def, trace_outputCovMatrix_eq_sum_outputEigenvalues]
  exact waterFillTotalDistortion_le_sum (outputEigenvalues ι σ_w X) μ
/-- When $\sigma_w \ne 0$ and $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit, every
eigenvalue $\lambda_p$ of $\boldsymbol{\Sigma}_{\mathsf{y}}$ is strictly positive. -/
theorem outputEigenvalues_pos_of_isUnit_transpose_mul_self {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) (p : ν × ι) :
    0 < outputEigenvalues ι σ_w X p := by
  have hPD : (outputCovMatrix ι σ_w X).PosDef := by
    rw [(posSemidef_outputCovMatrix ι σ_w X).posDef_iff_isUnit]
    let B : Matrix (ν × ι) (ν × ι) ℝ := ((σ_w ^ 2)⁻¹ • (Xᵀ * X)⁻¹) ⊗ₖ (1 : Matrix ι ι ℝ)
    have hσ2 : σ_w ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    refine isUnit_iff_exists.mpr ⟨B, ?_, ?_⟩
    · dsimp only [B]
      rw [outputCovMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ2, Matrix.mul_nonsing_inv (Xᵀ * X) hX,
        one_smul, Matrix.one_kronecker_one]
    · dsimp only [B]
      rw [outputCovMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ2, Matrix.nonsing_inv_mul (Xᵀ * X) hX,
        one_smul, Matrix.one_kronecker_one]
  rw [outputEigenvalues_def]
  exact hPD.eigenvalues_pos p
/-- For a square invertible matrix `X : Matrix κ κ ℝ` (`IsUnit X.det`) and $\sigma_w \ne 0$, every
eigenvalue $\lambda_p$ of $\boldsymbol{\Sigma}_{\mathsf{y}}$ is strictly positive. -/
theorem outputEigenvalues_pos_of_isUnit_det [DecidableEq κ] {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {X : Matrix κ κ ℝ} (hX : IsUnit X.det) (p : κ × ι) :
    0 < outputEigenvalues ι σ_w X p := by
  refine outputEigenvalues_pos_of_isUnit_transpose_mul_self ι hσ ?_ p
  rw [Matrix.det_mul, Matrix.det_transpose]; exact hX.mul hX
/-- For any target distortion $0 < D \le \mathrm{tr}(\boldsymbol{\Sigma}_{\mathsf{y}})$, there
exists a positive water level $\mu > 0$ achieving `wmseWaterFillDistortion ι σ_w X μ = D`. -/
theorem exists_wmseWaterLevel (σ_w : ℝ) (X : Matrix κ ν ℝ) {D : ℝ} (hD_pos : 0 < D)
    (hD_le : D ≤ (outputCovMatrix ι σ_w X).trace) :
    ∃ μ > 0, wmseWaterFillDistortion ι σ_w X μ = D := by
  rw [trace_outputCovMatrix_eq_sum_outputEigenvalues] at hD_le
  exact exists_waterLevel (outputEigenvalues_nonneg ι σ_w X) hD_pos hD_le
/-- Strict order-preserving correspondence between WMSE distortion budgets and water levels. -/
theorem wmseWaterLevel_lt_of_distortion_lt {σ_w : ℝ} {X : Matrix κ ν ℝ} {μ₁ μ₂ D₁ D₂ : ℝ}
    (h₁ : wmseWaterFillDistortion ι σ_w X μ₁ = D₁)
    (h₂ : wmseWaterFillDistortion ι σ_w X μ₂ = D₂) (hD : D₂ < D₁) : μ₂ < μ₁ := by
  exact waterLevel_lt_of_distortion_lt h₁ h₂ hD
/-- Uniqueness of the WMSE water level $\mu$ for any target distortion
$D < \mathrm{tr}(\boldsymbol{\Sigma}_{\mathsf{y}})$. -/
theorem wmseWaterLevel_unique_of_lt_trace {σ_w : ℝ} {X : Matrix κ ν ℝ} {μ₁ μ₂ D : ℝ}
    (h₁ : wmseWaterFillDistortion ι σ_w X μ₁ = D) (h₂ : wmseWaterFillDistortion ι σ_w X μ₂ = D)
    (hD : D < (outputCovMatrix ι σ_w X).trace) : μ₁ = μ₂ := by
  rw [trace_outputCovMatrix_eq_sum_outputEigenvalues] at hD
  exact waterLevel_unique_of_lt_sum h₁ h₂ hD
/-- Global constrained-minimization optimality of `wmseWaterFillRate` (in nats). -/
theorem wmseWaterFillRate_le_of_sum_le {σ_w : ℝ} {X : Matrix κ ν ℝ} {D_p : ν × ι → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hlam : ∀ p, 0 < outputEigenvalues ι σ_w X p) (hD_pos : ∀ p, 0 < D_p p)
    (hD_le : ∀ p, D_p p ≤ outputEigenvalues ι σ_w X p)
    (hsum : ∑ p : ν × ι, D_p p ≤ wmseWaterFillDistortion ι σ_w X μ) :
    wmseWaterFillRate ι σ_w X μ ≤
      (2 : ℝ)⁻¹ * ∑ p : ν × ι, Real.log (outputEigenvalues ι σ_w X p / D_p p) := by
  exact waterFillRate_le_of_sum_le hμ hlam hD_pos hD_le hsum
/-- Global constrained-minimization optimality of `wmseWaterFillRateBase2` (in bits, base 2). -/
theorem wmseWaterFillRateBase2_le_of_sum_le {σ_w : ℝ} {X : Matrix κ ν ℝ} {D_p : ν × ι → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hlam : ∀ p, 0 < outputEigenvalues ι σ_w X p)
    (hD_pos : ∀ p, 0 < D_p p) (hD_le : ∀ p, D_p p ≤ outputEigenvalues ι σ_w X p)
    (hsum : ∑ p : ν × ι, D_p p ≤ wmseWaterFillDistortion ι σ_w X μ) :
    wmseWaterFillRateBase2 ι σ_w X μ ≤
      (2 : ℝ)⁻¹ * ∑ p : ν × ι, Real.logb 2 (outputEigenvalues ι σ_w X p / D_p p) := by
  exact waterFillRateBase2_le_of_sum_le hμ hlam hD_pos hD_le hsum
/-- Uniqueness of the optimal reverse water-filling distortion allocation for
$\boldsymbol{\Sigma}_{\mathsf{y}}$. -/
theorem wmseWaterFillRate_eq_iff_forall_eq {σ_w : ℝ} {X : Matrix κ ν ℝ} {D_p : ν × ι → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hlam : ∀ p, 0 < outputEigenvalues ι σ_w X p)
    (hD_pos : ∀ p, 0 < D_p p) (hD_le : ∀ p, D_p p ≤ outputEigenvalues ι σ_w X p)
    (hsum : ∑ p : ν × ι, D_p p ≤ wmseWaterFillDistortion ι σ_w X μ) :
    (2 : ℝ)⁻¹ * ∑ p : ν × ι, Real.log (outputEigenvalues ι σ_w X p / D_p p) =
        wmseWaterFillRate ι σ_w X μ ↔
      ∀ p : ν × ι, D_p p = waterFillDistortion μ (outputEigenvalues ι σ_w X p) := by
  exact waterFillRate_eq_iff_forall_eq hμ hlam hD_pos hD_le hsum
/-- **Theorem 4 (`\label{thm:Sakrison}`, Appendix F.1) — Unified WMSE Rate-Distortion Equivalence**:
For any Gaussian weight matrix `W` with law `iidGaussianMatrixMeasure ι κ σ_w` on `(Ω, P)` and any
deterministic calibration matrix `X : Matrix κ ν ℝ` (all shapes and ranks, including singular `X`
and `σ_w = 0`), establishes: (a) output law and Bochner/Lebesgue distortion equivalence plus
zero-reconstruction integrability; (b) exact `rateDistortion` and `rateDistortionBits` equality,
closed-form reverse water-filling formulas, and KKT optimality without eigenvalue positivity
guards; and (c) universal block-code pullback, operational bit-rate transfer, and tall/wide
structural recovery. -/
theorem sakrison_wmse_rate_distortion_equivalence {Ω : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    {P : Measure Ω} {W : Ω → Matrix ι κ ℝ} {σ_w : ℝ}
    (hW : HasLaw W (iidGaussianMatrixMeasure ι κ σ_w) P) (X : Matrix κ ν ℝ) :
    (HasLaw (fun ω ↦ W ω * X) ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) P ∧
      (∀ W_hat : Ω → Matrix ι κ ℝ,
        expectedWMSE P W W_hat X = expectedMSE P (fun ω ↦ W ω * X) (fun ω ↦ W_hat ω * X)) ∧
      (∀ W_hat : Ω → Matrix ι κ ℝ,
        (∫⁻ ω, ENNReal.ofReal (rawWMSE (W ω) (W_hat ω) X) ∂P) =
          ∫⁻ ω, ENNReal.ofReal (frobeniusSq (W ω * X - W_hat ω * X)) ∂P) ∧
      Integrable (fun ω ↦ rawWMSE (W ω) 0 X) P) ∧
    ((∀ D : ℝ,
        rateDistortion (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
          rateDistortion ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
            (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D) ∧
      (∀ D : ℝ,
        rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
          rateDistortionBits ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
            (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D) ∧
      (∀ D : ℝ, 0 < D →
        rateDistortion (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
          ENNReal.ofReal (waterFillRate (outputEigenvalues ι σ_w X)
            (waterFillLevel (outputEigenvalues ι σ_w X) D))) ∧
      (∀ D : ℝ, 0 < D →
        rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
          ENNReal.ofReal (waterFillRateBase2 (outputEigenvalues ι σ_w X)
            (waterFillLevel (outputEigenvalues ι σ_w X) D))) ∧
      (∀ (μ : ℝ) (D_p : ν × ι → ℝ),
        0 < μ → (∀ p, 0 ≤ D_p p) → (∀ p, D_p p ≤ outputEigenvalues ι σ_w X p) →
        (∀ p, 0 < outputEigenvalues ι σ_w X p → 0 < D_p p) →
        ∑ p : ν × ι, D_p p ≤ wmseWaterFillDistortion ι σ_w X μ →
        wmseWaterFillRate ι σ_w X μ ≤
          (2 : ℝ)⁻¹ * ∑ p : ν × ι, Real.log (outputEigenvalues ι σ_w X p / D_p p) ∧
        wmseWaterFillRateBase2 ι σ_w X μ ≤
          (2 : ℝ)⁻¹ * ∑ p : ν × ι, Real.logb 2 (outputEigenvalues ι σ_w X p / D_p p))) ∧
    ((∀ (M L : ℕ) (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L),
        (pullbackBlockCode X C_Y).rateBits = C_Y.rateBits ∧
        (pullbackBlockCode X C_Y).expectedDistortion (iidGaussianMatrixMeasure ι κ σ_w)
            (fun W W_hat ↦ rawWMSE W W_hat X) ≤
          C_Y.expectedDistortion ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
            (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat))) ∧
      (∀ D R : ℝ,
        IsOperationalRateBits ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
            (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D R →
          IsOperationalRateBits (iidGaussianMatrixMeasure ι κ σ_w)
            (fun W W_hat ↦ rawWMSE W W_hat X) D R) ∧
      (IsUnit (Xᵀ * X).det → ∀ Y_hat : Ω → Matrix ι ν ℝ,
        expectedWMSE P W (fun ω ↦ recoverWeightTall (Y_hat ω) X) X =
          expectedMSE P (fun ω ↦ W ω * X) Y_hat) ∧
      (∀ (svd : CompactSVDFactorization X) (Y_tilde_hat : Ω → Matrix ι κ ℝ),
        expectedWMSE P W (fun ω ↦ svd.recoverWeightWide (Y_tilde_hat ω)) X =
          expectedMSE P (fun ω ↦ svd.surrogateOutput (W ω)) Y_tilde_hat)) := by
  refine ⟨⟨(expectedWMSE_eq_expectedMSE_hasLaw hW 0 X).1,
    fun W_hat ↦ (expectedWMSE_eq_expectedMSE_hasLaw hW W_hat X).2.1,
    fun W_hat ↦ (expectedWMSE_eq_expectedMSE_hasLaw hW W_hat X).2.2,
    integrable_rawWMSE_zero_of_hasLaw hW X⟩,
    ⟨fun D ↦ rateDistortion_wmse_eq_rateDistortion_outputMSE _ X D,
     fun D ↦ rateDistortionBits_wmse_eq_rateDistortionBits_outputMSE _ X D,
     fun _ hD ↦ rateDistortion_wmse_eq_waterFillRate ι σ_w X hD,
     fun _ hD ↦ rateDistortionBits_wmse_eq_waterFillRateBase2 ι σ_w X hD,
     fun _ _ hμ hD_nn hD_le hD_pos hsum ↦
       ⟨waterFillRate_le_of_sum_le_nonneg hμ (outputEigenvalues_nonneg ι σ_w X) hD_nn hD_le hD_pos
          hsum,
        waterFillRateBase2_le_of_sum_le_nonneg hμ (outputEigenvalues_nonneg ι σ_w X) hD_nn hD_le
          hD_pos hsum⟩⟩,
    ⟨fun _ _ C_Y ↦ ⟨rateBits_pullbackBlockCode X C_Y,
       expectedDistortion_pullbackBlockCode_le _ X C_Y⟩,
     fun D R hY ↦ isOperationalRateBits_wmse_of_outputMSE _ X D R hY,
     fun hX_tall Y_hat ↦ expectedWMSE_recoverWeightTall P W Y_hat hX_tall,
     fun svd Y_tilde_hat ↦ svd.expectedWMSE_recoverWeightWide P W Y_tilde_hat⟩⟩

omit [Fintype ν] [DecidableEq ν] in
/-- **Theorem 4 (Square Invertible Specialization)**:
For a square invertible calibration matrix `X : Matrix κ κ ℝ` (`IsUnit X.det`), strengthens the
codebook correspondence to the exact bijection `blockCodeEquivOfIsUnitDet hX`, exact distortion
preservation under both `pushforwardBlockCode` and `pullbackBlockCode`, full operational bit-rate
equivalence (`↔`), and exact Case-1 square weight recovery. -/
theorem sakrison_wmse_rate_distortion_equivalence_square {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq κ] {P : Measure Ω} {W : Ω → Matrix ι κ ℝ} {σ_w : ℝ}
    (hW : HasLaw W (iidGaussianMatrixMeasure ι κ σ_w) P) {X : Matrix κ κ ℝ} (hX : IsUnit X.det) :
    HasLaw (fun ω ↦ W ω * X) ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) P ∧
    (∀ M L : ℕ, Function.Bijective (blockCodeEquivOfIsUnitDet (ι := ι) (M := M) (L := L) hX)) ∧
    (∀ (M L : ℕ) (C_W : BlockSourceCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) M L),
      (pushforwardBlockCode X C_W).rateBits = C_W.rateBits ∧
      (pushforwardBlockCode X C_W).expectedDistortion
          ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
          (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) =
        C_W.expectedDistortion (iidGaussianMatrixMeasure ι κ σ_w)
          (fun W W_hat ↦ rawWMSE W W_hat X)) ∧
    (∀ (M L : ℕ) (C_Y : BlockSourceCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) M L),
      (pullbackBlockCode X C_Y).rateBits = C_Y.rateBits ∧
      (pullbackBlockCode X C_Y).expectedDistortion (iidGaussianMatrixMeasure ι κ σ_w)
          (fun W W_hat ↦ rawWMSE W W_hat X) =
        C_Y.expectedDistortion ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
          (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat))) ∧
    (∀ D R : ℝ,
      IsOperationalRateBits (iidGaussianMatrixMeasure ι κ σ_w)
          (fun W W_hat ↦ rawWMSE W W_hat X) D R ↔
        IsOperationalRateBits ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
          (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D R) ∧
    (∀ Y_hat : Ω → Matrix ι κ ℝ,
      expectedWMSE P W (fun ω ↦ recoverWeightSquare (Y_hat ω) X) X =
        expectedMSE P (fun ω ↦ W ω * X) Y_hat) := by
  refine ⟨(expectedWMSE_eq_expectedMSE_hasLaw hW 0 X).1,
    fun M L ↦ (blockCodeEquivOfIsUnitDet (ι := ι) (M := M) (L := L) hX).bijective,
    fun _ _ C_W ↦ ⟨rateBits_pushforwardBlockCode X C_W,
      expectedDistortion_pushforwardBlockCode _ hX C_W⟩,
    fun _ _ C_Y ↦ ⟨rateBits_pullbackBlockCode X C_Y,
      expectedDistortion_pullbackBlockCode_of_isUnit_det _ hX C_Y⟩,
    fun D R ↦ isOperationalRateBits_wmse_iff_outputMSE_of_isUnit_det _ hX D R,
    fun Y_hat ↦ expectedWMSE_recoverWeightSquare P W Y_hat hX⟩

end SakrisonEquivalence

/-! ### 2. Multi-Stage Matrix Gaussian Test Channel for $\boldsymbol{\mathsf{Y}} =
\boldsymbol{\mathsf{W}}\boldsymbol{X}$ -/

section OutputTestChannel

/-- Sample space `(ν × ι) → Fin (K + 1) → ℝ` of the `K`-stage eigenbasis Gaussian test channel. -/
abbrev OutputTestChannelSpace (K : ℕ) (ι ν : Type*) : Type _ := (ν × ι) → Fin (K + 1) → ℝ

variable {K : ℕ} (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq ν]

/-- Canonical product Gaussian probability measure on `OutputTestChannelSpace K ι ν`. -/
noncomputable def outputTestChannelMeasure (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : Fin K → ℝ) :
    Measure (OutputTestChannelSpace K ι ν) :=
  vectorGaussianTestChannelMeasure (waterFillStageSchedule (outputEigenvalues ι σ_w X) μ)
/-- Definitional unfolding of `outputTestChannelMeasure`. -/
lemma outputTestChannelMeasure_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : Fin K → ℝ) :
    outputTestChannelMeasure ι σ_w X μ =
      vectorGaussianTestChannelMeasure (waterFillStageSchedule (outputEigenvalues ι σ_w X) μ) := by
  rfl
/-- `outputTestChannelMeasure ι σ_w X μ` is a probability measure for every schedule `μ`. -/
scoped instance isProbabilityMeasure_outputTestChannelMeasure (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (μ : Fin K → ℝ) : IsProbabilityMeasure (outputTestChannelMeasure ι σ_w X μ) := by
  rw [outputTestChannelMeasure_def]; infer_instance
/-- Vectorized output source random variable
$\boldsymbol{\mathsf{y}}(\omega) = \boldsymbol{U} \widetilde{\boldsymbol{\mathsf{y}}}(\omega) \in
\mathbb{R}^{\nu \times \iota}$ obtained by rotating `vectorGaussianSourceRV ω`. -/
noncomputable def outputVecSource (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) : EuclideanSpace ℝ (ν × ι) :=
  (outputEigenBasisMatrix ι σ_w X).toEuclideanLin (WithLp.toLp 2 (vectorGaussianSourceRV ω))
/-- Definitional unfolding of `outputVecSource`. -/
lemma outputVecSource_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (ω : OutputTestChannelSpace K ι ν) :
    outputVecSource ι σ_w X ω =
      (outputEigenBasisMatrix ι σ_w X).toEuclideanLin
        (WithLp.toLp 2 (vectorGaussianSourceRV ω)) := by rfl
/-- Measurability of `outputVecSource ι σ_w X`. -/
@[fun_prop]
theorem measurable_outputVecSource (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    Measurable (outputVecSource (K := K) ι σ_w X) := by
  exact ((outputEigenBasisMatrix ι σ_w X).toEuclideanLin.toContinuousLinearMap.measurable.comp
    (WithLp.measurable_toLp 2 _)).comp measurable_vectorGaussianSourceRV
/-- Stage-`k` vectorized output reconstruction
$\widehat{\boldsymbol{\mathsf{y}}}^{(k)}(\omega) =
\boldsymbol{U} \widehat{\widetilde{\boldsymbol{\mathsf{y}}}}^{(k)}(\omega)$ for
`k : Fin (K + 1)`. -/
noncomputable def outputVecStageRecon (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν) : EuclideanSpace ℝ (ν × ι) :=
  (outputEigenBasisMatrix ι σ_w X).toEuclideanLin (WithLp.toLp 2 (vectorGaussianStageRecon k ω))
/-- Definitional unfolding of `outputVecStageRecon`. -/
lemma outputVecStageRecon_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν) :
    outputVecStageRecon ι σ_w X k ω =
      (outputEigenBasisMatrix ι σ_w X).toEuclideanLin
        (WithLp.toLp 2 (vectorGaussianStageRecon k ω)) := by rfl
/-- Measurability of `outputVecStageRecon ι σ_w X k`. -/
@[fun_prop]
theorem measurable_outputVecStageRecon (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1)) :
    Measurable (outputVecStageRecon (K := K) ι σ_w X k) := by
  exact ((outputEigenBasisMatrix ι σ_w X).toEuclideanLin.toContinuousLinearMap.measurable.comp
    (WithLp.measurable_toLp 2 _)).comp (measurable_vectorGaussianStageRecon k)
/-- At stage `0`, `outputVecStageRecon` vanishes identically. -/
@[simp, grind =]
theorem outputVecStageRecon_zero (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) : outputVecStageRecon ι σ_w X 0 ω = 0 := by
  simp [outputVecStageRecon_def]
/-- Reconstructed matrix output source
$\boldsymbol{\mathsf{Y}}(\omega) = \mathrm{vec}^{-1}(\boldsymbol{\mathsf{y}}(\omega)) \in
\mathbb{R}^{\iota \times \nu}$ on `OutputTestChannelSpace K ι ν`. -/
noncomputable def outputMatrixSource (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) : Matrix ι ν ℝ :=
  (TauCeti.matrixVecMeasurableEquiv 2).symm (outputVecSource ι σ_w X ω)
/-- Definitional unfolding of `outputMatrixSource`. -/
lemma outputMatrixSource_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (ω : OutputTestChannelSpace K ι ν) :
    outputMatrixSource ι σ_w X ω =
      (TauCeti.matrixVecMeasurableEquiv 2).symm (outputVecSource ι σ_w X ω) := by rfl
/-- Measurability of `outputMatrixSource ι σ_w X`. -/
@[fun_prop]
theorem measurable_outputMatrixSource (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    Measurable (outputMatrixSource (K := K) ι σ_w X) := by
  exact (MeasurableEquiv.measurable _).comp (measurable_outputVecSource ι σ_w X)
/-- Stage-`k` reconstructed output matrix
$\widehat{\boldsymbol{\mathsf{Y}}}^{(k)}(\omega) =
\mathrm{vec}^{-1}(\widehat{\boldsymbol{\mathsf{y}}}^{(k)}(\omega)) \in
\mathbb{R}^{\iota \times \nu}$ for `k : Fin (K + 1)`. -/
noncomputable def outputMatrixStageRecon (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν) : Matrix ι ν ℝ :=
  (TauCeti.matrixVecMeasurableEquiv 2).symm (outputVecStageRecon ι σ_w X k ω)
/-- Definitional unfolding of `outputMatrixStageRecon`. -/
lemma outputMatrixStageRecon_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν) :
    outputMatrixStageRecon ι σ_w X k ω =
      (TauCeti.matrixVecMeasurableEquiv 2).symm (outputVecStageRecon ι σ_w X k ω) := by rfl
/-- Measurability of `outputMatrixStageRecon ι σ_w X k`. -/
@[fun_prop]
theorem measurable_outputMatrixStageRecon (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1)) :
    Measurable (outputMatrixStageRecon (K := K) ι σ_w X k) := by
  exact (MeasurableEquiv.measurable _).comp (measurable_outputVecStageRecon ι σ_w X k)
/-- At stage `0`, the initial output matrix reconstruction vanishes identically. -/
@[simp, grind =]
theorem outputMatrixStageRecon_zero (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) : outputMatrixStageRecon ι σ_w X 0 ω = 0 := by
  ext i j; simp [outputMatrixStageRecon_def]
/-- Column-stacking vectorization of `outputMatrixSource` recovers `outputVecSource`. -/
@[simp, grind =]
theorem toLp_vec_outputMatrixSource (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) :
    WithLp.toLp 2 (outputMatrixSource ι σ_w X ω).vec = outputVecSource ι σ_w X ω := by
  rw [← TauCeti.matrixVecMeasurableEquiv_apply 2, outputMatrixSource_def,
    MeasurableEquiv.apply_symm_apply]
/-- Column-stacking vectorization of `outputMatrixStageRecon k` recovers
`outputVecStageRecon k`. -/
@[simp, grind =]
theorem toLp_vec_outputMatrixStageRecon (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν) :
    WithLp.toLp 2 (outputMatrixStageRecon ι σ_w X k ω).vec = outputVecStageRecon ι σ_w X k ω := by
  rw [← TauCeti.matrixVecMeasurableEquiv_apply 2, outputMatrixStageRecon_def,
    MeasurableEquiv.apply_symm_apply]

private theorem hasLaw_toLp_vectorGaussianSourceRV {α : Type*} [Fintype α] [DecidableEq α]
    {D : Fin (K + 1) → α → ℝ} (hD : ∀ i, Antitone (fun k ↦ D k i))
    (hD_nonneg : ∀ i, 0 ≤ D (Fin.last K) i) :
    HasLaw (fun ω : α → Fin (K + 1) → ℝ ↦ WithLp.toLp 2 (vectorGaussianSourceRV ω))
      (multivariateGaussian 0 (Matrix.diagonal (D 0))) (vectorGaussianTestChannelMeasure D) where
  aemeasurable := ((WithLp.measurable_toLp 2 _).comp measurable_vectorGaussianSourceRV).aemeasurable
  map_eq := by
    have h0_nonneg : ∀ i : α, 0 ≤ D 0 i := fun i ↦
      le_trans (hD_nonneg i) (hD i (Fin.zero_le (Fin.last K)))
    have hcomp : (fun ω : α → Fin (K + 1) → ℝ ↦ WithLp.toLp 2 (vectorGaussianSourceRV ω)) =
        WithLp.toLp 2 ∘ vectorGaussianSourceRV := rfl
    rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) measurable_vectorGaussianSourceRV,
      vectorGaussianTestChannelMeasure_def,
      show (vectorGaussianSourceRV (K := K) (ι := α)) =
        fun (ω : α → Fin (K + 1) → ℝ) (i : α) ↦ gaussianSourceRV (ω i) from
        funext₂ fun ω i ↦ vectorGaussianSourceRV_apply ω i,
      Measure.pi_map_pi (fun _ ↦ measurable_gaussianSourceRV.aemeasurable)]
    have hsrc : (fun i : α ↦ (gaussianTestChannelMeasure (fun k ↦ D k i)).map gaussianSourceRV) =
        fun i : α ↦ gaussianReal 0 (D 0 i).toNNReal :=
      funext fun i ↦ (hasLaw_gaussianSourceRV (hD i) (hD_nonneg i)).map_eq
    rw [hsrc, map_toLp_pi_gaussianReal h0_nonneg]

private lemma waterFillStageSchedule_last_outputEigenvalues_nonneg
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : Fin K → ℝ} (hμ_nonneg : ∀ j, 0 ≤ μ j) (p : ν × ι) :
    0 ≤ waterFillStageSchedule (outputEigenvalues ι σ_w X) μ (Fin.last K) p := by
  induction K with
  | zero =>
      rw [show (Fin.last 0 : Fin 1) = 0 from rfl, waterFillStageSchedule_zero]
      exact outputEigenvalues_nonneg ι σ_w X p
  | succ m =>
      rw [show (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ from rfl,
        waterFillStageSchedule_succ]
      exact waterFillDistortion_nonneg (hμ_nonneg (Fin.last m)) (outputEigenvalues_nonneg ι σ_w X p)

/-- Under `outputTestChannelMeasure ι σ_w X μ` with `Antitone μ` and `∀ j, 0 ≤ μ j`, the
eigenbasis Gaussian source `WithLp.toLp 2 ∘ vectorGaussianSourceRV` has diagonal multivariate
Gaussian law $\mathcal{N}(\boldsymbol{0}, \mathrm{diag}(\lambda))$. -/
theorem hasLaw_eigenbasisVecSource (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : Fin K → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) :
    HasLaw (fun ω : OutputTestChannelSpace K ι ν ↦ WithLp.toLp 2 (vectorGaussianSourceRV ω))
      (multivariateGaussian 0 (Matrix.diagonal (outputEigenvalues ι σ_w X)))
      (outputTestChannelMeasure ι σ_w X μ) := by
  have h0 : waterFillStageSchedule (outputEigenvalues ι σ_w X) μ 0 =
      outputEigenvalues ι σ_w X := funext fun p ↦ waterFillStageSchedule_zero _ _ p
  rw [← h0, outputTestChannelMeasure_def]
  exact hasLaw_toLp_vectorGaussianSourceRV
    (antitone_waterFillStageSchedule (outputEigenvalues ι σ_w X) hμ)
    (waterFillStageSchedule_last_outputEigenvalues_nonneg ι σ_w X hμ_nonneg)
/-- Under `outputTestChannelMeasure ι σ_w X μ` with `Antitone μ` and `∀ j, 0 ≤ μ j`, the rotated
vector source `outputVecSource ι σ_w X` has exact multivariate Gaussian law
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_{\mathsf{y}})$. -/
theorem hasLaw_outputVecSource (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : Fin K → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) :
    HasLaw (outputVecSource ι σ_w X) (multivariateGaussian 0 (outputCovMatrix ι σ_w X))
      (outputTestChannelMeasure ι σ_w X μ) where
  aemeasurable := (measurable_outputVecSource ι σ_w X).aemeasurable
  map_eq := by
    have hlaw := hasLaw_eigenbasisVecSource ι σ_w X hμ hμ_nonneg
    have hrot : Measurable (fun y_tilde : EuclideanSpace ℝ (ν × ι) ↦
        (outputEigenBasisMatrix ι σ_w X).toEuclideanLin y_tilde) :=
      (outputEigenBasisMatrix ι σ_w X).toEuclideanLin.toContinuousLinearMap.measurable
    have hsrc : Measurable
        (fun ω : OutputTestChannelSpace K ι ν ↦ WithLp.toLp 2 (vectorGaussianSourceRV ω)) :=
      (WithLp.measurable_toLp 2 _).comp measurable_vectorGaussianSourceRV
    have hcomp : (outputVecSource (K := K) ι σ_w X) =
        (fun y_tilde ↦ (outputEigenBasisMatrix ι σ_w X).toEuclideanLin y_tilde) ∘
          (fun ω ↦ WithLp.toLp 2 (vectorGaussianSourceRV ω)) := rfl
    rw [hcomp, ← Measure.map_map hrot hsrc, hlaw.map_eq,
      map_outputEigenBasisMatrix_multivariateGaussian_diagonal]
/-- Under `outputTestChannelMeasure ι σ_w X μ` with `Antitone μ` and `∀ j, 0 ≤ μ j`, the
unvectorized matrix source `outputMatrixSource ι σ_w X` has exact matrix-normal law
$\mathcal{MN}(\boldsymbol{0}, \sigma_w^2 \boldsymbol{I}_{d_{\mathrm{out}}},
\boldsymbol{X}^\top \boldsymbol{X})$. -/
theorem hasLaw_outputMatrixSource (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : Fin K → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) :
    HasLaw (outputMatrixSource ι σ_w X)
      (TauCeti.Probability.matrixNormalMeasure 0 ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (Xᵀ * X))
      (outputTestChannelMeasure ι σ_w X μ) where
  aemeasurable := (measurable_outputMatrixSource ι σ_w X).aemeasurable
  map_eq := by
    have hlaw := hasLaw_outputVecSource ι σ_w X hμ hμ_nonneg
    have hU : ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ_w)
    have hV : (Xᵀ * X).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self X
    have hkron : (Xᵀ * X) ⊗ₖ ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) = outputCovMatrix ι σ_w X := by
      rw [Matrix.kronecker_smul, ← Matrix.smul_kronecker, outputCovMatrix_def]
    have hcomp : (outputMatrixSource (K := K) ι σ_w X) =
        (TauCeti.matrixVecMeasurableEquiv 2).symm ∘ outputVecSource ι σ_w X := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _)
      (measurable_outputVecSource ι σ_w X), hlaw.map_eq,
      TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0 hU hV]
    simp [hkron]
/-- Exact stage-`k.succ` matrix mean squared error under `outputTestChannelMeasure ι σ_w X μ`:
$\mathbb{E}[\|\boldsymbol{\mathsf{Y}} - \widehat{\boldsymbol{\mathsf{Y}}}^{(k+1)}\|_F^2] =
\mathrm{wmseWaterFillDistortion}\;\iota\;\sigma_w\;\boldsymbol{X}\;\mu_k$. -/
theorem expectedMSE_outputMatrixStageRecon_succ (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : Fin K → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) (k : Fin K) :
    expectedMSE (outputTestChannelMeasure ι σ_w X μ)
        (outputMatrixSource ι σ_w X) (outputMatrixStageRecon ι σ_w X k.succ) =
      wmseWaterFillDistortion ι σ_w X (μ k) := by
  rw [expectedMSE_eq_expectedVecMSE]
  simp_rw [toLp_vec_outputMatrixSource, toLp_vec_outputMatrixStageRecon, outputVecSource_def,
    outputVecStageRecon_def, expectedVecMSE_outputEigenBasisMatrix_toEuclideanLin]
  rw [expectedVecMSE_def]
  have hnorm : (fun ω : OutputTestChannelSpace K ι ν ↦
      ‖WithLp.toLp 2 (vectorGaussianSourceRV ω) -
        WithLp.toLp 2 (vectorGaussianStageRecon k.succ ω)‖ ^ 2) =
      fun ω ↦ ∑ p : ν × ι,
        (vectorGaussianSourceRV ω p - vectorGaussianStageRecon k.succ ω p) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hnorm, outputTestChannelMeasure_def, wmseWaterFillDistortion_def]
  exact integral_sum_sq_vectorGaussianStageError_waterFillStageSchedule
    (outputEigenvalues_nonneg ι σ_w X) hμ_nonneg hμ k

private def eigenbasisToMatrix (σ_w : ℝ) (X : Matrix κ ν ℝ) (v : ν × ι → ℝ) : Matrix ι ν ℝ :=
  (TauCeti.matrixVecMeasurableEquiv 2).symm
    ((outputEigenBasisMatrix ι σ_w X).toEuclideanLin (WithLp.toLp 2 v))
private lemma measurable_eigenbasisToMatrix (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    Measurable (eigenbasisToMatrix ι σ_w X) :=
  (MeasurableEquiv.measurable _).comp
    (((outputEigenBasisMatrix ι σ_w X).toEuclideanLin.toContinuousLinearMap.measurable).comp
      (WithLp.measurable_toLp 2 _))
private lemma eigenbasisToMatrix_sub (σ_w : ℝ) (X : Matrix κ ν ℝ) (u v : ν × ι → ℝ) :
    eigenbasisToMatrix ι σ_w X (u - v) =
      eigenbasisToMatrix ι σ_w X u - eigenbasisToMatrix ι σ_w X v := by
  ext i j; simp [eigenbasisToMatrix, WithLp.toLp_sub, map_sub]

/-- **Output Matrix Markov-Chain Prefix Error Independence**:
At every stage `k : Fin (K + 1)`, the output matrix residual error
$\boldsymbol{\mathsf{Y}} - \widehat{\boldsymbol{\mathsf{Y}}}^{(k)}$ is jointly independent of
the prefix tuple $(\widehat{\boldsymbol{\mathsf{Y}}}^{(j)})_{j \le k}$. -/
theorem indepFun_outputMatrixStageError_prefix (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : Fin K → ℝ)
    (k : Fin (K + 1)) :
    IndepFun (fun ω ↦ outputMatrixSource ι σ_w X ω - outputMatrixStageRecon ι σ_w X k ω)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ outputMatrixStageRecon ι σ_w X j.val ω)
      (outputTestChannelMeasure ι σ_w X μ) := by
  have hind := (indepFun_vectorGaussianStageError_prefix
    (waterFillStageSchedule (outputEigenvalues ι σ_w X) μ) k).comp
    (measurable_eigenbasisToMatrix ι σ_w X)
    (measurable_pi_iff.mpr fun j : {j : Fin (K + 1) // j ≤ k} ↦
      (measurable_eigenbasisToMatrix ι σ_w X).comp (measurable_pi_apply j))
  have h1 : eigenbasisToMatrix ι σ_w X ∘
      (fun (ω : OutputTestChannelSpace K ι ν) p ↦
        vectorGaussianSourceRV ω p - vectorGaussianStageRecon k ω p) =
      fun ω ↦ outputMatrixSource ι σ_w X ω - outputMatrixStageRecon ι σ_w X k ω := by
    funext ω
    exact eigenbasisToMatrix_sub ι σ_w X (vectorGaussianSourceRV ω) (vectorGaussianStageRecon k ω)
  rwa [h1] at hind
/-- **Output Matrix Stage-Increment Independence**:
At every refinement step `k : Fin K`, the output matrix increment
$\widehat{\boldsymbol{\mathsf{Y}}}^{(k+1)} - \widehat{\boldsymbol{\mathsf{Y}}}^{(k)}$ is
independent of the current reconstruction $\widehat{\boldsymbol{\mathsf{Y}}}^{(k)}$. -/
theorem indepFun_outputMatrixIncrement_stageRecon (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : Fin K → ℝ)
    (k : Fin K) :
    IndepFun
      (fun ω ↦ outputMatrixStageRecon ι σ_w X k.succ ω -
        outputMatrixStageRecon ι σ_w X k.castSucc ω)
      (outputMatrixStageRecon ι σ_w X k.castSucc) (outputTestChannelMeasure ι σ_w X μ) := by
  have hind := (indepFun_vectorGaussianIncrement_vectorGaussianStageRecon
    (waterFillStageSchedule (outputEigenvalues ι σ_w X) μ) k).comp
    (measurable_eigenbasisToMatrix ι σ_w X) (measurable_eigenbasisToMatrix ι σ_w X)
  have h1 : eigenbasisToMatrix ι σ_w X ∘ vectorGaussianIncrement k.castSucc =
      fun ω : OutputTestChannelSpace K ι ν ↦
        outputMatrixStageRecon ι σ_w X k.succ ω - outputMatrixStageRecon ι σ_w X k.castSucc ω := by
    funext ω
    have hinc : vectorGaussianIncrement k.castSucc ω =
        vectorGaussianStageRecon k.succ ω - vectorGaussianStageRecon k.castSucc ω := by
      rw [vectorGaussianStageRecon_castSucc_add, add_sub_cancel_left]
    dsimp only [Function.comp_def]; rw [hinc, eigenbasisToMatrix_sub]; rfl
  rwa [h1] at hind
/-- Telescopic zero-rate-penalty identity up to stage `k : Fin (m + 1)`:
the sum of incremental stage rates over `j ≤ k` equals `wmseWaterFillRate ι σ_w X (μ k)`. -/
theorem sum_le_waterFillIncrementalRate_eq_wmseWaterFillRate {m : ℕ}
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : Fin (m + 1) → ℝ}
    (hlam : ∀ p, 0 < outputEigenvalues ι σ_w X p) (hμ : ∀ j, 0 < μ j) (k : Fin (m + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ k),
        waterFillIncrementalRate (outputEigenvalues ι σ_w X) μ j =
      wmseWaterFillRate ι σ_w X (μ k) := by
  simp_rw [waterFillIncrementalRate_eq_vectorGaussianIncrementalRate]
  have hfilt : Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ k) =
      Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k.succ.val) := by
    ext j; simp [Fin.val_succ]
  rw [hfilt, sum_vectorGaussianIncrementalRate_eq_stageRate
    (waterFillStageSchedule (outputEigenvalues ι σ_w X) μ)
    (waterFillStageSchedule_pos hlam hμ) k.succ,
    wmseWaterFillRate_def, waterFillRate_eq_vectorGaussianStageRate]
  congr 1
  · exact funext fun p ↦ waterFillStageSchedule_zero _ _ p
  · exact funext fun p ↦ waterFillStageSchedule_succ _ _ k p
/-- Full `(m + 1)`-stage telescopic zero-rate-penalty identity for
$\boldsymbol{\Sigma}_{\mathsf{y}}$. -/
theorem sum_waterFillIncrementalRate_eq_wmseWaterFillRate {m : ℕ}
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {μ : Fin (m + 1) → ℝ}
    (hlam : ∀ p, 0 < outputEigenvalues ι σ_w X p) (hμ : ∀ j, 0 < μ j) :
    ∑ k : Fin (m + 1), waterFillIncrementalRate (outputEigenvalues ι σ_w X) μ k =
      wmseWaterFillRate ι σ_w X (μ (Fin.last m)) := by
  exact sum_waterFillIncrementalRate_eq_waterFillRate hlam hμ

end OutputTestChannel

/-! ### 3. Lifting Multi-Stage Successive Refinement to $\boldsymbol{\mathsf{W}}$ Across All Cases
of $\boldsymbol{X}$ -/

/-! #### Case 1: Square Invertible $\boldsymbol{X}$ ($d_{\mathrm{in}} = n$) -/

section Case1SquareLift

variable {K : ℕ} (ι : Type*) {κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Reconstructed weight matrix source
$\boldsymbol{\mathsf{W}}(\omega) = \boldsymbol{\mathsf{Y}}(\omega)\,\boldsymbol{X}^{-1}$ in
Case 1 (square data matrix `X : Matrix κ κ ℝ`). -/
noncomputable def weightMatrixSourceSquare (σ_w : ℝ) (X : Matrix κ κ ℝ)
    (ω : OutputTestChannelSpace K ι κ) : Matrix ι κ ℝ :=
  recoverWeightSquare (outputMatrixSource ι σ_w X ω) X
/-- Definitional unfolding of `weightMatrixSourceSquare`. -/
lemma weightMatrixSourceSquare_def (σ_w : ℝ) (X : Matrix κ κ ℝ)
    (ω : OutputTestChannelSpace K ι κ) :
    weightMatrixSourceSquare ι σ_w X ω = recoverWeightSquare (outputMatrixSource ι σ_w X ω) X := by
  rfl
/-- Measurability of `weightMatrixSourceSquare ι σ_w X`. -/
@[fun_prop]
theorem measurable_weightMatrixSourceSquare (σ_w : ℝ) (X : Matrix κ κ ℝ) :
    Measurable (weightMatrixSourceSquare (K := K) ι σ_w X) := by
  have h : weightMatrixSourceSquare (K := K) ι σ_w X =
      (fun Y : Matrix ι κ ℝ ↦ Y * X⁻¹) ∘ outputMatrixSource ι σ_w X :=
    funext fun ω ↦ by rw [weightMatrixSourceSquare_def, recoverWeightSquare_def]; rfl
  rw [h]
  exact (continuous_id.matrix_mul continuous_const).measurable.comp
    (measurable_outputMatrixSource ι σ_w X)
/-- Stage-`k` reconstructed weight matrix
$\widehat{\boldsymbol{\mathsf{W}}}^{(k)}(\omega) =
\widehat{\boldsymbol{\mathsf{Y}}}^{(k)}(\omega)\,\boldsymbol{X}^{-1}$ in Case 1. -/
noncomputable def weightMatrixStageReconSquare (σ_w : ℝ) (X : Matrix κ κ ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι κ) : Matrix ι κ ℝ :=
  recoverWeightSquare (outputMatrixStageRecon ι σ_w X k ω) X
/-- Definitional unfolding of `weightMatrixStageReconSquare`. -/
lemma weightMatrixStageReconSquare_def (σ_w : ℝ) (X : Matrix κ κ ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι κ) :
    weightMatrixStageReconSquare ι σ_w X k ω =
      recoverWeightSquare (outputMatrixStageRecon ι σ_w X k ω) X := by rfl
/-- Measurability of `weightMatrixStageReconSquare ι σ_w X k`. -/
@[fun_prop]
theorem measurable_weightMatrixStageReconSquare (σ_w : ℝ) (X : Matrix κ κ ℝ) (k : Fin (K + 1)) :
    Measurable (weightMatrixStageReconSquare (K := K) ι σ_w X k) := by
  have h : weightMatrixStageReconSquare (K := K) ι σ_w X k =
      (fun Y : Matrix ι κ ℝ ↦ Y * X⁻¹) ∘ outputMatrixStageRecon ι σ_w X k :=
    funext fun ω ↦ by rw [weightMatrixStageReconSquare_def, recoverWeightSquare_def]; rfl
  rw [h]
  exact (continuous_id.matrix_mul continuous_const).measurable.comp
    (measurable_outputMatrixStageRecon ι σ_w X k)
/-- At stage `0`, `weightMatrixStageReconSquare` vanishes identically. -/
@[simp, grind =]
theorem weightMatrixStageReconSquare_zero (σ_w : ℝ) (X : Matrix κ κ ℝ)
    (ω : OutputTestChannelSpace K ι κ) : weightMatrixStageReconSquare ι σ_w X 0 ω = 0 := by
  simp [weightMatrixStageReconSquare_def, recoverWeightSquare_def]
/-- When $\det \boldsymbol{X}$ is a unit, right multiplication of `weightMatrixSourceSquare` by
$\boldsymbol{X}$ recovers `outputMatrixSource`. -/
@[grind =]
theorem weightMatrixSourceSquare_mul_cancel (σ_w : ℝ) {X : Matrix κ κ ℝ} (hX : IsUnit X.det)
    (ω : OutputTestChannelSpace K ι κ) :
    weightMatrixSourceSquare ι σ_w X ω * X = outputMatrixSource ι σ_w X ω := by
  exact recoverWeightSquare_mul_cancel (outputMatrixSource ι σ_w X ω) hX
/-- When $\det \boldsymbol{X}$ is a unit, right multiplication of
`weightMatrixStageReconSquare k` by $\boldsymbol{X}$ recovers `outputMatrixStageRecon k`. -/
@[grind =]
theorem weightMatrixStageReconSquare_mul_cancel (σ_w : ℝ) {X : Matrix κ κ ℝ} (hX : IsUnit X.det)
    (k : Fin (K + 1)) (ω : OutputTestChannelSpace K ι κ) :
    weightMatrixStageReconSquare ι σ_w X k ω * X = outputMatrixStageRecon ι σ_w X k ω := by
  exact recoverWeightSquare_mul_cancel (outputMatrixStageRecon ι σ_w X k ω) hX
/-- **Exact i.i.d. Gaussian Matrix Law of the Reconstructed Weight Source (Case 1)**:
When `Antitone μ`, `∀ j, 0 ≤ μ j`, and `IsUnit X.det`, `weightMatrixSourceSquare ι σ_w X` has the
exact zero-mean i.i.d. Gaussian weight matrix law `iidGaussianMatrixMeasure ι κ σ_w`. -/
theorem hasLaw_weightMatrixSourceSquare (σ_w : ℝ) {X : Matrix κ κ ℝ} (hX : IsUnit X.det)
    {μ : Fin K → ℝ} (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) :
    HasLaw (weightMatrixSourceSquare ι σ_w X) (iidGaussianMatrixMeasure ι κ σ_w)
      (outputTestChannelMeasure ι σ_w X μ) where
  aemeasurable := (measurable_weightMatrixSourceSquare ι σ_w X).aemeasurable
  map_eq := by
    have hY := hasLaw_outputMatrixSource ι σ_w X hμ hμ_nonneg
    have hU : ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ_w)
    have hV : (Xᵀ * X).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self X
    have hcomp : (weightMatrixSourceSquare (K := K) ι σ_w X) =
        (fun Y : Matrix ι κ ℝ ↦ (1 : Matrix ι ι ℝ) * Y * X⁻¹ + 0) ∘
          outputMatrixSource ι σ_w X := by
      funext ω; simp [weightMatrixSourceSquare_def, recoverWeightSquare_def]
    have hmeas : Measurable (fun Y : Matrix ι κ ℝ ↦ (1 : Matrix ι ι ℝ) * Y * X⁻¹ + 0) :=
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
        continuous_const).measurable
    have hcov_col : (X⁻¹)ᵀ * (Xᵀ * X) * X⁻¹ = (1 : Matrix κ κ ℝ) := by
      calc (X⁻¹)ᵀ * (Xᵀ * X) * X⁻¹ = (X * X⁻¹)ᵀ * (X * X⁻¹) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv X hX, Matrix.transpose_one, Matrix.mul_one]
    rw [hcomp, ← Measure.map_map hmeas (measurable_outputMatrixSource ι σ_w X), hY.map_eq,
      TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 hU hV 1 X⁻¹ 0]
    simp [iidGaussianMatrixMeasure_def, hcov_col]
/-- **Case 1 Exact Stage-`k.succ` Expected WMSE**:
When `Antitone μ`, `∀ j, 0 ≤ μ j`, and `IsUnit X.det`, the stage-`k.succ` weight reconstruction
achieves expected WMSE equal to `wmseWaterFillDistortion ι σ_w X (μ k)`. -/
theorem expectedWMSE_weightMatrixStageReconSquare_succ (σ_w : ℝ) {X : Matrix κ κ ℝ}
    (hX : IsUnit X.det) {μ : Fin K → ℝ} (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j)
    (k : Fin K) :
    expectedWMSE (outputTestChannelMeasure ι σ_w X μ) (weightMatrixSourceSquare ι σ_w X)
        (weightMatrixStageReconSquare ι σ_w X k.succ) X =
      wmseWaterFillDistortion ι σ_w X (μ k) := by
  change expectedWMSE (outputTestChannelMeasure ι σ_w X μ) (weightMatrixSourceSquare ι σ_w X)
      (fun ω ↦ recoverWeightSquare (outputMatrixStageRecon ι σ_w X k.succ ω) X) X = _
  rw [expectedWMSE_recoverWeightSquare _ _ _ hX]
  have hmul : (fun ω : OutputTestChannelSpace K ι κ ↦ weightMatrixSourceSquare ι σ_w X ω * X) =
      outputMatrixSource ι σ_w X := funext fun ω ↦ weightMatrixSourceSquare_mul_cancel ι σ_w hX ω
  rw [hmul, expectedMSE_outputMatrixStageRecon_succ ι σ_w X hμ hμ_nonneg k]
/-- **Case 1 Weight Matrix Markov-Chain Prefix Error Independence**:
At every stage `k : Fin (K + 1)`, the raw weight residual error
$\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}}^{(k)}$ is jointly independent of
the prefix tuple $(\widehat{\boldsymbol{\mathsf{W}}}^{(j)})_{j \le k}$. -/
theorem indepFun_weightMatrixStageErrorSquare_prefix (σ_w : ℝ) (X : Matrix κ κ ℝ)
    (μ : Fin K → ℝ) (k : Fin (K + 1)) :
    IndepFun
      (fun ω ↦ weightMatrixSourceSquare ι σ_w X ω - weightMatrixStageReconSquare ι σ_w X k ω)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ weightMatrixStageReconSquare ι σ_w X j.val ω)
      (outputTestChannelMeasure ι σ_w X μ) := by
  have hmeas_rec : Measurable (fun Y : Matrix ι κ ℝ ↦ recoverWeightSquare Y X) := by
    simp_rw [recoverWeightSquare_def]
    exact (continuous_id.matrix_mul continuous_const).measurable
  have hind := (indepFun_outputMatrixStageError_prefix ι σ_w X μ k).comp hmeas_rec
    (measurable_pi_iff.mpr fun j : {j : Fin (K + 1) // j ≤ k} ↦
      hmeas_rec.comp (measurable_pi_apply j))
  have hsub : (fun Y : Matrix ι κ ℝ ↦ recoverWeightSquare Y X) ∘
      (fun ω ↦ outputMatrixSource ι σ_w X ω - outputMatrixStageRecon ι σ_w X k ω) =
      fun ω ↦ weightMatrixSourceSquare ι σ_w X ω - weightMatrixStageReconSquare ι σ_w X k ω := by
    funext ω
    simp [weightMatrixSourceSquare_def, weightMatrixStageReconSquare_def,
      recoverWeightSquare_def, Matrix.sub_mul]
  rwa [hsub] at hind
/-- **Case 1 Weighted Residual Prefix Independence**:
At every stage `k : Fin (K + 1)`, the data-weighted residual error
$(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}}^{(k)})\boldsymbol{X}$ is jointly
independent of the prefix tuple $(\widehat{\boldsymbol{\mathsf{W}}}^{(j)})_{j \le k}$. -/
theorem indepFun_weightedStageErrorSquare_prefix (σ_w : ℝ) (X : Matrix κ κ ℝ)
    (μ : Fin K → ℝ) (k : Fin (K + 1)) :
    IndepFun
      (fun ω ↦ (weightMatrixSourceSquare ι σ_w X ω -
        weightMatrixStageReconSquare ι σ_w X k ω) * X)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ weightMatrixStageReconSquare ι σ_w X j.val ω)
      (outputTestChannelMeasure ι σ_w X μ) :=
  (indepFun_weightMatrixStageErrorSquare_prefix ι σ_w X μ k).comp
    ((continuous_id.matrix_mul continuous_const).measurable) measurable_id
/-- **Case 1 Weight Stage-Increment Independence**:
At every refinement step `k : Fin K`, the weight increment
$\widehat{\boldsymbol{\mathsf{W}}}^{(k+1)} - \widehat{\boldsymbol{\mathsf{W}}}^{(k)}$ is
independent of $\widehat{\boldsymbol{\mathsf{W}}}^{(k)}$. -/
theorem indepFun_weightMatrixIncrementSquare_stageRecon (σ_w : ℝ) (X : Matrix κ κ ℝ)
    (μ : Fin K → ℝ) (k : Fin K) :
    IndepFun
      (fun ω ↦ weightMatrixStageReconSquare ι σ_w X k.succ ω -
        weightMatrixStageReconSquare ι σ_w X k.castSucc ω)
      (weightMatrixStageReconSquare ι σ_w X k.castSucc) (outputTestChannelMeasure ι σ_w X μ) := by
  have hmeas_rec : Measurable (fun Y : Matrix ι κ ℝ ↦ recoverWeightSquare Y X) := by
    simp_rw [recoverWeightSquare_def]
    exact (continuous_id.matrix_mul continuous_const).measurable
  have hind := (indepFun_outputMatrixIncrement_stageRecon ι σ_w X μ k).comp hmeas_rec hmeas_rec
  have hsub : (fun Y : Matrix ι κ ℝ ↦ recoverWeightSquare Y X) ∘
      (fun ω ↦ outputMatrixStageRecon ι σ_w X k.succ ω -
        outputMatrixStageRecon ι σ_w X k.castSucc ω) =
      fun ω ↦ weightMatrixStageReconSquare ι σ_w X k.succ ω -
        weightMatrixStageReconSquare ι σ_w X k.castSucc ω := by
    funext ω
    simp [weightMatrixStageReconSquare_def, recoverWeightSquare_def, Matrix.sub_mul]
  rwa [hsub] at hind

end Case1SquareLift

/-! #### Case 2: Tall Full-Column-Rank $\boldsymbol{X}$ ($d_{\mathrm{in}} > n$,
$\boldsymbol{X}^\top \boldsymbol{X}$ invertible) -/

section Case2TallLift

variable {K : ℕ} (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq ν]

/-- Minimum-norm recovered weight source
$\boldsymbol{\mathsf{W}}_{\mathrm{tall}}(\omega) =
\boldsymbol{\mathsf{Y}}(\omega)\,\boldsymbol{X}^+$ in Case 2. -/
noncomputable def weightMatrixSourceTall (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) : Matrix ι κ ℝ :=
  recoverWeightTall (outputMatrixSource ι σ_w X ω) X
/-- Definitional unfolding of `weightMatrixSourceTall`. -/
lemma weightMatrixSourceTall_def (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) :
    weightMatrixSourceTall ι σ_w X ω = recoverWeightTall (outputMatrixSource ι σ_w X ω) X := by rfl
/-- Measurability of `weightMatrixSourceTall ι σ_w X`. -/
@[fun_prop]
theorem measurable_weightMatrixSourceTall (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    Measurable (weightMatrixSourceTall (K := K) ι σ_w X) := by
  have h : weightMatrixSourceTall (K := K) ι σ_w X =
      (fun Y : Matrix ι ν ℝ ↦ Y * tallLeftInverse X) ∘ outputMatrixSource ι σ_w X :=
    funext fun ω ↦ by rw [weightMatrixSourceTall_def, recoverWeightTall_def]; rfl
  rw [h]
  exact (continuous_id.matrix_mul continuous_const).measurable.comp
    (measurable_outputMatrixSource ι σ_w X)
/-- Stage-`k` reconstructed weight matrix
$\widehat{\boldsymbol{\mathsf{W}}}^{(k)}(\omega) =
\widehat{\boldsymbol{\mathsf{Y}}}^{(k)}(\omega)\,\boldsymbol{X}^+$ in Case 2. -/
noncomputable def weightMatrixStageReconTall (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν) : Matrix ι κ ℝ :=
  recoverWeightTall (outputMatrixStageRecon ι σ_w X k ω) X
/-- Definitional unfolding of `weightMatrixStageReconTall`. -/
lemma weightMatrixStageReconTall_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν) :
    weightMatrixStageReconTall ι σ_w X k ω =
      recoverWeightTall (outputMatrixStageRecon ι σ_w X k ω) X := by rfl
/-- Measurability of `weightMatrixStageReconTall ι σ_w X k`. -/
@[fun_prop]
theorem measurable_weightMatrixStageReconTall (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1)) :
    Measurable (weightMatrixStageReconTall (K := K) ι σ_w X k) := by
  have h : weightMatrixStageReconTall (K := K) ι σ_w X k =
      (fun Y : Matrix ι ν ℝ ↦ Y * tallLeftInverse X) ∘ outputMatrixStageRecon ι σ_w X k :=
    funext fun ω ↦ by rw [weightMatrixStageReconTall_def, recoverWeightTall_def]; rfl
  rw [h]
  exact (continuous_id.matrix_mul continuous_const).measurable.comp
    (measurable_outputMatrixStageRecon ι σ_w X k)
/-- At stage `0`, `weightMatrixStageReconTall` vanishes identically. -/
@[simp, grind =]
theorem weightMatrixStageReconTall_zero (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν) : weightMatrixStageReconTall ι σ_w X 0 ω = 0 := by
  simp [weightMatrixStageReconTall_def, recoverWeightTall_def]
/-- When $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit, right multiplication of
`weightMatrixSourceTall` by $\boldsymbol{X}$ recovers `outputMatrixSource`. -/
@[grind =]
theorem weightMatrixSourceTall_mul_cancel (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) (ω : OutputTestChannelSpace K ι ν) :
    weightMatrixSourceTall ι σ_w X ω * X = outputMatrixSource ι σ_w X ω := by
  exact recoverWeightTall_mul_cancel (outputMatrixSource ι σ_w X ω) hX
/-- When $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit, right multiplication of
`weightMatrixStageReconTall k` by $\boldsymbol{X}$ recovers `outputMatrixStageRecon k`. -/
@[grind =]
theorem weightMatrixStageReconTall_mul_cancel (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) (k : Fin (K + 1)) (ω : OutputTestChannelSpace K ι ν) :
    weightMatrixStageReconTall ι σ_w X k ω * X = outputMatrixStageRecon ι σ_w X k ω := by
  exact recoverWeightTall_mul_cancel (outputMatrixStageRecon ι σ_w X k ω) hX
/-- **Case 2 Exact Stage-`k.succ` Expected WMSE** for `W` with `W ω * X = outputMatrixSource`. -/
theorem expectedWMSE_weightMatrixStageReconTall_succ (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) {μ : Fin K → ℝ} (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j)
    {W : OutputTestChannelSpace K ι ν → Matrix ι κ ℝ}
    (hW : ∀ ω, W ω * X = outputMatrixSource ι σ_w X ω) (k : Fin K) :
    expectedWMSE (outputTestChannelMeasure ι σ_w X μ)
        W (weightMatrixStageReconTall ι σ_w X k.succ) X =
      wmseWaterFillDistortion ι σ_w X (μ k) := by
  change expectedWMSE (outputTestChannelMeasure ι σ_w X μ)
      W (fun ω ↦ recoverWeightTall (outputMatrixStageRecon ι σ_w X k.succ ω) X) X = _
  rw [expectedWMSE_recoverWeightTall _ _ _ hX]
  have hmul : (fun ω ↦ W ω * X) = outputMatrixSource ι σ_w X := funext hW
  rw [hmul, expectedMSE_outputMatrixStageRecon_succ ι σ_w X hμ hμ_nonneg k]
/-- Specializing `expectedWMSE_weightMatrixStageReconTall_succ` to `weightMatrixSourceTall`. -/
theorem expectedWMSE_weightMatrixSourceTall_succ (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) {μ : Fin K → ℝ} (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j)
    (k : Fin K) :
    expectedWMSE (outputTestChannelMeasure ι σ_w X μ) (weightMatrixSourceTall ι σ_w X)
        (weightMatrixStageReconTall ι σ_w X k.succ) X =
      wmseWaterFillDistortion ι σ_w X (μ k) :=
  expectedWMSE_weightMatrixStageReconTall_succ ι σ_w hX hμ hμ_nonneg
    (weightMatrixSourceTall_mul_cancel ι σ_w hX) k
/-- **Case 2 Minimum-Norm Weight Matrix Prefix Error Independence**. -/
theorem indepFun_weightMatrixStageErrorTall_prefix (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (μ : Fin K → ℝ) (k : Fin (K + 1)) :
    IndepFun (fun ω ↦ weightMatrixSourceTall ι σ_w X ω - weightMatrixStageReconTall ι σ_w X k ω)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ weightMatrixStageReconTall ι σ_w X j.val ω)
      (outputTestChannelMeasure ι σ_w X μ) := by
  have hmeas_rec : Measurable (fun Y : Matrix ι ν ℝ ↦ recoverWeightTall Y X) := by
    simp_rw [recoverWeightTall_def]
    exact (continuous_id.matrix_mul continuous_const).measurable
  have hind := (indepFun_outputMatrixStageError_prefix ι σ_w X μ k).comp hmeas_rec
    (measurable_pi_iff.mpr fun j : {j : Fin (K + 1) // j ≤ k} ↦
      hmeas_rec.comp (measurable_pi_apply j))
  have hsub : (fun Y : Matrix ι ν ℝ ↦ recoverWeightTall Y X) ∘
      (fun ω ↦ outputMatrixSource ι σ_w X ω - outputMatrixStageRecon ι σ_w X k ω) =
      fun ω ↦ weightMatrixSourceTall ι σ_w X ω - weightMatrixStageReconTall ι σ_w X k ω := by
    funext ω
    simp [weightMatrixSourceTall_def, weightMatrixStageReconTall_def,
      recoverWeightTall_def, Matrix.sub_mul]
  rwa [hsub] at hind
/-- **Case 2 Weighted Residual Prefix Independence** on `OutputTestChannelSpace`. -/
theorem indepFun_weightedStageErrorTall_prefix (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) (μ : Fin K → ℝ)
    {W : OutputTestChannelSpace K ι ν → Matrix ι κ ℝ}
    (hW : ∀ ω, W ω * X = outputMatrixSource ι σ_w X ω) (k : Fin (K + 1)) :
    IndepFun (fun ω ↦ (W ω - weightMatrixStageReconTall ι σ_w X k ω) * X)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ weightMatrixStageReconTall ι σ_w X j.val ω)
      (outputTestChannelMeasure ι σ_w X μ) := by
  have hmeas_rec : Measurable (fun Y : Matrix ι ν ℝ ↦ recoverWeightTall Y X) := by
    simp_rw [recoverWeightTall_def]
    exact (continuous_id.matrix_mul continuous_const).measurable
  have hind := (indepFun_outputMatrixStageError_prefix ι σ_w X μ k).comp measurable_id
    (measurable_pi_iff.mpr fun j : {j : Fin (K + 1) // j ≤ k} ↦
      hmeas_rec.comp (measurable_pi_apply j))
  have herr : (fun ω : OutputTestChannelSpace K ι ν ↦
      outputMatrixSource ι σ_w X ω - outputMatrixStageRecon ι σ_w X k ω) =
      fun ω ↦ (W ω - weightMatrixStageReconTall ι σ_w X k ω) * X := by
    funext ω
    rw [Matrix.sub_mul, hW ω, weightMatrixStageReconTall_mul_cancel ι σ_w hX k ω]
  rwa [herr] at hind

/-- Product probability measure on `OutputTestChannelSpace K ι ν × Matrix ι κ ℝ` pairing the
output test channel with an independent i.i.d. Gaussian matrix for the orthogonal complement
$\ker(\boldsymbol{X}^\top)$. -/
noncomputable def tallTestChannelMeasure [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (μ : Fin K → ℝ) : Measure (OutputTestChannelSpace K ι ν × Matrix ι κ ℝ) :=
  (outputTestChannelMeasure ι σ_w X μ).prod (iidGaussianMatrixMeasure ι κ σ_w)
/-- Definitional unfolding of `tallTestChannelMeasure`. -/
lemma tallTestChannelMeasure_def [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ) (μ : Fin K → ℝ) :
    tallTestChannelMeasure ι σ_w X μ =
      (outputTestChannelMeasure ι σ_w X μ).prod (iidGaussianMatrixMeasure ι κ σ_w) := by rfl
/-- `tallTestChannelMeasure ι σ_w X μ` is a probability measure. -/
scoped instance isProbabilityMeasure_tallTestChannelMeasure [DecidableEq κ] (σ_w : ℝ)
    (X : Matrix κ ν ℝ) (μ : Fin K → ℝ) :
    IsProbabilityMeasure (tallTestChannelMeasure ι σ_w X μ) := by
  rw [tallTestChannelMeasure_def]; infer_instance
/-- Full Case-2 Gaussian weight source
$\boldsymbol{\mathsf{W}}(\omega) = \boldsymbol{\mathsf{Y}}(\omega_1)\boldsymbol{X}^+ +
\boldsymbol{\mathsf{Z}}(\omega_2)(\boldsymbol{I} - \boldsymbol{P}_{\boldsymbol{X}})$. -/
noncomputable def weightMatrixSourceTallFull [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  recoverWeightTall (outputMatrixSource ι σ_w X ω.1) X + ω.2 * (1 - colProjTall X)
/-- Definitional unfolding of `weightMatrixSourceTallFull`. -/
lemma weightMatrixSourceTallFull_def [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ) :
    weightMatrixSourceTallFull ι σ_w X ω =
      recoverWeightTall (outputMatrixSource ι σ_w X ω.1) X + ω.2 * (1 - colProjTall X) := by rfl
/-- Stage-`k` Case-2 weight reconstruction lifted to the product test-channel space. -/
noncomputable def weightMatrixStageReconTallFull (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  weightMatrixStageReconTall ι σ_w X k ω.1
/-- Definitional unfolding of `weightMatrixStageReconTallFull`. -/
lemma weightMatrixStageReconTallFull_def (σ_w : ℝ) (X : Matrix κ ν ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ) :
    weightMatrixStageReconTallFull ι σ_w X k ω = weightMatrixStageReconTall ι σ_w X k ω.1 := by rfl
/-- Right multiplication of `weightMatrixSourceTallFull` by `X` recovers `outputMatrixSource`. -/
@[grind =]
theorem weightMatrixSourceTallFull_mul_cancel [DecidableEq κ] (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) (ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ) :
    weightMatrixSourceTallFull ι σ_w X ω * X = outputMatrixSource ι σ_w X ω.1 := by
  exact recoverWeightTall_add_orthComp_mul (outputMatrixSource ι σ_w X ω.1) ω.2 hX
/-- **Exact i.i.d. Gaussian Matrix Law of the Full Case-2 Weight Source**:
When `IsUnit (Xᵀ * X).det`, `Antitone μ`, and `∀ j, 0 ≤ μ j`, `weightMatrixSourceTallFull` has the
exact zero-mean i.i.d. Gaussian matrix law `iidGaussianMatrixMeasure ι κ σ_w`. -/
theorem hasLaw_weightMatrixSourceTallFull [DecidableEq κ] (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) {μ : Fin K → ℝ} (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) :
    HasLaw (weightMatrixSourceTallFull ι σ_w X) (iidGaussianMatrixMeasure ι κ σ_w)
      (tallTestChannelMeasure ι σ_w X μ) := by
  exact hasLaw_recoverWeightTall_add_orthComp hX (measurable_outputMatrixSource ι σ_w X)
    (hasLaw_outputMatrixSource ι σ_w X hμ hμ_nonneg)
/-- **Full Case-2 Exact Stage-`k.succ` Expected WMSE**: equals `wmseWaterFillDistortion`. -/
theorem expectedWMSE_weightMatrixSourceTallFull_succ [DecidableEq κ] (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) {μ : Fin K → ℝ} (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j)
    (k : Fin K) :
    expectedWMSE (tallTestChannelMeasure ι σ_w X μ) (weightMatrixSourceTallFull ι σ_w X)
        (weightMatrixStageReconTallFull ι σ_w X k.succ) X =
      wmseWaterFillDistortion ι σ_w X (μ k) := by
  rw [tallTestChannelMeasure_def]
  change expectedWMSE _
      (fun ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ ↦
        recoverWeightTall (outputMatrixSource ι σ_w X ω.1) X + ω.2 * (1 - colProjTall X))
      (fun ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ ↦
        recoverWeightTall (outputMatrixStageRecon ι σ_w X k.succ ω.1) X) X = _
  rw [expectedWMSE_prod_recoverWeightTall_add_orthComp (measurable_outputMatrixSource ι σ_w X)
    (measurable_outputMatrixStageRecon ι σ_w X k.succ) hX,
    expectedMSE_outputMatrixStageRecon_succ ι σ_w X hμ hμ_nonneg k]
/-- **Full Case-2 Raw Weight Residual Prefix Independence**. -/
theorem indepFun_weightMatrixStageErrorTallFull_prefix [DecidableEq κ] (σ_w : ℝ)
    (X : Matrix κ ν ℝ) (μ : Fin K → ℝ) (k : Fin (K + 1)) :
    IndepFun
      (fun ω ↦ weightMatrixSourceTallFull ι σ_w X ω - weightMatrixStageReconTallFull ι σ_w X k ω)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ weightMatrixStageReconTallFull ι σ_w X j.val ω)
      (tallTestChannelMeasure ι σ_w X μ) := by
  have hf₁ : Measurable (fun ω₁ : OutputTestChannelSpace K ι ν ↦
      weightMatrixSourceTall ι σ_w X ω₁ - weightMatrixStageReconTall ι σ_w X k ω₁) :=
    measurable_matrix_sub.comp ((measurable_weightMatrixSourceTall ι σ_w X).prodMk
      (measurable_weightMatrixStageReconTall ι σ_w X k))
  have hg : Measurable (fun (ω₁ : OutputTestChannelSpace K ι ν) (j : {j : Fin (K + 1) // j ≤ k}) ↦
      weightMatrixStageReconTall ι σ_w X j.val ω₁) :=
    measurable_pi_iff.mpr fun j ↦ measurable_weightMatrixStageReconTall ι σ_w X j.val
  have hh : Measurable (fun Z : Matrix ι κ ℝ ↦ Z * (1 - colProjTall X)) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hind := indepFun_prod_add_left (Q := iidGaussianMatrixMeasure ι κ σ_w) hf₁ hg hh
    measurable_matrix_add (indepFun_weightMatrixStageErrorTall_prefix ι σ_w X μ k)
  have heq : (fun ω : OutputTestChannelSpace K ι ν × Matrix ι κ ℝ ↦
      (weightMatrixSourceTall ι σ_w X ω.1 - weightMatrixStageReconTall ι σ_w X k ω.1) +
        ω.2 * (1 - colProjTall X)) =
      fun ω ↦ weightMatrixSourceTallFull ι σ_w X ω -
        weightMatrixStageReconTallFull ι σ_w X k ω := by
    funext ω
    rw [weightMatrixSourceTallFull_def, weightMatrixStageReconTallFull_def,
      weightMatrixSourceTall_def, add_sub_right_comm]
  rw [tallTestChannelMeasure_def]
  rwa [heq] at hind
/-- **Full Case-2 Weighted Residual Prefix Independence**. -/
theorem indepFun_weightedStageErrorTallFull_prefix [DecidableEq κ] (σ_w : ℝ)
    (X : Matrix κ ν ℝ) (μ : Fin K → ℝ) (k : Fin (K + 1)) :
    IndepFun
      (fun ω ↦ (weightMatrixSourceTallFull ι σ_w X ω -
        weightMatrixStageReconTallFull ι σ_w X k ω) * X)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ weightMatrixStageReconTallFull ι σ_w X j.val ω)
      (tallTestChannelMeasure ι σ_w X μ) :=
  (indepFun_weightMatrixStageErrorTallFull_prefix ι σ_w X μ k).comp
    ((continuous_id.matrix_mul continuous_const).measurable) measurable_id

end Case2TallLift

/-! #### Case 3: Wide Full-Row-Rank $\boldsymbol{X}$ ($d_{\mathrm{in}} < n$, via Compact SVD) -/

section Case3WideLift

namespace CompactSVDFactorization

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
  {X : Matrix κ ν ℝ} (svd : CompactSVDFactorization X)

/-- The square surrogate matrix $\widetilde{\boldsymbol{X}} = \boldsymbol{U}_d \boldsymbol{S}_d$ of
a compact SVD has unit determinant (`IsUnit svd.surrogateX.det`). -/
theorem isUnit_det_surrogateX : IsUnit svd.surrogateX.det := by
  refine isUnit_iff_exists_inv.mpr ⟨svd.surrogateXInv.det, ?_⟩
  rw [← Matrix.det_mul, svd.surrogateX_mul_surrogateXInv, Matrix.det_one]
/-- The nonsingular inverse `(svd.surrogateX)⁻¹` coincides with `svd.surrogateXInv`. -/
theorem surrogateX_inv_eq_surrogateXInv : (svd.surrogateX)⁻¹ = svd.surrogateXInv :=
  Matrix.inv_eq_right_inv svd.surrogateX_mul_surrogateXInv
/-- The Case 3 weight recovery pullback `svd.recoverWeightWide Y_tilde_hat` equals the Case 1
square pullback `recoverWeightSquare Y_tilde_hat svd.surrogateX`. -/
theorem recoverWeightWide_eq_recoverWeightSquare {ι : Type*} (Y_tilde_hat : Matrix ι κ ℝ) :
    svd.recoverWeightWide Y_tilde_hat = recoverWeightSquare Y_tilde_hat svd.surrogateX := by
  rw [recoverWeightWide_def, recoverWeightSquare_def, svd.surrogateX_inv_eq_surrogateXInv]

variable {K : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- When $\sigma_w \ne 0$, every eigenvalue of the compressed surrogate output covariance
$\boldsymbol{\Sigma}_{\widetilde{\mathsf{y}}}$ is strictly positive. -/
theorem outputEigenvalues_surrogateX_pos {σ_w : ℝ} (hσ : σ_w ≠ 0) (p : κ × ι) :
    0 < outputEigenvalues ι σ_w svd.surrogateX p :=
  outputEigenvalues_pos_of_isUnit_det ι hσ svd.isUnit_det_surrogateX p
/-- Reconstructed weight matrix source
$\boldsymbol{\mathsf{W}}(\omega) =
\widetilde{\boldsymbol{\mathsf{Y}}}(\omega)\,\widetilde{\boldsymbol{X}}^{-1}$ in Case 3. -/
noncomputable def weightMatrixSourceWide (σ_w : ℝ)
    (ω : OutputTestChannelSpace K ι κ) : Matrix ι κ ℝ :=
  svd.recoverWeightWide (outputMatrixSource ι σ_w svd.surrogateX ω)
/-- Definitional unfolding of `CompactSVDFactorization.weightMatrixSourceWide`. -/
lemma weightMatrixSourceWide_def (σ_w : ℝ) (ω : OutputTestChannelSpace K ι κ) :
    svd.weightMatrixSourceWide ι σ_w ω =
      svd.recoverWeightWide (outputMatrixSource ι σ_w svd.surrogateX ω) := by rfl
/-- Agreement between `svd.weightMatrixSourceWide ι σ_w` and
`weightMatrixSourceSquare ι σ_w svd.surrogateX`. -/
theorem weightMatrixSourceWide_eq_weightMatrixSourceSquare (σ_w : ℝ) :
    svd.weightMatrixSourceWide (K := K) ι σ_w = weightMatrixSourceSquare ι σ_w svd.surrogateX := by
  exact funext fun _ ↦ svd.recoverWeightWide_eq_recoverWeightSquare _
/-- Stage-`k` reconstructed weight matrix
$\widehat{\boldsymbol{\mathsf{W}}}^{(k)}(\omega) =
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}^{(k)}(\omega)\,\widetilde{\boldsymbol{X}}^{-1}$ in
Case 3 for `k : Fin (K + 1)`. -/
noncomputable def weightMatrixStageReconWide (σ_w : ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι κ) : Matrix ι κ ℝ :=
  svd.recoverWeightWide (outputMatrixStageRecon ι σ_w svd.surrogateX k ω)
/-- Definitional unfolding of `CompactSVDFactorization.weightMatrixStageReconWide`. -/
lemma weightMatrixStageReconWide_def (σ_w : ℝ) (k : Fin (K + 1))
    (ω : OutputTestChannelSpace K ι κ) :
    svd.weightMatrixStageReconWide ι σ_w k ω =
      svd.recoverWeightWide (outputMatrixStageRecon ι σ_w svd.surrogateX k ω) := by rfl
/-- Agreement between `svd.weightMatrixStageReconWide ι σ_w k` and
`weightMatrixStageReconSquare ι σ_w svd.surrogateX k`. -/
theorem weightMatrixStageReconWide_eq_weightMatrixStageReconSquare (σ_w : ℝ) (k : Fin (K + 1)) :
    svd.weightMatrixStageReconWide (K := K) ι σ_w k =
      weightMatrixStageReconSquare ι σ_w svd.surrogateX k := by
  exact funext fun _ ↦ svd.recoverWeightWide_eq_recoverWeightSquare _
/-- At stage `0`, `weightMatrixStageReconWide` vanishes identically. -/
@[simp, grind =]
theorem weightMatrixStageReconWide_zero (σ_w : ℝ) (ω : OutputTestChannelSpace K ι κ) :
    svd.weightMatrixStageReconWide ι σ_w 0 ω = 0 := by
  simp [weightMatrixStageReconWide_def, recoverWeightWide_def]
/-- **Exact i.i.d. Gaussian Matrix Law of the Reconstructed Weight Source (Case 3)**. -/
theorem hasLaw_weightMatrixSourceWide (σ_w : ℝ) {μ : Fin K → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) :
    HasLaw (svd.weightMatrixSourceWide ι σ_w) (iidGaussianMatrixMeasure ι κ σ_w)
      (outputTestChannelMeasure ι σ_w svd.surrogateX μ) := by
  rw [svd.weightMatrixSourceWide_eq_weightMatrixSourceSquare]
  exact hasLaw_weightMatrixSourceSquare ι σ_w svd.isUnit_det_surrogateX hμ hμ_nonneg
/-- **Case 3 Exact Stage-`k.succ` Expected WMSE Under the Wide Data Matrix $\boldsymbol{X}$**. -/
theorem expectedWMSE_weightMatrixStageReconWide_succ (σ_w : ℝ) {μ : Fin K → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ j, 0 ≤ μ j) (k : Fin K) :
    expectedWMSE (outputTestChannelMeasure ι σ_w svd.surrogateX μ)
        (svd.weightMatrixSourceWide ι σ_w)
        (svd.weightMatrixStageReconWide ι σ_w k.succ) X =
      wmseWaterFillDistortion ι σ_w svd.surrogateX (μ k) := by
  change expectedWMSE (outputTestChannelMeasure ι σ_w svd.surrogateX μ)
      (svd.weightMatrixSourceWide ι σ_w)
      (fun ω ↦ svd.recoverWeightWide (outputMatrixStageRecon ι σ_w svd.surrogateX k.succ ω)) X = _
  rw [svd.expectedWMSE_recoverWeightWide]
  have hsurr : (fun ω : OutputTestChannelSpace K ι κ ↦
      svd.surrogateOutput (svd.weightMatrixSourceWide ι σ_w ω)) =
      outputMatrixSource ι σ_w svd.surrogateX := by
    funext ω
    rw [surrogateOutput_def, weightMatrixSourceWide_def, svd.recoverWeightWide_mul_surrogateX]
  rw [hsurr, expectedMSE_outputMatrixStageRecon_succ ι σ_w svd.surrogateX hμ hμ_nonneg k]
/-- **Case 3 Weight Matrix Markov-Chain Prefix Error Independence**. -/
theorem indepFun_weightMatrixStageErrorWide_prefix (σ_w : ℝ) (μ : Fin K → ℝ) (k : Fin (K + 1)) :
    IndepFun (fun ω ↦ svd.weightMatrixSourceWide ι σ_w ω - svd.weightMatrixStageReconWide ι σ_w k ω)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ svd.weightMatrixStageReconWide ι σ_w j.val ω)
      (outputTestChannelMeasure ι σ_w svd.surrogateX μ) := by
  simp_rw [svd.weightMatrixSourceWide_eq_weightMatrixSourceSquare,
    svd.weightMatrixStageReconWide_eq_weightMatrixStageReconSquare]
  exact indepFun_weightMatrixStageErrorSquare_prefix ι σ_w svd.surrogateX μ k
/-- **Case 3 Weighted Residual Prefix Independence Under the Wide Data Matrix $\boldsymbol{X}$**. -/
theorem indepFun_weightedStageErrorWide_prefix (σ_w : ℝ) (μ : Fin K → ℝ) (k : Fin (K + 1)) :
    IndepFun
      (fun ω ↦ (svd.weightMatrixSourceWide ι σ_w ω - svd.weightMatrixStageReconWide ι σ_w k ω) * X)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ svd.weightMatrixStageReconWide ι σ_w j.val ω)
      (outputTestChannelMeasure ι σ_w svd.surrogateX μ) :=
  (svd.indepFun_weightMatrixStageErrorWide_prefix ι σ_w μ k).comp
    ((continuous_id.matrix_mul continuous_const).measurable) measurable_id

end CompactSVDFactorization

end Case3WideLift

/-! #### Headline Multi-Stage Successive Refinability Theorems Parameterized by Nested Distortion
Budgets $D_1 > D_2 > \cdots > D_K > 0$ -/

section HeadlineTheorems

variable {m : ℕ} (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq ν]

/-- **Theorem 5 (Step 1) — Multi-Stage Successive Refinability of the Transformed Gaussian Output
$\boldsymbol{\mathsf{Y}} = \boldsymbol{\mathsf{W}}\boldsymbol{X}$ Under MSE**. -/
theorem wmse_output_gaussian_successively_refinable (σ_w : ℝ) (X : Matrix κ ν ℝ)
    {D : Fin (m + 1) → ℝ} (hD_anti : StrictAnti D) (hD_pos : 0 < D (Fin.last m))
    (hD_le : D 0 ≤ (outputCovMatrix ι σ_w X).trace) :
    ∃ μ : Fin (m + 1) → ℝ,
      StrictAnti μ ∧ (∀ k : Fin (m + 1), 0 < μ k) ∧
      (∀ k : Fin (m + 1), wmseWaterFillDistortion ι σ_w X (μ k) = D k) ∧
      HasLaw (outputMatrixSource ι σ_w X)
        (TauCeti.Probability.matrixNormalMeasure 0 ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (Xᵀ * X))
        (outputTestChannelMeasure ι σ_w X μ) ∧
      (∀ k : Fin (m + 1),
        expectedMSE (outputTestChannelMeasure ι σ_w X μ)
          (outputMatrixSource ι σ_w X) (outputMatrixStageRecon ι σ_w X k.succ) = D k) ∧
      (∀ k : Fin (m + 2),
        IndepFun (fun ω ↦ outputMatrixSource ι σ_w X ω - outputMatrixStageRecon ι σ_w X k ω)
          (fun ω (j : {j : Fin (m + 2) // j ≤ k}) ↦ outputMatrixStageRecon ι σ_w X j.val ω)
          (outputTestChannelMeasure ι σ_w X μ)) ∧
      ((∀ p, 0 < outputEigenvalues ι σ_w X p) →
        ∀ k : Fin (m + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ k),
            waterFillIncrementalRate (outputEigenvalues ι σ_w X) μ j =
          wmseWaterFillRate ι σ_w X (μ k)) := by
  have hD_k_pos : ∀ k : Fin (m + 1), 0 < D k := fun k ↦
    lt_of_lt_of_le hD_pos (hD_anti.antitone (Fin.le_last k))
  have hD_k_le : ∀ k : Fin (m + 1), D k ≤ (outputCovMatrix ι σ_w X).trace := fun k ↦
    le_trans (hD_anti.antitone (Fin.zero_le k)) hD_le
  choose μ hμ_pos hμ_eq using fun k : Fin (m + 1) ↦
    exists_wmseWaterLevel ι σ_w X (hD_k_pos k) (hD_k_le k)
  have hμ_strictAnti : StrictAnti μ := fun k₁ k₂ hlt ↦
    wmseWaterLevel_lt_of_distortion_lt ι (hμ_eq k₁) (hμ_eq k₂) (hD_anti hlt)
  have hμ_anti : Antitone μ := hμ_strictAnti.antitone
  have hμ_nonneg : ∀ k : Fin (m + 1), 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  refine ⟨μ, hμ_strictAnti, hμ_pos, hμ_eq,
    hasLaw_outputMatrixSource ι σ_w X hμ_anti hμ_nonneg,
    fun k ↦ (expectedMSE_outputMatrixStageRecon_succ ι σ_w X hμ_anti hμ_nonneg k).trans (hμ_eq k),
    fun k ↦ indepFun_outputMatrixStageError_prefix ι σ_w X μ k,
    fun hlam k ↦ sum_le_waterFillIncrementalRate_eq_wmseWaterFillRate ι σ_w X hlam hμ_pos k⟩

/-- **Theorem 1 & Theorem 5 (`\label{thm:WMSE-SR}`, Case 1: Square
Invertible $\boldsymbol{X}$)** — Multi-stage successive refinability of Gaussian weight matrices
under $d_{\mathrm{WMSE}}$. -/
theorem wmse_gaussian_successively_refinable [DecidableEq κ] {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {X : Matrix κ κ ℝ} (hX : IsUnit X.det) {D : Fin (m + 1) → ℝ} (hD_anti : StrictAnti D)
    (hD_pos : 0 < D (Fin.last m)) (hD_le : D 0 ≤ (outputCovMatrix ι σ_w X).trace) :
    ∃ μ : Fin (m + 1) → ℝ,
      StrictAnti μ ∧ (∀ k : Fin (m + 1), 0 < μ k) ∧
      (∀ k : Fin (m + 1), wmseWaterFillDistortion ι σ_w X (μ k) = D k) ∧
      HasLaw (weightMatrixSourceSquare ι σ_w X) (iidGaussianMatrixMeasure ι κ σ_w)
        (outputTestChannelMeasure ι σ_w X μ) ∧
      (∀ k : Fin (m + 1),
        expectedWMSE (outputTestChannelMeasure ι σ_w X μ) (weightMatrixSourceSquare ι σ_w X)
          (weightMatrixStageReconSquare ι σ_w X k.succ) X = D k) ∧
      (∀ k : Fin (m + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ k),
          waterFillIncrementalRate (outputEigenvalues ι σ_w X) μ j =
        wmseWaterFillRate ι σ_w X (μ k)) ∧
      (∀ k : Fin (m + 2),
        IndepFun
          (fun ω ↦ weightMatrixSourceSquare ι σ_w X ω - weightMatrixStageReconSquare ι σ_w X k ω)
          (fun ω (j : {j : Fin (m + 2) // j ≤ k}) ↦ weightMatrixStageReconSquare ι σ_w X j.val ω)
          (outputTestChannelMeasure ι σ_w X μ)) ∧
      (∀ k : Fin (m + 2),
        IndepFun
          (fun ω ↦ (weightMatrixSourceSquare ι σ_w X ω -
            weightMatrixStageReconSquare ι σ_w X k ω) * X)
          (fun ω (j : {j : Fin (m + 2) // j ≤ k}) ↦ weightMatrixStageReconSquare ι σ_w X j.val ω)
          (outputTestChannelMeasure ι σ_w X μ)) := by
  rcases wmse_output_gaussian_successively_refinable ι σ_w X hD_anti hD_pos hD_le with
    ⟨μ, hμ_strict, hμ_pos, hμ_eq, _, _, _, hrate⟩
  have hμ_anti : Antitone μ := hμ_strict.antitone
  have hμ_nonneg : ∀ k : Fin (m + 1), 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  have hlam : ∀ p : κ × ι, 0 < outputEigenvalues ι σ_w X p :=
    outputEigenvalues_pos_of_isUnit_det ι hσ hX
  refine ⟨μ, hμ_strict, hμ_pos, hμ_eq,
    hasLaw_weightMatrixSourceSquare ι σ_w hX hμ_anti hμ_nonneg,
    fun k ↦ (expectedWMSE_weightMatrixStageReconSquare_succ ι σ_w hX hμ_anti hμ_nonneg k).trans
      (hμ_eq k),
    hrate hlam,
    fun k ↦ indepFun_weightMatrixStageErrorSquare_prefix ι σ_w X μ k,
    fun k ↦ indepFun_weightedStageErrorSquare_prefix ι σ_w X μ k⟩

/-- **Theorem 5 (`\label{thm:WMSE-SR}`, Case 2: Tall Full-Column-Rank $\boldsymbol{X}$)**:
On `tallTestChannelMeasure ι σ_w X μ`, `weightMatrixSourceTallFull ι σ_w X` has the exact i.i.d.
Gaussian matrix law `iidGaussianMatrixMeasure ι κ σ_w`, and the lifted stage reconstructions
simultaneously achieve expected WMSE `D k`, zero rate penalty, and both raw and weighted prefix
error independence. -/
theorem wmse_gaussian_successively_refinable_tall [DecidableEq κ] {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) {D : Fin (m + 1) → ℝ}
    (hD_anti : StrictAnti D) (hD_pos : 0 < D (Fin.last m))
    (hD_le : D 0 ≤ (outputCovMatrix ι σ_w X).trace) :
    ∃ μ : Fin (m + 1) → ℝ,
      StrictAnti μ ∧ (∀ k : Fin (m + 1), 0 < μ k) ∧
      (∀ k : Fin (m + 1), wmseWaterFillDistortion ι σ_w X (μ k) = D k) ∧
      HasLaw (weightMatrixSourceTallFull ι σ_w X) (iidGaussianMatrixMeasure ι κ σ_w)
        (tallTestChannelMeasure ι σ_w X μ) ∧
      (∀ k : Fin (m + 1),
        expectedWMSE (tallTestChannelMeasure ι σ_w X μ) (weightMatrixSourceTallFull ι σ_w X)
          (weightMatrixStageReconTallFull ι σ_w X k.succ) X = D k) ∧
      (∀ k : Fin (m + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ k),
          waterFillIncrementalRate (outputEigenvalues ι σ_w X) μ j =
        wmseWaterFillRate ι σ_w X (μ k)) ∧
      (∀ k : Fin (m + 2),
        IndepFun
          (fun ω ↦ weightMatrixSourceTallFull ι σ_w X ω -
            weightMatrixStageReconTallFull ι σ_w X k ω)
          (fun ω (j : {j : Fin (m + 2) // j ≤ k}) ↦ weightMatrixStageReconTallFull ι σ_w X j.val ω)
          (tallTestChannelMeasure ι σ_w X μ)) ∧
      (∀ k : Fin (m + 2),
        IndepFun
          (fun ω ↦ (weightMatrixSourceTallFull ι σ_w X ω -
            weightMatrixStageReconTallFull ι σ_w X k ω) * X)
          (fun ω (j : {j : Fin (m + 2) // j ≤ k}) ↦ weightMatrixStageReconTallFull ι σ_w X j.val ω)
          (tallTestChannelMeasure ι σ_w X μ)) := by
  rcases wmse_output_gaussian_successively_refinable ι σ_w X hD_anti hD_pos hD_le with
    ⟨μ, hμ_strict, hμ_pos, hμ_eq, _, _, _, hrate⟩
  have hμ_anti : Antitone μ := hμ_strict.antitone
  have hμ_nonneg : ∀ k : Fin (m + 1), 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  have hlam : ∀ p : ν × ι, 0 < outputEigenvalues ι σ_w X p :=
    outputEigenvalues_pos_of_isUnit_transpose_mul_self ι hσ hX
  refine ⟨μ, hμ_strict, hμ_pos, hμ_eq,
    hasLaw_weightMatrixSourceTallFull ι σ_w hX hμ_anti hμ_nonneg,
    fun k ↦ (expectedWMSE_weightMatrixSourceTallFull_succ ι σ_w hX hμ_anti hμ_nonneg k).trans
      (hμ_eq k),
    hrate hlam,
    fun k ↦ indepFun_weightMatrixStageErrorTallFull_prefix ι σ_w X μ k,
    fun k ↦ indepFun_weightedStageErrorTallFull_prefix ι σ_w X μ k⟩

omit [DecidableEq ν] in
/-- **Theorem 5 (`\label{thm:WMSE-SR}`, Case 3: Wide Full-Row-Rank $\boldsymbol{X}$ via Compact
SVD)** — Multi-stage successive refinability under $d_{\mathrm{WMSE}}$. -/
theorem wmse_gaussian_successively_refinable_wide [DecidableEq κ] {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {X : Matrix κ ν ℝ} (svd : CompactSVDFactorization X) {D : Fin (m + 1) → ℝ}
    (hD_anti : StrictAnti D) (hD_pos : 0 < D (Fin.last m))
    (hD_le : D 0 ≤ (outputCovMatrix ι σ_w svd.surrogateX).trace) :
    ∃ μ : Fin (m + 1) → ℝ,
      StrictAnti μ ∧ (∀ k : Fin (m + 1), 0 < μ k) ∧
      (∀ k : Fin (m + 1), wmseWaterFillDistortion ι σ_w svd.surrogateX (μ k) = D k) ∧
      HasLaw (svd.weightMatrixSourceWide ι σ_w) (iidGaussianMatrixMeasure ι κ σ_w)
        (outputTestChannelMeasure ι σ_w svd.surrogateX μ) ∧
      (∀ k : Fin (m + 1),
        expectedWMSE (outputTestChannelMeasure ι σ_w svd.surrogateX μ)
          (svd.weightMatrixSourceWide ι σ_w)
          (svd.weightMatrixStageReconWide ι σ_w k.succ) X = D k) ∧
      (∀ k : Fin (m + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ k),
          waterFillIncrementalRate (outputEigenvalues ι σ_w svd.surrogateX) μ j =
        wmseWaterFillRate ι σ_w svd.surrogateX (μ k)) ∧
      (∀ k : Fin (m + 2),
        IndepFun
          (fun ω ↦ svd.weightMatrixSourceWide ι σ_w ω - svd.weightMatrixStageReconWide ι σ_w k ω)
          (fun ω (j : {j : Fin (m + 2) // j ≤ k}) ↦ svd.weightMatrixStageReconWide ι σ_w j.val ω)
          (outputTestChannelMeasure ι σ_w svd.surrogateX μ)) ∧
      (∀ k : Fin (m + 2),
        IndepFun
          (fun ω ↦ (svd.weightMatrixSourceWide ι σ_w ω -
            svd.weightMatrixStageReconWide ι σ_w k ω) * X)
          (fun ω (j : {j : Fin (m + 2) // j ≤ k}) ↦ svd.weightMatrixStageReconWide ι σ_w j.val ω)
          (outputTestChannelMeasure ι σ_w svd.surrogateX μ)) := by
  rcases wmse_gaussian_successively_refinable ι hσ svd.isUnit_det_surrogateX
      hD_anti hD_pos hD_le with
    ⟨μ, hμ_strict, hμ_pos, hμ_eq, hlaw, _, hrate, _, _⟩
  have hμ_anti : Antitone μ := hμ_strict.antitone
  have hμ_nonneg : ∀ k : Fin (m + 1), 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  rw [← svd.weightMatrixSourceWide_eq_weightMatrixSourceSquare ι σ_w] at hlaw
  refine ⟨μ, hμ_strict, hμ_pos, hμ_eq, hlaw,
    fun k ↦ (svd.expectedWMSE_weightMatrixStageReconWide_succ ι σ_w hμ_anti hμ_nonneg k).trans
      (hμ_eq k),
    hrate,
    fun k ↦ svd.indepFun_weightMatrixStageErrorWide_prefix ι σ_w μ k,
    fun k ↦ svd.indepFun_weightedStageErrorWide_prefix ι σ_w μ k⟩

end HeadlineTheorems

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

/-- Non-scalar invertible $2 \times 2$ calibration data matrix
$\boldsymbol{X}_{\mathrm{wit}} = \mathrm{diag}(1, 2) \in \mathbb{R}^{2 \times 2}$ with distinct
singular values $\sigma_1 = 1 \ne 2 = \sigma_2$. -/
def witnessDataMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
/-- Definitional unfolding of `witnessDataMatrix`. -/
lemma witnessDataMatrix_def : witnessDataMatrix = Matrix.diagonal ![1, 2] := by rfl
/-- `witnessDataMatrix` is non-scalar: its `(0, 0)` and `(1, 1)` diagonal entries are distinct. -/
theorem witnessDataMatrix_non_scalar : witnessDataMatrix 0 0 ≠ witnessDataMatrix 1 1 := by
  simp [witnessDataMatrix]
/-- The determinant of `witnessDataMatrix` equals `2`. -/
@[simp, grind =]
theorem det_witnessDataMatrix : witnessDataMatrix.det = 2 := by
  simp [witnessDataMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
/-- `witnessDataMatrix` has unit determinant (`IsUnit witnessDataMatrix.det`). -/
theorem isUnit_det_witnessDataMatrix : IsUnit witnessDataMatrix.det := by
  rw [det_witnessDataMatrix]; exact isUnit_iff_ne_zero.mpr two_ne_zero
/-- With unit weight variance $\sigma_w = 1$, the trace of the $4 \times 4$ transformed output
covariance matrix $\boldsymbol{\Sigma}_{\mathsf{y}}$ equals $2 \cdot (1^2 + 2^2) = 10$. -/
@[simp, grind =]
theorem trace_outputCovMatrix_witnessDataMatrix :
    (outputCovMatrix (Fin 2) 1 witnessDataMatrix).trace = 10 := by
  rw [outputCovMatrix_def]
  simp [witnessDataMatrix, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **Non-Degenerate Intended-Domain Witness for WMSE Successive Refinability**:
Instantiates `wmse_gaussian_successively_refinable` on `witnessDataMatrix = Matrix.diagonal ![1, 2]`
with $\sigma_w = 1$ and $D_1 = 6 > D_2 = 3 > 0$. -/
theorem exists_fin_two_wmse_successive_refinement_witness :
    let D : Fin 2 → ℝ := ![6, 3]
    witnessDataMatrix 0 0 ≠ witnessDataMatrix 1 1 ∧ IsUnit witnessDataMatrix.det ∧
    ∃ μ : Fin 2 → ℝ,
      StrictAnti μ ∧ (∀ k : Fin 2, 0 < μ k) ∧
      wmseWaterFillDistortion (Fin 2) 1 witnessDataMatrix (μ 0) = 6 ∧
      wmseWaterFillDistortion (Fin 2) 1 witnessDataMatrix (μ 1) = 3 ∧
      HasLaw (weightMatrixSourceSquare (Fin 2) 1 witnessDataMatrix)
        (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
        (outputTestChannelMeasure (Fin 2) 1 witnessDataMatrix μ) ∧
      (∀ k : Fin 2,
        expectedWMSE (outputTestChannelMeasure (Fin 2) 1 witnessDataMatrix μ)
          (weightMatrixSourceSquare (Fin 2) 1 witnessDataMatrix)
          (weightMatrixStageReconSquare (Fin 2) 1 witnessDataMatrix k.succ)
          witnessDataMatrix = D k) ∧
      (∑ j : Fin 2,
        waterFillIncrementalRate (outputEigenvalues (Fin 2) 1 witnessDataMatrix) μ j =
        wmseWaterFillRate (Fin 2) 1 witnessDataMatrix (μ 1)) ∧
      (∀ k : Fin 3,
        IndepFun
          (fun ω ↦ weightMatrixSourceSquare (Fin 2) 1 witnessDataMatrix ω -
            weightMatrixStageReconSquare (Fin 2) 1 witnessDataMatrix k ω)
          (fun ω (j : {j : Fin 3 // j ≤ k}) ↦
            weightMatrixStageReconSquare (Fin 2) 1 witnessDataMatrix j.val ω)
          (outputTestChannelMeasure (Fin 2) 1 witnessDataMatrix μ)) ∧
      (∀ k : Fin 3,
        IndepFun
          (fun ω ↦ (weightMatrixSourceSquare (Fin 2) 1 witnessDataMatrix ω -
            weightMatrixStageReconSquare (Fin 2) 1 witnessDataMatrix k ω) * witnessDataMatrix)
          (fun ω (j : {j : Fin 3 // j ≤ k}) ↦
            weightMatrixStageReconSquare (Fin 2) 1 witnessDataMatrix j.val ω)
          (outputTestChannelMeasure (Fin 2) 1 witnessDataMatrix μ)) := by
  dsimp only
  let D : Fin 2 → ℝ := ![6, 3]
  have hD_anti : StrictAnti D := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp [D]; norm_num
    · exact absurd hij (not_lt_of_gt Fin.zero_lt_one)
    · exact absurd hij (lt_irrefl _)
  have hD_pos : 0 < D (Fin.last 1) := by simp [D, Fin.last]
  have hD_le : D 0 ≤ (outputCovMatrix (Fin 2) 1 witnessDataMatrix).trace := by
    rw [trace_outputCovMatrix_witnessDataMatrix]; simp [D]; norm_num
  rcases wmse_gaussian_successively_refinable (Fin 2) one_ne_zero isUnit_det_witnessDataMatrix
      hD_anti hD_pos hD_le with
    ⟨μ, hμ_strict, hμ_pos, hμ_eq, hlaw, hwmse, hrate, hind_raw, hind_w⟩
  have hrate_last := hrate 1
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j ≤ (1 : Fin 2)) = Finset.univ := by
    ext j; fin_cases j <;> decide
  rw [hfilt] at hrate_last
  exact ⟨witnessDataMatrix_non_scalar, isUnit_det_witnessDataMatrix, μ, hμ_strict, hμ_pos,
    hμ_eq 0, hμ_eq 1, hlaw, hwmse, hrate_last, hind_raw, hind_w⟩

end ConcreteWitness

end Papers.arxiv_2606_12876
