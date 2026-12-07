module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kang, Liang Xu, "Sparsity-Based Kalman
   Filters for Data Assimilation", arXiv:1810.04236v1, https://arxiv.org/abs/1810.04236. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1810_04236.Defs

import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Progressive Extended Kalman Filter, Finite-Difference Linearization, and Step-Size Refinement

Formalization in Lean under standard Lean axioms of the Progressive Extended Kalman Filter
(Section 3) from Wei Kang and Liang Xu, *Sparsity-Based Kalman Filters for Data Assimilation*
(`arXiv:1810.04236v1`, https://arxiv.org/abs/1810.04236, CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), in `namespace Papers.arxiv_1810_04236`:

1. **Progressive covariance decomposition and columnwise finite-difference linearization**:
   `progCovIncrement`, `progLinearCov`, exact second-order expansion, Loewner defect bound,
   quadratic Frobenius bounds ($O(\Delta t^{2\alpha})$ and $O(\Delta t^2)$), and `progFiniteDiffCov`
   with affine exactness and Fréchet limit as $\delta \to 0$.
2. **Algorithm II (Progressive EKF)**:
   `progEKFForecastState`, `progEKFForecastObs`, `progEKFBkgCov` (component-evaluation exactness,
   `Set.univ` reduction, unconditional symmetry, `Matrix.sparsitySubmodule` invariance, and Fréchet
   limit), `progEKFGain`, `progEKFAnalysisState`, `progEKFAnalysisCov` (Joseph form, definiteness,
   and block-diagonal sparsity preservation), and multi-cycle trajectory `progEKFTraj`.
3. **Inner-loop step-size refinement and evaluation counts**:
   `refinedTimeStep`, `progRefinedStateSeq`, `progInnerStep`, `progRefinedBkgCov` ($n_p = 1$
   coincidence, symmetry/sparsity invariance, forward-Euler Lyapunov step, $1 / n_p^2$ single-step
   defect, and global $O(1 / n_p)$ convergence as $n_p \to \infty$), and `progEKFEvalCount`.

## Main declarations

- **Subsection 3.1**: `progCovIncrement`, `mul_transpose_eq_add_progCovIncrement`, `progLinearCov`,
  `isSymm_progLinearCov`, `progLinearCov_exact_expansion`, `sub_progLinearCov_eq`,
  `posSemidef_sub_progLinearCov`, `frobenius_norm_sub_progLinearCov_le`,
  `frobenius_norm_sub_progLinearCov_dt_le`, `frobenius_norm_sub_progLinearCov_dt_sq_le`,
  `progFiniteDiffCov`, `isSymm_progFiniteDiffCov`, `progFiniteDiffCov_affine`,
  `tendsto_progFiniteDiffCov_nhdsWithin_zero`.
- **Subsection 3.2**: `progEKFForecastState`, `progEKFForecastObs`, `progEKFBkgCov`,
  `progEKFBkgCov_eq_dense_proj`, `progEKFBkgCov_univ`, `isSymm_progEKFBkgCov`,
  `progEKFBkgCov_mem_sparsitySubmodule`, `tendsto_progEKFBkgCov_nhdsWithin_zero`,
  `tendsto_progEKFBkgCov_univ_nhdsWithin_zero`, `progEKFGain`, `progEKFAnalysisState`,
  `progEKFAnalysisCov`, `progEKFAnalysisCov_eq_kalmanMeasUpdateCov`, `progEKFAnalysisCov_eq_joseph`,
  `posSemidef_progEKFAnalysisCov`, `posDef_progEKFAnalysisCov`, `det_progEKFAnalysisCov_pos`,
  `isUnit_progEKFAnalysisCov`, `progEKFAnalysisCov_mem_blockDiagSparsity`, `progEKFTraj`,
  `isSymm_progEKFTraj_snd`, `progEKFTraj_snd_mem_blockDiagSparsity`.
- **Inner-loop refinement and evaluation counts**: `refinedTimeStep`, `refinedTimeStep_last`,
  `refinedTimeStep_succ_sub`, `progRefinedStateSeq`, `progInnerStep`, `progRefinedBkgCov`,
  `progRefinedBkgCov_one`, `isSymm_progRefinedBkgCov`, `progRefinedBkgCov_mem_sparsitySubmodule`,
  `progInnerStep_linear_univ`, `frobenius_norm_sub_progInnerStep_linear_eq`,
  `frobenius_norm_sub_progInnerStep_linear_lt_of_two_le`,
  `frobenius_norm_pow_add_sub_progRefinedBkgCov_le`,
  `tendsto_frobenius_norm_pow_add_sub_progRefinedBkgCov`, `progEKFEvalCount`,
  `progEKFEvalCount_eq`, `mul_card_add_ncard_le_progEKFEvalCount`,
  `progEKFEvalCount_lorenz96_sp7_np1`, `progEKFEvalCount_lorenz96_sp11_np1`,
  `progEKFEvalCount_lorenz96_sp11_np2`.

## Source correspondence

- `arXiv:1810.04236v1` (`root_SparsityKF_tex_v2.tex`):
  - Section 3.1, Eqs. (21)–(25) (lines 349–387): `progCovIncrement`,
    `mul_transpose_eq_add_progCovIncrement`, `progLinearCov`, `isSymm_progLinearCov`,
    `progLinearCov_exact_expansion`, `posSemidef_sub_progLinearCov`,
    `frobenius_norm_sub_progLinearCov_le`, `frobenius_norm_sub_progLinearCov_dt_le`,
    `frobenius_norm_sub_progLinearCov_dt_sq_le`, `progFiniteDiffCov`, `isSymm_progFiniteDiffCov`,
    `progFiniteDiffCov_affine`, `tendsto_progFiniteDiffCov_nhdsWithin_zero`.
  - Section 3.2, Algorithm II, Eqs. (26)–(29) (lines 388–424): `progEKFForecastState`,
    `progEKFForecastObs`, `progEKFBkgCov`, `progEKFBkgCov_eq_dense_proj`, `progEKFBkgCov_univ`,
    `isSymm_progEKFBkgCov`, `progEKFBkgCov_mem_sparsitySubmodule`,
    `tendsto_progEKFBkgCov_nhdsWithin_zero`, `progEKFGain`, `progEKFAnalysisState`,
    `progEKFAnalysisCov`, `progEKFAnalysisCov_eq_kalmanMeasUpdateCov`,
    `progEKFAnalysisCov_eq_joseph`, `posSemidef_progEKFAnalysisCov`, `posDef_progEKFAnalysisCov`,
    `progEKFAnalysisCov_mem_blockDiagSparsity`, `progEKFTraj`, `isSymm_progEKFTraj_snd`,
    `progEKFTraj_snd_mem_blockDiagSparsity`.
  - Section 3.2–3.3, Eqs. (30)–(31) and Table 3 (lines 425–476): `refinedTimeStep`,
    `refinedTimeStep_last`, `refinedTimeStep_succ_sub`, `progRefinedStateSeq`, `progInnerStep`,
    `progRefinedBkgCov`, `progRefinedBkgCov_one`, `isSymm_progRefinedBkgCov`,
    `progRefinedBkgCov_mem_sparsitySubmodule`, `progInnerStep_linear_univ`,
    `frobenius_norm_sub_progInnerStep_linear_eq`,
    `frobenius_norm_sub_progInnerStep_linear_lt_of_two_le`,
    `frobenius_norm_pow_add_sub_progRefinedBkgCov_le`,
    `tendsto_frobenius_norm_pow_add_sub_progRefinedBkgCov`, `progEKFEvalCount`,
    `mul_card_add_ncard_le_progEKFEvalCount`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04236

open Matrix

private lemma continuous_matrix_transpose {m n : Type*} :
    Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

/-! ### 1. Progressive covariance decomposition and columnwise finite-difference linearization -/

section ProgressiveMatrixAlgebra
variable {ι : Type*} [Fintype ι]
/-- Exact progressive forecast covariance increment $\Delta P^b = M_k P^a M_k^{\top} - P^a$. -/
def progCovIncrement (Mk Pa : Matrix ι ι ℝ) : Matrix ι ι ℝ := Mk * Pa * Mkᵀ - Pa
theorem progCovIncrement_def (Mk Pa : Matrix ι ι ℝ) :
    progCovIncrement Mk Pa = Mk * Pa * Mkᵀ - Pa := rfl
@[simp, grind =] theorem progCovIncrement_apply (Mk Pa : Matrix ι ι ℝ) (i j : ι) :
    progCovIncrement Mk Pa i j = (Mk * Pa * Mkᵀ) i j - Pa i j := rfl
@[simp, grind =] theorem add_progCovIncrement (Mk Pa : Matrix ι ι ℝ) :
    Pa + progCovIncrement Mk Pa = Mk * Pa * Mkᵀ := by rw [progCovIncrement_def]; abel
/-- Progressive covariance decomposition $M_k P^a M_k^{\top} = P^a + \Delta P^b$. -/
theorem mul_transpose_eq_add_progCovIncrement (Mk Pa : Matrix ι ι ℝ) :
    Mk * Pa * Mkᵀ = Pa + progCovIncrement Mk Pa := (add_progCovIncrement Mk Pa).symm
/-- When `Pa` is symmetric, `progCovIncrement Mk Pa` is symmetric. -/
theorem isSymm_progCovIncrement (Mk : Matrix ι ι ℝ) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) :
    (progCovIncrement Mk Pa).IsSymm := by
  rw [progCovIncrement_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hPa.eq, Matrix.mul_assoc]
/-- First-order progressive covariance $P^a + \Delta M P^a + (\Delta M P^a)^{\top}$. -/
def progLinearCov (ΔM Pa : Matrix ι ι ℝ) : Matrix ι ι ℝ := Pa + ΔM * Pa + (ΔM * Pa)ᵀ
theorem progLinearCov_def (ΔM Pa : Matrix ι ι ℝ) :
    progLinearCov ΔM Pa = Pa + ΔM * Pa + (ΔM * Pa)ᵀ := rfl
@[simp, grind =] theorem progLinearCov_apply (ΔM Pa : Matrix ι ι ℝ) (i j : ι) :
    progLinearCov ΔM Pa i j = Pa i j + (ΔM * Pa) i j + (ΔM * Pa) j i := rfl
@[simp, grind =] theorem progLinearCov_zero_left (Pa : Matrix ι ι ℝ) : progLinearCov 0 Pa = Pa := by
  rw [progLinearCov_def, Matrix.zero_mul, Matrix.transpose_zero, add_zero, add_zero]
@[simp, grind =] theorem progLinearCov_zero_right (ΔM : Matrix ι ι ℝ) : progLinearCov ΔM 0 = 0 := by
  rw [progLinearCov_def, Matrix.mul_zero, Matrix.transpose_zero, add_zero, add_zero]
/-- For symmetric `Pa`, `progLinearCov ΔM Pa = Pa + ΔM * Pa + Pa * ΔMᵀ`. -/
theorem progLinearCov_eq_of_isSymm (ΔM : Matrix ι ι ℝ) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) :
    progLinearCov ΔM Pa = Pa + ΔM * Pa + Pa * ΔMᵀ := by
  rw [progLinearCov_def, Matrix.transpose_mul, hPa.eq]
/-- When `Pa` is symmetric, `progLinearCov ΔM Pa` is symmetric for every `ΔM`. -/
theorem isSymm_progLinearCov (ΔM : Matrix ι ι ℝ) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) :
    (progLinearCov ΔM Pa).IsSymm := by
  rw [progLinearCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_transpose, hPa.eq]; abel

section IdentityExpansion
variable [DecidableEq ι]
/-- Exact second-order expansion $(I + \Delta M) P^a (I + \Delta M)^{\top} =
\mathrm{progLinearCov}(\Delta M, P^a) + \Delta M P^a \Delta M^{\top}$ for symmetric `Pa`. -/
theorem progLinearCov_exact_expansion (ΔM : Matrix ι ι ℝ) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) :
    (1 + ΔM) * Pa * (1 + ΔM)ᵀ = progLinearCov ΔM Pa + ΔM * Pa * ΔMᵀ := by
  rw [progLinearCov_eq_of_isSymm ΔM hPa, Matrix.transpose_add, Matrix.transpose_one]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
/-- For symmetric `Pa`, the truncation defect equals $\Delta M P^a \Delta M^{\top}$. -/
theorem sub_progLinearCov_eq (ΔM : Matrix ι ι ℝ) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) :
    (1 + ΔM) * Pa * (1 + ΔM)ᵀ - progLinearCov ΔM Pa = ΔM * Pa * ΔMᵀ := by
  rw [progLinearCov_exact_expansion ΔM hPa, add_sub_cancel_left]
/-- Loewner order bound: when `Pa.PosSemidef`, the progressive defect is `PosSemidef`. -/
theorem posSemidef_sub_progLinearCov (ΔM : Matrix ι ι ℝ) {Pa : Matrix ι ι ℝ}
    (hPa : Pa.PosSemidef) :
    ((1 + ΔM) * Pa * (1 + ΔM)ᵀ - progLinearCov ΔM Pa).PosSemidef := by
  rw [sub_progLinearCov_eq ΔM hPa.isHermitian.isSymm]; exact hPa.mul_mul_conjTranspose_same ΔM
end IdentityExpansion
end ProgressiveMatrixAlgebra

section FrobeniusBounds
open scoped Matrix.Norms.Frobenius
private lemma frobenius_norm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, Finset.sum_comm]; rfl
private lemma frobenius_norm_mul_mul_transpose_le {ι : Type*} [Fintype ι]
    (A X : Matrix ι ι ℝ) : ‖A * X * Aᵀ‖ ≤ ‖A‖ ^ 2 * ‖X‖ := by
  calc
    ‖A * X * Aᵀ‖ ≤ ‖A * X‖ * ‖Aᵀ‖ := Matrix.frobenius_norm_mul (A * X) Aᵀ
    _ = ‖A * X‖ * ‖A‖ := by rw [frobenius_norm_transpose_eq]
    _ ≤ (‖A‖ * ‖X‖) * ‖A‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul A X)
      (norm_nonneg A)
    _ = ‖A‖ ^ 2 * ‖X‖ := by ring

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Quadratic Frobenius error bound $\|(I + \Delta M) P^a (I + \Delta M)^{\top} -
\mathrm{progLinearCov}(\Delta M, P^a)\|_F \le \|\Delta M\|_F^2 \|P^a\|_F$ for symmetric `Pa`. -/
theorem frobenius_norm_sub_progLinearCov_le (ΔM : Matrix ι ι ℝ) {Pa : Matrix ι ι ℝ}
    (hPa : Pa.IsSymm) :
    ‖(1 + ΔM) * Pa * (1 + ΔM)ᵀ - progLinearCov ΔM Pa‖ ≤ ‖ΔM‖ ^ 2 * ‖Pa‖ := by
  rw [sub_progLinearCov_eq ΔM hPa]; exact frobenius_norm_mul_mul_transpose_le ΔM Pa
/-- Time-step Frobenius error scaling $C^2 \|P^a\|_F \Delta t^{2\alpha}$ when
$\|\Delta M\|_F \le C \Delta t^\alpha$ and $0 \le \Delta t$. -/
theorem frobenius_norm_sub_progLinearCov_dt_le {ΔM Pa : Matrix ι ι ℝ} {C dt α : ℝ}
    (hPa : Pa.IsSymm) (hdt : 0 ≤ dt) (hΔM : ‖ΔM‖ ≤ C * dt ^ α) :
    ‖(1 + ΔM) * Pa * (1 + ΔM)ᵀ - progLinearCov ΔM Pa‖ ≤ C ^ 2 * ‖Pa‖ * dt ^ (2 * α) := by
  have hsq : ‖ΔM‖ ^ 2 ≤ (C * dt ^ α) ^ 2 := pow_le_pow_left₀ (norm_nonneg ΔM) hΔM 2
  have hrpow : (dt ^ α) ^ 2 = dt ^ (2 * α) := by
    rw [mul_comm (2 : ℝ) α, Real.rpow_mul hdt α 2, Real.rpow_two]
  calc
    ‖(1 + ΔM) * Pa * (1 + ΔM)ᵀ - progLinearCov ΔM Pa‖
      ≤ ‖ΔM‖ ^ 2 * ‖Pa‖ := frobenius_norm_sub_progLinearCov_le ΔM hPa
    _ ≤ (C * dt ^ α) ^ 2 * ‖Pa‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg Pa)
    _ = C ^ 2 * ‖Pa‖ * dt ^ (2 * α) := by rw [← hrpow]; ring
/-- Quadratic $O(\Delta t^2)$ error bound when $0 \le \Delta t \le 1$, $\alpha \ge 1$, and
$\|\Delta M\|_F \le C \Delta t^\alpha$. -/
theorem frobenius_norm_sub_progLinearCov_dt_sq_le {ΔM Pa : Matrix ι ι ℝ} {C dt α : ℝ}
    (hPa : Pa.IsSymm) (hdt₀ : 0 ≤ dt) (hdt₁ : dt ≤ 1) (hα : 1 ≤ α) (hΔM : ‖ΔM‖ ≤ C * dt ^ α) :
    ‖(1 + ΔM) * Pa * (1 + ΔM)ᵀ - progLinearCov ΔM Pa‖ ≤ C ^ 2 * ‖Pa‖ * dt ^ 2 := by
  refine (frobenius_norm_sub_progLinearCov_dt_le hPa hdt₀ hΔM).trans ?_
  have hpow : dt ^ (2 * α) ≤ dt ^ 2 := by
    rcases eq_or_lt_of_le hdt₀ with rfl | hpos
    · rw [Real.zero_rpow (by linarith : 2 * α ≠ 0), sq, zero_mul]
    · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hpos hdt₁ (by linarith)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)
end
end FrobeniusBounds

section FiniteDiffLinearization
/-- Columnwise finite-difference progressive covariance formula
$(\mathcal{M}(x + \delta P^a) - \mathcal{M}(x)) / \delta +
(\mathcal{M}(x + \delta P^a) - \mathcal{M}(x))^{\top} / \delta - P^a$. -/
noncomputable def progFiniteDiffCov {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (δ : ℝ) (Pa : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / δ) • vecSubCols (mapCols M (vecAddCols x (δ • Pa))) (M x) +
    (1 / δ) • (vecSubCols (mapCols M (vecAddCols x (δ • Pa))) (M x))ᵀ - Pa
theorem progFiniteDiffCov_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (δ : ℝ)
    (Pa : Matrix ι ι ℝ) : progFiniteDiffCov M x δ Pa =
      (1 / δ) • vecSubCols (mapCols M (vecAddCols x (δ • Pa))) (M x) +
        (1 / δ) • (vecSubCols (mapCols M (vecAddCols x (δ • Pa))) (M x))ᵀ - Pa := rfl
@[simp, grind =] theorem progFiniteDiffCov_apply {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (δ : ℝ) (Pa : Matrix ι ι ℝ) (i j : ι) :
    progFiniteDiffCov M x δ Pa i j =
      (1 / δ) * (M (fun r ↦ x r + δ * Pa r j) i - M x i) +
        (1 / δ) * (M (fun r ↦ x r + δ * Pa r i) j - M x j) - Pa i j := rfl
/-- When `Pa` is symmetric, `progFiniteDiffCov M x δ Pa` is symmetric for every `M`, `x`, `δ`. -/
theorem isSymm_progFiniteDiffCov {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (δ : ℝ) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) :
    (progFiniteDiffCov M x δ Pa).IsSymm := by
  rw [progFiniteDiffCov_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose, hPa.eq,
    add_comm ((1 / δ) • (vecSubCols (mapCols M (vecAddCols x (δ • Pa))) (M x))ᵀ)]

section FintypeFiniteDiff
variable {ι : Type*} [Fintype ι]
private lemma smul_vecSubCols_mapCols_affine (Mk : Matrix ι ι ℝ) (c x : ι → ℝ) {δ : ℝ}
    (hδ : δ ≠ 0) (Pa : Matrix ι ι ℝ) :
    (1 / δ) • vecSubCols (mapCols (fun z ↦ Mk *ᵥ z + c) (vecAddCols x (δ • Pa)))
      (Mk *ᵥ x + c) = Mk * Pa := by
  ext i j
  have hlin : (fun r ↦ x r + δ * Pa r j) = x + δ • fun r ↦ Pa r j := rfl
  simp only [Matrix.smul_apply, vecSubCols_apply, mapCols_apply, vecAddCols_apply, smul_eq_mul]
  rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, smul_eq_mul]
  field_simp [hδ]; ring
private lemma tendsto_smul_vecSubCols_mapCols_nhdsWithin_zero {M : (ι → ℝ) → (ι → ℝ)}
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {Mk : Matrix ι ι ℝ} {x : ι → ℝ} (hM : HasFDerivAt M L x)
    (hL : ∀ v, L v = Mk *ᵥ v) (Pa : Matrix ι ι ℝ) :
    Filter.Tendsto
      (fun δ : ℝ ↦ (1 / δ) • vecSubCols (mapCols M (vecAddCols x (δ • Pa))) (M x))
      (nhdsWithin 0 {0}ᶜ) (nhds (Mk * Pa)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  let v : ι → ℝ := fun r ↦ Pa r j
  have hcoord := (tendsto_pi_nhds.mp (hM.hasLineDerivAt v).tendsto_slope_zero) i
  have hlim_eq : (L v) i = (Mk * Pa) i j := by
    rw [hL v]; simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← hlim_eq]; refine hcoord.congr fun δ ↦ ?_
  have hv : x + δ • v = fun r ↦ x r + δ * Pa r j := rfl
  simp [hv, one_div]

variable [DecidableEq ι]
/-- Exact affine identity: when $\mathcal{M}(z) = (I + \Delta M) z + c$, `Pa.IsSymm`, and `δ ≠ 0`,
`progFiniteDiffCov` equals `progLinearCov ΔM Pa`. -/
theorem progFiniteDiffCov_affine (ΔM : Matrix ι ι ℝ) (c x : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) :
    progFiniteDiffCov (fun z ↦ (1 + ΔM) *ᵥ z + c) x δ Pa = progLinearCov ΔM Pa := by
  rw [progFiniteDiffCov_def, ← Matrix.transpose_smul,
    smul_vecSubCols_mapCols_affine (1 + ΔM) c x hδ Pa, Matrix.add_mul, Matrix.one_mul,
    Matrix.transpose_add, hPa.eq, progLinearCov_def]; abel
/-- Fréchet-derivative convergence of `progFiniteDiffCov` to `progLinearCov ΔM Pa` as
$\delta \to 0$ ($\delta \neq 0$) when $L v = (I + \Delta M) v$ and `Pa.IsSymm`. -/
theorem tendsto_progFiniteDiffCov_nhdsWithin_zero {M : (ι → ℝ) → (ι → ℝ)}
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {ΔM : Matrix ι ι ℝ} {x : ι → ℝ} {Pa : Matrix ι ι ℝ}
    (hM : HasFDerivAt M L x) (hL : ∀ v, L v = (1 + ΔM) *ᵥ v) (hPa : Pa.IsSymm) :
    Filter.Tendsto (fun δ : ℝ ↦ progFiniteDiffCov M x δ Pa)
      (nhdsWithin 0 {0}ᶜ) (nhds (progLinearCov ΔM Pa)) := by
  have hD := tendsto_smul_vecSubCols_mapCols_nhdsWithin_zero hM hL Pa
  have hsum := (hD.add ((continuous_matrix_transpose.tendsto _).comp hD)).sub
    (tendsto_const_nhds (x := Pa))
  have htarget : (1 + ΔM) * Pa + ((1 + ΔM) * Pa)ᵀ - Pa = progLinearCov ΔM Pa := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.transpose_add, hPa.eq, progLinearCov_def]; abel
  rw [← htarget]; refine hsum.congr fun δ ↦ ?_
  dsimp only [Function.comp_def]; rw [progFiniteDiffCov_def, Matrix.transpose_smul]
end FintypeFiniteDiff
end FiniteDiffLinearization

/-! ### 2. Algorithm II: Progressive Extended Kalman Filter -/

section AlgorithmIIForecastAndBkg
/-- Step 1 forecast state $x^b = \mathcal{M}(x^a)$ of the Progressive EKF. -/
def progEKFForecastState {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ) : ι → ℝ := M xa
theorem progEKFForecastState_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ) :
    progEKFForecastState M xa = M xa := rfl
@[simp, grind =] theorem progEKFForecastState_apply {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (xa : ι → ℝ) (i : ι) : progEKFForecastState M xa i = M xa i := rfl
/-- Step 1 forecast observation $y^b = \mathcal{H}(\mathcal{M}(x^a))$ of the Progressive EKF. -/
def progEKFForecastObs {ι μ : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (xa : ι → ℝ) : μ → ℝ := H (M xa)
theorem progEKFForecastObs_def {ι μ : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (xa : ι → ℝ) : progEKFForecastObs M H xa = H (M xa) := rfl
@[simp, grind =] theorem progEKFForecastObs_apply {ι μ : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (xa : ι → ℝ) (r : μ) :
    progEKFForecastObs M H xa r = H (M xa) r := rfl
theorem progEKFForecastObs_eq_comp {ι μ : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (xa : ι → ℝ) :
    progEKFForecastObs M H xa = H (progEKFForecastState M xa) := rfl

section BkgCovGeneral
variable {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
/-- Step 2 component-evaluated sparse background error covariance of the Progressive EKF. -/
noncomputable def progEKFBkgCov (S : Set (ι × ι)) [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ)
    (Pa Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / δ) • Matrix.sparsityProj S (vecSubCols (compMapCols M S (vecAddCols xa (δ • Pa))) (M xa)) +
    (1 / δ) •
      (Matrix.sparsityProj S (vecSubCols (compMapCols M S (vecAddCols xa (δ • Pa))) (M xa)))ᵀ -
    Pa + Q
theorem progEKFBkgCov_def (S : Set (ι × ι)) [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ)
    (Pa Q : Matrix ι ι ℝ) : progEKFBkgCov M S xa δ Pa Q =
      (1 / δ) •
          Matrix.sparsityProj S (vecSubCols (compMapCols M S (vecAddCols xa (δ • Pa))) (M xa)) +
        (1 / δ) •
          (Matrix.sparsityProj S (vecSubCols (compMapCols M S (vecAddCols xa (δ • Pa))) (M xa)))ᵀ -
        Pa + Q := rfl
@[simp, grind =] theorem progEKFBkgCov_apply (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xa : ι → ℝ) (δ : ℝ) (Pa Q : Matrix ι ι ℝ) (i j : ι) :
    progEKFBkgCov M S xa δ Pa Q i j =
      (1 / δ) * (if (i, j) ∈ S then M (fun r ↦ xa r + δ * Pa r j) i - M xa i else 0) +
        (1 / δ) * (if (j, i) ∈ S then M (fun r ↦ xa r + δ * Pa r i) j - M xa j else 0) -
        Pa i j + Q i j := by
  rw [progEKFBkgCov_def]
  by_cases hij : (i, j) ∈ S <;> by_cases hji : (j, i) ∈ S <;> simp [hij, hji]
/-- Component-evaluation exactness: replacing `compMapCols M S` by `mapCols M` inside
`Matrix.sparsityProj S` yields the identical background covariance `progEKFBkgCov`. -/
theorem progEKFBkgCov_eq_dense_proj (S : Set (ι × ι)) [DecidablePred (· ∈ S)] (xa : ι → ℝ)
    (δ : ℝ) (Pa Q : Matrix ι ι ℝ) :
    progEKFBkgCov M S xa δ Pa Q =
      (1 / δ) • Matrix.sparsityProj S (vecSubCols (mapCols M (vecAddCols xa (δ • Pa))) (M xa)) +
        (1 / δ) •
          (Matrix.sparsityProj S (vecSubCols (mapCols M (vecAddCols xa (δ • Pa))) (M xa)))ᵀ -
        Pa + Q := by
  rw [progEKFBkgCov_def, sparsityProj_vecSubCols_compMapCols]
/-- On `Set.univ`, `progEKFBkgCov` reduces to `progFiniteDiffCov M xa δ Pa + Q`. -/
@[simp, grind =] theorem progEKFBkgCov_univ [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))]
    (xa : ι → ℝ) (δ : ℝ) (Pa Q : Matrix ι ι ℝ) :
    progEKFBkgCov M Set.univ xa δ Pa Q = progFiniteDiffCov M xa δ Pa + Q := by
  rw [progEKFBkgCov_eq_dense_proj, sparsityProj_univ, progFiniteDiffCov_def]
/-- Unconditional symmetry of `progEKFBkgCov` for any pattern `S` when `Pa, Q` are `IsSymm`. -/
theorem isSymm_progEKFBkgCov (S : Set (ι × ι)) [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ)
    {Pa Q : Matrix ι ι ℝ} (hPa : Pa.IsSymm) (hQ : Q.IsSymm) :
    (progEKFBkgCov M S xa δ Pa Q).IsSymm := by
  set B := Matrix.sparsityProj S (vecSubCols (compMapCols M S (vecAddCols xa (δ • Pa))) (M xa))
  rw [progEKFBkgCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_transpose, hPa.eq, hQ.eq, add_comm ((1 / δ) • Bᵀ) ((1 / δ) • B)]
/-- Sparsity-submodule invariance of Step 2 under `IsSymmPattern S`. -/
theorem progEKFBkgCov_mem_sparsitySubmodule {S : Set (ι × ι)} [DecidablePred (· ∈ S)]
    (xa : ι → ℝ) (δ : ℝ) {Pa Q : Matrix ι ι ℝ} (hS : IsSymmPattern S)
    (hPa : Pa ∈ Matrix.sparsitySubmodule ℝ S) (hQ : Q ∈ Matrix.sparsitySubmodule ℝ S) :
    progEKFBkgCov M S xa δ Pa Q ∈ Matrix.sparsitySubmodule ℝ S := by
  rw [progEKFBkgCov_def]
  have hB := Matrix.sparsityProj_mem_sparsitySubmodule S
    (vecSubCols (compMapCols M S (vecAddCols xa (δ • Pa))) (M xa))
  have hBT : _ ∈ Matrix.sparsitySubmodule ℝ S := Matrix.mem_sparsitySubmodule_iff.mpr fun i j hij ↦
    (Matrix.mem_sparsitySubmodule_iff.mp hB) j i fun hji ↦ hij (hS.mem_iff.mpr hji)
  exact Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ (1 / δ) hB) (Submodule.smul_mem _ (1 / δ) hBT))
    hPa) hQ
end BkgCovGeneral

private lemma continuous_sparsityProj {m n : Type*} (S : Set (m × n)) [DecidablePred (· ∈ S)] :
    Continuous (Matrix.sparsityProj S : Matrix m n ℝ → Matrix m n ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfun : (fun A : Matrix m n ℝ ↦ Matrix.sparsityProj S A i j) =
      if (i, j) ∈ S then fun A ↦ A i j else fun _ ↦ 0 := by
    ext A; by_cases hij : (i, j) ∈ S <;> simp [hij]
  rw [hfun]; split_ifs
  · exact (continuous_apply j).comp (continuous_apply i)
  · exact continuous_const
/-- Fréchet-derivative convergence of `progEKFBkgCov` as $\delta \to 0$ ($\delta \neq 0$). -/
theorem tendsto_progEKFBkgCov_nhdsWithin_zero {ι : Type*} [Fintype ι]
    {M : (ι → ℝ) → (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {Mk : Matrix ι ι ℝ}
    (S : Set (ι × ι)) [DecidablePred (· ∈ S)] {xa : ι → ℝ} (Pa Q : Matrix ι ι ℝ)
    (hM : HasFDerivAt M L xa) (hL : ∀ v, L v = Mk *ᵥ v) :
    Filter.Tendsto (fun δ : ℝ ↦ progEKFBkgCov M S xa δ Pa Q) (nhdsWithin 0 {0}ᶜ)
      (nhds (Matrix.sparsityProj S (Mk * Pa) + (Matrix.sparsityProj S (Mk * Pa))ᵀ - Pa + Q)) := by
  have hP := ((continuous_sparsityProj S).tendsto _).comp
    (tendsto_smul_vecSubCols_mapCols_nhdsWithin_zero hM hL Pa)
  have hcomb := ((hP.add ((continuous_matrix_transpose.tendsto _).comp hP)).sub
    (tendsto_const_nhds (x := Pa))).add (tendsto_const_nhds (x := Q))
  refine hcomb.congr fun δ ↦ ?_
  dsimp only [Function.comp_def]
  rw [progEKFBkgCov_eq_dense_proj, sparsityProj_smul, Matrix.transpose_smul]
/-- Dense-pattern Fréchet limit of `progEKFBkgCov` on `Set.univ` as $\delta \to 0$. -/
theorem tendsto_progEKFBkgCov_univ_nhdsWithin_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))]
    {M : (ι → ℝ) → (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {ΔM : Matrix ι ι ℝ}
    {xa : ι → ℝ} {Pa : Matrix ι ι ℝ} (Q : Matrix ι ι ℝ) (hM : HasFDerivAt M L xa)
    (hL : ∀ v, L v = (1 + ΔM) *ᵥ v) (hPa : Pa.IsSymm) :
    Filter.Tendsto (fun δ : ℝ ↦ progEKFBkgCov M Set.univ xa δ Pa Q) (nhdsWithin 0 {0}ᶜ)
      (nhds (progLinearCov ΔM Pa + Q)) := by
  simpa only [progEKFBkgCov_univ] using
    (tendsto_progFiniteDiffCov_nhdsWithin_zero hM hL hPa).add (tendsto_const_nhds (x := Q))
end AlgorithmIIForecastAndBkg

section AlgorithmIIAnalysis
variable {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
/-- Step 3 Kalman gain $\underline{P}^b H_k^{\top} (H_k \underline{P}^b H_k^{\top} + R)^{-1}$. -/
noncomputable def progEKFGain (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ)
    (Pb : Matrix ι ι ℝ) : Matrix ι μ ℝ := ProbabilityTheory.kalmanFilterGain Hk R Pb
theorem progEKFGain_def (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ) (Pb : Matrix ι ι ℝ) :
    progEKFGain Hk R Pb = ProbabilityTheory.kalmanFilterGain Hk R Pb := rfl
@[simp, grind =] theorem progEKFGain_apply (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ)
    (Pb : Matrix ι ι ℝ) (i : ι) (r : μ) :
    progEKFGain Hk R Pb i r = (Pb * Hkᵀ * (Hk * Pb * Hkᵀ + R)⁻¹) i r :=
  ProbabilityTheory.kalmanFilterGain_apply Hk R Pb i r
/-- Step 3 analysis state update $x^a = \mathcal{M}(x^a_{k-1}) + K (y_o - \mathcal{H}(x^b))$. -/
noncomputable def progEKFAnalysisState (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ) (xa : ι → ℝ) (Pb : Matrix ι ι ℝ)
    (yo : μ → ℝ) : ι → ℝ := M xa + progEKFGain Hk R Pb *ᵥ (yo - H (M xa))
theorem progEKFAnalysisState_def (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ) (xa : ι → ℝ) (Pb : Matrix ι ι ℝ) (yo : μ → ℝ) :
    progEKFAnalysisState M H Hk R xa Pb yo = M xa + progEKFGain Hk R Pb *ᵥ (yo - H (M xa)) := rfl
@[simp, grind =] theorem progEKFAnalysisState_apply (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ) (xa : ι → ℝ)
    (Pb : Matrix ι ι ℝ) (yo : μ → ℝ) (i : ι) :
    progEKFAnalysisState M H Hk R xa Pb yo i =
      M xa i + (progEKFGain Hk R Pb *ᵥ (yo - H (M xa))) i := rfl

section AnalysisCov
variable [DecidableEq ι]
/-- Step 3 analysis error covariance $\underline{P}^a = (I - K H_k) \underline{P}^b$. -/
noncomputable def progEKFAnalysisCov (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ)
    (Pb : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 - progEKFGain Hk R Pb * Hk) * Pb
theorem progEKFAnalysisCov_def (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ) (Pb : Matrix ι ι ℝ) :
    progEKFAnalysisCov Hk R Pb = (1 - progEKFGain Hk R Pb * Hk) * Pb := rfl
@[simp, grind =] theorem progEKFAnalysisCov_apply (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ)
    (Pb : Matrix ι ι ℝ) (i j : ι) : progEKFAnalysisCov Hk R Pb i j =
      (((1 : Matrix ι ι ℝ) - progEKFGain Hk R Pb * Hk) * Pb) i j := rfl
/-- Exact bridge identifying `progEKFAnalysisCov` with `ProbabilityTheory.kalmanMeasUpdateCov`. -/
theorem progEKFAnalysisCov_eq_kalmanMeasUpdateCov (Hk : Matrix μ ι ℝ) (R : Matrix μ μ ℝ)
    (Pb : Matrix ι ι ℝ) :
    progEKFAnalysisCov Hk R Pb = ProbabilityTheory.kalmanMeasUpdateCov Hk R Pb := by
  rw [progEKFAnalysisCov_def, progEKFGain_def, ProbabilityTheory.kalmanMeasUpdateCov_def]
/-- Stabilized Joseph form of `progEKFAnalysisCov` for `Pb.PosSemidef` and `R.PosDef`. -/
theorem progEKFAnalysisCov_eq_joseph (Hk : Matrix μ ι ℝ) {R : Matrix μ μ ℝ} {Pb : Matrix ι ι ℝ}
    (hPb : Pb.PosSemidef) (hR : R.PosDef) :
    progEKFAnalysisCov Hk R Pb =
      (1 - progEKFGain Hk R Pb * Hk) * Pb * (1 - progEKFGain Hk R Pb * Hk)ᵀ +
        progEKFGain Hk R Pb * R * (progEKFGain Hk R Pb)ᵀ := by
  rw [progEKFAnalysisCov_eq_kalmanMeasUpdateCov, progEKFGain_def,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph Hk hPb hR]
private lemma isSymm_progEKFAnalysisCov_of_isSymm (Hk : Matrix μ ι ℝ) {R : Matrix μ μ ℝ}
    {Pb : Matrix ι ι ℝ} (hPb : Pb.IsSymm) (hR : R.IsSymm) :
    (progEKFAnalysisCov Hk R Pb).IsSymm := by
  rw [progEKFAnalysisCov_eq_kalmanMeasUpdateCov, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
    ProbabilityTheory.kalmanFilterGain_def]
  set S := Hk * Pb * Hkᵀ + R
  have hS : S.IsSymm := by
    dsimp only [S]; rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPb.eq, hR.eq, Matrix.mul_assoc]
  have hSinv : S⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]
  rw [Matrix.IsSymm, Matrix.transpose_sub, hPb.eq]; congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPb.eq, hSinv.eq, Matrix.mul_assoc]
/-- Positive semidefiniteness of `progEKFAnalysisCov` for `Pb.PosSemidef` and `R.PosDef`. -/
theorem posSemidef_progEKFAnalysisCov (Hk : Matrix μ ι ℝ) {R : Matrix μ μ ℝ} {Pb : Matrix ι ι ℝ}
    (hPb : Pb.PosSemidef) (hR : R.PosDef) : (progEKFAnalysisCov Hk R Pb).PosSemidef := by
  rw [progEKFAnalysisCov_eq_kalmanMeasUpdateCov]
  exact ProbabilityTheory.posSemidef_kalmanMeasUpdateCov Hk hPb hR
/-- Full-rank positive definiteness of `progEKFAnalysisCov` when `Pb` and `R` are `PosDef`. -/
theorem posDef_progEKFAnalysisCov (Hk : Matrix μ ι ℝ) {R : Matrix μ μ ℝ} {Pb : Matrix ι ι ℝ}
    (hPb : Pb.PosDef) (hR : R.PosDef) : (progEKFAnalysisCov Hk R Pb).PosDef := by
  rw [progEKFAnalysisCov_eq_kalmanMeasUpdateCov]
  exact ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef Hk hPb hR
/-- Strict determinant positivity of `progEKFAnalysisCov` when `Pb` and `R` are `PosDef`. -/
theorem det_progEKFAnalysisCov_pos (Hk : Matrix μ ι ℝ) {R : Matrix μ μ ℝ} {Pb : Matrix ι ι ℝ}
    (hPb : Pb.PosDef) (hR : R.PosDef) : 0 < (progEKFAnalysisCov Hk R Pb).det :=
  (posDef_progEKFAnalysisCov Hk hPb hR).det_pos
/-- Invertibility of `progEKFAnalysisCov` as a matrix unit when `Pb` and `R` are `PosDef`. -/
theorem isUnit_progEKFAnalysisCov (Hk : Matrix μ ι ℝ) {R : Matrix μ μ ℝ} {Pb : Matrix ι ι ℝ}
    (hPb : Pb.PosDef) (hR : R.PosDef) : IsUnit (progEKFAnalysisCov Hk R Pb) :=
  (posDef_progEKFAnalysisCov Hk hPb hR).isUnit
end AnalysisCov
end AlgorithmIIAnalysis

section BlockDiagAndTrajectory
private def IsBlockCompat {α₁ α₂ β : Type*} (b₁ : α₁ → β) (b₂ : α₂ → β)
    (A : Matrix α₁ α₂ ℝ) : Prop := ∀ i j, b₁ i ≠ b₂ j → A i j = 0
private lemma isBlockCompat_iff_mem_blockDiagSparsity {α β : Type*} {b : α → β}
    {A : Matrix α α ℝ} :
    IsBlockCompat b b A ↔ A ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b) := by
  rw [Matrix.mem_sparsitySubmodule_iff]
  exact ⟨fun h i j hij ↦ h i j fun heq ↦ hij (Matrix.mem_blockDiagSparsity_iff.mpr heq),
    fun h i j hne ↦ h i j fun hmem ↦ hne (Matrix.mem_blockDiagSparsity_iff.mp hmem)⟩
private lemma IsBlockCompat.add {α₁ α₂ β : Type*} {b₁ : α₁ → β} {b₂ : α₂ → β}
    {A B : Matrix α₁ α₂ ℝ} (hA : IsBlockCompat b₁ b₂ A) (hB : IsBlockCompat b₁ b₂ B) :
    IsBlockCompat b₁ b₂ (A + B) := fun i j hne ↦ by simp [hA i j hne, hB i j hne]
private lemma IsBlockCompat.sub {α₁ α₂ β : Type*} {b₁ : α₁ → β} {b₂ : α₂ → β}
    {A B : Matrix α₁ α₂ ℝ} (hA : IsBlockCompat b₁ b₂ A) (hB : IsBlockCompat b₁ b₂ B) :
    IsBlockCompat b₁ b₂ (A - B) := fun i j hne ↦ by simp [hA i j hne, hB i j hne]
private lemma IsBlockCompat.one {α β : Type*} [DecidableEq α] (b : α → β) :
    IsBlockCompat b b (1 : Matrix α α ℝ) :=
  fun _ _ hne ↦ Matrix.one_apply_ne fun h ↦ hne (congrArg b h)
private lemma IsBlockCompat.transpose {α₁ α₂ β : Type*} {b₁ : α₁ → β} {b₂ : α₂ → β}
    {A : Matrix α₁ α₂ ℝ} (hA : IsBlockCompat b₁ b₂ A) : IsBlockCompat b₂ b₁ Aᵀ :=
  fun i j hne ↦ hA j i hne.symm
private lemma IsBlockCompat.mul {α₁ α₂ α₃ β : Type*} [Fintype α₂]
    {b₁ : α₁ → β} {b₂ : α₂ → β} {b₃ : α₃ → β} {A : Matrix α₁ α₂ ℝ} {B : Matrix α₂ α₃ ℝ}
    (hA : IsBlockCompat b₁ b₂ A) (hB : IsBlockCompat b₂ b₃ B) :
    IsBlockCompat b₁ b₃ (A * B) := by
  intro i j hne; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : b₁ i = b₂ k
  · rw [hB k j fun h ↦ hne (hik.trans h), mul_zero]
  · rw [hA i k hik, zero_mul]
private lemma IsBlockCompat.inv_of_isUnit {μ β : Type*} [Fintype μ] [DecidableEq μ]
    {bObs : μ → β} {S : Matrix μ μ ℝ} (hUnit : IsUnit S) (hS : IsBlockCompat bObs bObs S) :
    IsBlockCompat bObs bObs S⁻¹ := by
  let W := Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity bObs)
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hUnit
  let f : W →ₗ[ℝ] W :=
    { toFun := fun x ↦ ⟨S * x.1, isBlockCompat_iff_mem_blockDiagSparsity.mp
        (hS.mul (isBlockCompat_iff_mem_blockDiagSparsity.mpr x.2))⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mul_add S x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mul_smul S c x.1) }
  have hinj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    have hmul : S * x.1 = S * y.1 := congrArg Subtype.val hxy
    calc
      x.1 = (S⁻¹ * S) * x.1 := by rw [Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
      _ = S⁻¹ * (S * y.1) := by rw [Matrix.mul_assoc, hmul]
      _ = y.1 := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
  rcases LinearMap.surjective_of_injective hinj
    ⟨1, isBlockCompat_iff_mem_blockDiagSparsity.mp (IsBlockCompat.one bObs)⟩ with ⟨y, hy⟩
  have hSy : S * y.1 = 1 := congrArg Subtype.val hy
  have hinv_eq : S⁻¹ = y.1 := by
    calc
      S⁻¹ = S⁻¹ * (S * y.1) := by rw [hSy, Matrix.mul_one]
      _ = y.1 := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
  rw [hinv_eq]; exact isBlockCompat_iff_mem_blockDiagSparsity.mpr y.2

section
variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
private lemma progEKFAnalysisCov_mem_blockDiag_aux {β : Type*} {b : ι → β} {bObs : μ → β}
    {Hk : Matrix μ ι ℝ} {R : Matrix μ μ ℝ} {Pb : Matrix ι ι ℝ}
    (hPb_sp : Pb ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b))
    (hR_sp : R ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity bObs))
    (hHk : IsBlockCompat bObs b Hk)
    (hUnit : IsUnit (Hk * Pb * Hkᵀ + R)) :
    progEKFAnalysisCov Hk R Pb ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b) := by
  have hPb_c := isBlockCompat_iff_mem_blockDiagSparsity.mpr hPb_sp
  have hInnov := ((hHk.mul hPb_c).mul hHk.transpose).add
    (isBlockCompat_iff_mem_blockDiagSparsity.mpr hR_sp)
  have hInv : IsBlockCompat bObs bObs (Hk * Pb * Hkᵀ + R)⁻¹ :=
    hInnov.inv_of_isUnit hUnit
  have hK_c : IsBlockCompat b bObs (progEKFGain Hk R Pb) := by
    rw [progEKFGain_def, ProbabilityTheory.kalmanFilterGain_def]
    exact (hPb_c.mul hHk.transpose).mul hInv
  rw [← isBlockCompat_iff_mem_blockDiagSparsity, progEKFAnalysisCov_def]
  exact ((IsBlockCompat.one b).sub (hK_c.mul hHk)).mul hPb_c
/-- Block-diagonal sparsity preservation in Step 3 when `Pb.PosSemidef`, `R.PosDef`, and `Hk`
respects `(bObs, b)`. -/
theorem progEKFAnalysisCov_mem_blockDiagSparsity {β : Type*} {b : ι → β} {bObs : μ → β}
    {Hk : Matrix μ ι ℝ} {R : Matrix μ μ ℝ} {Pb : Matrix ι ι ℝ}
    (hPb_sp : Pb ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b))
    (hR_sp : R ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity bObs))
    (hPb : Pb.PosSemidef) (hR : R.PosDef) (hHk : ∀ r j, bObs r ≠ b j → Hk r j = 0) :
    progEKFAnalysisCov Hk R Pb ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b) :=
  progEKFAnalysisCov_mem_blockDiag_aux hPb_sp hR_sp hHk
    (ProbabilityTheory.isUnit_kalmanInnovCov Hk hPb hR)

section Trajectory
variable (M : ℕ → (ι → ℝ) → (ι → ℝ)) (H : ℕ → (ι → ℝ) → (μ → ℝ))
/-- Multi-cycle Progressive EKF trajectory `(xa(k), Pa(k))` across assimilation epochs `k`. -/
noncomputable def progEKFTraj (Hk : ℕ → Matrix μ ι ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (δ : ℝ) (Q : ℕ → Matrix ι ι ℝ) (R : ℕ → Matrix μ μ ℝ) (yo : ℕ → (μ → ℝ))
    (xa0 : ι → ℝ) (Pa0 : Matrix ι ι ℝ) : ℕ → (ι → ℝ) × Matrix ι ι ℝ
  | 0 => (xa0, Pa0)
  | k + 1 =>
    let prev := progEKFTraj Hk S δ Q R yo xa0 Pa0 k
    let Pb := progEKFBkgCov (M k) S prev.1 δ prev.2 (Q k)
    (progEKFAnalysisState (M k) (H k) (Hk k) (R k) prev.1 Pb (yo k),
      progEKFAnalysisCov (Hk k) (R k) Pb)
theorem progEKFTraj_def (Hk : ℕ → Matrix μ ι ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (δ : ℝ) (Q : ℕ → Matrix ι ι ℝ) (R : ℕ → Matrix μ μ ℝ) (yo : ℕ → (μ → ℝ))
    (xa0 : ι → ℝ) (Pa0 : Matrix ι ι ℝ) : progEKFTraj M H Hk S δ Q R yo xa0 Pa0 =
      Nat.rec (xa0, Pa0) fun k prev ↦
        let Pb := progEKFBkgCov (M k) S prev.1 δ prev.2 (Q k)
        (progEKFAnalysisState (M k) (H k) (Hk k) (R k) prev.1 Pb (yo k),
          progEKFAnalysisCov (Hk k) (R k) Pb) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp [progEKFTraj, ih]
@[simp, grind =] theorem progEKFTraj_zero (Hk : ℕ → Matrix μ ι ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (δ : ℝ) (Q : ℕ → Matrix ι ι ℝ) (R : ℕ → Matrix μ μ ℝ)
    (yo : ℕ → (μ → ℝ)) (xa0 : ι → ℝ) (Pa0 : Matrix ι ι ℝ) :
    progEKFTraj M H Hk S δ Q R yo xa0 Pa0 0 = (xa0, Pa0) := rfl
@[simp, grind =] theorem progEKFTraj_succ (Hk : ℕ → Matrix μ ι ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (δ : ℝ) (Q : ℕ → Matrix ι ι ℝ) (R : ℕ → Matrix μ μ ℝ)
    (yo : ℕ → (μ → ℝ)) (xa0 : ι → ℝ) (Pa0 : Matrix ι ι ℝ) (k : ℕ) :
    progEKFTraj M H Hk S δ Q R yo xa0 Pa0 (k + 1) =
      let prev := progEKFTraj M H Hk S δ Q R yo xa0 Pa0 k
      let Pb := progEKFBkgCov (M k) S prev.1 δ prev.2 (Q k)
      (progEKFAnalysisState (M k) (H k) (Hk k) (R k) prev.1 Pb (yo k),
        progEKFAnalysisCov (Hk k) (R k) Pb) := rfl
/-- Multi-cycle covariance symmetry along `progEKFTraj` for arbitrary sparsity patterns `S`. -/
theorem isSymm_progEKFTraj_snd (Hk : ℕ → Matrix μ ι ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (δ : ℝ) {Q : ℕ → Matrix ι ι ℝ} {R : ℕ → Matrix μ μ ℝ} (yo : ℕ → (μ → ℝ)) (xa0 : ι → ℝ)
    {Pa0 : Matrix ι ι ℝ} (hPa0 : Pa0.IsSymm) (hQ : ∀ k, (Q k).IsSymm)
    (hR : ∀ k, (R k).IsSymm) (k : ℕ) :
    (progEKFTraj M H Hk S δ Q R yo xa0 Pa0 k).2.IsSymm := by
  induction k with
  | zero => exact hPa0
  | succ k ih =>
    exact isSymm_progEKFAnalysisCov_of_isSymm (Hk k)
      (isSymm_progEKFBkgCov (M k) S _ δ ih (hQ k)) (hR k)
/-- Multi-cycle block-diagonal sparsity invariance along `progEKFTraj` when the innovation
covariance $H_j P^b_j H_j^{\top} + R_j$ is invertible at every step $j < k$. -/
theorem progEKFTraj_snd_mem_blockDiagSparsity {β : Type*} {b : ι → β} {bObs : μ → β}
    [DecidablePred (· ∈ Matrix.blockDiagSparsity b)] {Hk : ℕ → Matrix μ ι ℝ}
    (δ : ℝ) {Q : ℕ → Matrix ι ι ℝ} {R : ℕ → Matrix μ μ ℝ} (yo : ℕ → (μ → ℝ))
    (xa0 : ι → ℝ) {Pa0 : Matrix ι ι ℝ}
    (hPa0 : Pa0 ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b))
    (hQ : ∀ k, Q k ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b))
    (hR : ∀ k, R k ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity bObs))
    (hHk : ∀ k r j, bObs r ≠ b j → Hk k r j = 0) (k : ℕ)
    (hInnov : ∀ j < k,
      let prev := progEKFTraj M H Hk (Matrix.blockDiagSparsity b) δ Q R yo xa0 Pa0 j
      let Pb := progEKFBkgCov (M j) (Matrix.blockDiagSparsity b) prev.1 δ prev.2 (Q j)
      IsUnit (Hk j * Pb * (Hk j)ᵀ + R j)) :
    (progEKFTraj M H Hk (Matrix.blockDiagSparsity b) δ Q R yo xa0 Pa0 k).2 ∈
      Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity b) := by
  induction k with
  | zero => exact hPa0
  | succ k ih =>
    exact progEKFAnalysisCov_mem_blockDiag_aux
      (progEKFBkgCov_mem_sparsitySubmodule (M k) _ δ (isSymmPattern_blockDiagSparsity b)
        (ih fun j hj ↦ hInnov j (Nat.lt_succ_of_lt hj)) (hQ k))
      (hR k) (hHk k) (hInnov k (Nat.lt_succ_self k))
end Trajectory
end
end BlockDiagAndTrajectory

/-! ### 3. Inner-loop step-size refinement and component evaluation counts -/

section StepSizeRefinement
/-- Refined inner-loop time instant $t_s = (k - 1) \Delta t + s \frac{\Delta t}{n_p}$. -/
noncomputable def refinedTimeStep (k : ℕ) (dt : ℝ) (np s : ℕ) : ℝ :=
  ((k : ℝ) - 1) * dt + (s : ℝ) * (dt / (np : ℝ))
theorem refinedTimeStep_def (k : ℕ) (dt : ℝ) (np s : ℕ) :
    refinedTimeStep k dt np s = ((k : ℝ) - 1) * dt + (s : ℝ) * (dt / (np : ℝ)) := rfl
@[simp, grind =] theorem refinedTimeStep_zero (k : ℕ) (dt : ℝ) (np : ℕ) :
    refinedTimeStep k dt np 0 = ((k : ℝ) - 1) * dt := by simp [refinedTimeStep_def]
/-- At $s = n_p > 0$, `refinedTimeStep k dt np np` reaches the endpoint $k \Delta t$. -/
theorem refinedTimeStep_last (k : ℕ) (dt : ℝ) {np : ℕ} (hnp : 0 < np) :
    refinedTimeStep k dt np np = (k : ℝ) * dt := by
  rw [refinedTimeStep_def, mul_div_cancel₀ dt (Nat.cast_ne_zero.mpr hnp.ne')]; ring
/-- Uniform sub-step spacing $t_{s + 1} - t_s = \Delta t / n_p$. -/
theorem refinedTimeStep_succ_sub (k : ℕ) (dt : ℝ) (np s : ℕ) :
    refinedTimeStep k dt np (s + 1) - refinedTimeStep k dt np s = dt / (np : ℝ) := by
  rw [refinedTimeStep_def, refinedTimeStep_def]; push_cast; ring

section InnerRecursion
variable {ι : Type*}
/-- Inner-loop background state sequence $\tilde x^b(s)$ advancing via $\Psi_s(\tilde x^b(s))$. -/
def progRefinedStateSeq (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => xa
  | s + 1 => Ψ s (progRefinedStateSeq Ψ xa s)
theorem progRefinedStateSeq_def (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ) :
    progRefinedStateSeq Ψ xa = Nat.rec xa fun s xs ↦ Ψ s xs := by
  funext s; induction s with
  | zero => rfl
  | succ s ih => simp [progRefinedStateSeq, ih]
@[simp, grind =] theorem progRefinedStateSeq_zero (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ) :
    progRefinedStateSeq Ψ xa 0 = xa := rfl
@[simp, grind =] theorem progRefinedStateSeq_succ (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ)
    (s : ℕ) : progRefinedStateSeq Ψ xa (s + 1) = Ψ s (progRefinedStateSeq Ψ xa s) := rfl
/-- Single noise-free inner-loop progressive covariance update `progEKFBkgCov M S xb δ P 0`. -/
noncomputable def progInnerStep (M : (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xb : ι → ℝ) (δ : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ := progEKFBkgCov M S xb δ P 0
theorem progInnerStep_def (M : (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xb : ι → ℝ) (δ : ℝ) (P : Matrix ι ι ℝ) :
    progInnerStep M S xb δ P = progEKFBkgCov M S xb δ P 0 := rfl
@[simp, grind =] theorem progInnerStep_apply (M : (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xb : ι → ℝ) (δ : ℝ) (P : Matrix ι ι ℝ) (i j : ι) :
    progInnerStep M S xb δ P i j =
      (1 / δ) * (if (i, j) ∈ S then M (fun r ↦ xb r + δ * P r j) i - M xb i else 0) +
        (1 / δ) * (if (j, i) ∈ S then M (fun r ↦ xb r + δ * P r i) j - M xb j else 0) -
        P i j := by simp [progInnerStep_def]
@[simp, grind =] theorem progInnerStep_univ (M : (ι → ℝ) → (ι → ℝ))
    [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))] (xb : ι → ℝ) (δ : ℝ) (P : Matrix ι ι ℝ) :
    progInnerStep M Set.univ xb δ P = progFiniteDiffCov M xb δ P := by
  rw [progInnerStep_def, progEKFBkgCov_univ, add_zero]
/-- Refined Step 2 background error covariance iterating `progInnerStep` `np` times without noise
along `progRefinedStateSeq` and adding `Q` at the end. -/
noncomputable def progRefinedBkgCov (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ) (Pa Q : Matrix ι ι ℝ) (np : ℕ) : Matrix ι ι ℝ :=
  Nat.rec Pa (fun s Ps ↦ progInnerStep (Ψ s) S (progRefinedStateSeq Ψ xa s) δ Ps) np + Q
theorem progRefinedBkgCov_def (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ) (Pa Q : Matrix ι ι ℝ) (np : ℕ) :
    progRefinedBkgCov Ψ S xa δ Pa Q np =
      Nat.rec Pa (fun s Ps ↦ progInnerStep (Ψ s) S (progRefinedStateSeq Ψ xa s) δ Ps) np + Q := rfl
@[simp, grind =] theorem progRefinedBkgCov_zero (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ) (Pa Q : Matrix ι ι ℝ) :
    progRefinedBkgCov Ψ S xa δ Pa Q 0 = Pa + Q := rfl
/-- For `np = 1`, `progRefinedBkgCov` coincides with `progEKFBkgCov (Ψ 0) S xa δ Pa Q`. -/
@[simp, grind =] theorem progRefinedBkgCov_one (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ) (Pa Q : Matrix ι ι ℝ) :
    progRefinedBkgCov Ψ S xa δ Pa Q 1 = progEKFBkgCov (Ψ 0) S xa δ Pa Q := by
  change progEKFBkgCov (Ψ 0) S xa δ Pa 0 + Q = progEKFBkgCov (Ψ 0) S xa δ Pa Q
  rw [progEKFBkgCov_def, progEKFBkgCov_def, add_zero]
private lemma isSymm_innerRec (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) (s : ℕ) :
    (Nat.rec (motive := fun _ ↦ Matrix ι ι ℝ) Pa
      (fun r Pr ↦ progInnerStep (Ψ r) S (progRefinedStateSeq Ψ xa r) δ Pr) s).IsSymm := by
  induction s with
  | zero => exact hPa
  | succ r ih => exact isSymm_progEKFBkgCov (Ψ r) S _ δ ih Matrix.isSymm_zero
/-- Symmetry preservation of `progRefinedBkgCov` for all `np : ℕ` and arbitrary patterns `S`. -/
theorem isSymm_progRefinedBkgCov (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ) {Pa Q : Matrix ι ι ℝ} (np : ℕ)
    (hPa : Pa.IsSymm) (hQ : Q.IsSymm) :
    (progRefinedBkgCov Ψ S xa δ Pa Q np).IsSymm :=
  (isSymm_innerRec Ψ S xa δ hPa np).add hQ
/-- Sparsity-submodule preservation of `progRefinedBkgCov` for all `np : ℕ`. -/
theorem progRefinedBkgCov_mem_sparsitySubmodule (Ψ : ℕ → (ι → ℝ) → (ι → ℝ)) {S : Set (ι × ι)}
    [DecidablePred (· ∈ S)] (xa : ι → ℝ) (δ : ℝ) {Pa Q : Matrix ι ι ℝ} (np : ℕ)
    (hS : IsSymmPattern S) (hPa : Pa ∈ Matrix.sparsitySubmodule ℝ S)
    (hQ : Q ∈ Matrix.sparsitySubmodule ℝ S) :
    progRefinedBkgCov Ψ S xa δ Pa Q np ∈ Matrix.sparsitySubmodule ℝ S := by
  refine Submodule.add_mem _ ?_ hQ
  induction np with
  | zero => exact hPa
  | succ s ih =>
    exact progEKFBkgCov_mem_sparsitySubmodule (Ψ s) _ δ hS ih (Submodule.zero_mem _)
end InnerRecursion

section LyapunovSubstepping
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma frobenius_norm_lyapunov_linear_le (A X : Matrix ι ι ℝ) (h : ℝ) :
    ‖X + h • (A * X + X * Aᵀ)‖ ≤ (1 + 2 * |h| * ‖A‖) * ‖X‖ := by
  have hAX : ‖A * X‖ ≤ ‖A‖ * ‖X‖ := Matrix.frobenius_norm_mul A X
  have hXAT : ‖X * Aᵀ‖ ≤ ‖A‖ * ‖X‖ := by
    calc
      ‖X * Aᵀ‖ ≤ ‖X‖ * ‖Aᵀ‖ := Matrix.frobenius_norm_mul X Aᵀ
      _ = ‖A‖ * ‖X‖ := by rw [frobenius_norm_transpose_eq, mul_comm]
  calc
    ‖X + h • (A * X + X * Aᵀ)‖ ≤ ‖X‖ + |h| * ‖A * X + X * Aᵀ‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le X (h • (A * X + X * Aᵀ))
    _ ≤ ‖X‖ + |h| * (‖A * X‖ + ‖X * Aᵀ‖) := by gcongr; exact norm_add_le _ _
    _ ≤ ‖X‖ + |h| * (‖A‖ * ‖X‖ + ‖A‖ * ‖X‖) := by gcongr
    _ = (1 + 2 * |h| * ‖A‖) * ‖X‖ := by ring
private lemma frobenius_norm_conj_one_add_smul_le (A X : Matrix ι ι ℝ) (h : ℝ) :
    ‖(1 + h • A) * X * (1 + h • A)ᵀ‖ ≤ (1 + |h| * ‖A‖) ^ 2 * ‖X‖ := by
  have hexp : (1 + h • A) * X * (1 + h • A)ᵀ =
      (X + h • (A * X + X * Aᵀ)) + h ^ 2 • (A * X * Aᵀ) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, ← sq]; abel
  rw [hexp]
  calc
    ‖(X + h • (A * X + X * Aᵀ)) + h ^ 2 • (A * X * Aᵀ)‖
      ≤ ‖X + h • (A * X + X * Aᵀ)‖ + h ^ 2 * ‖A * X * Aᵀ‖ :=
        (norm_add_le (X + h • (A * X + X * Aᵀ)) (h ^ 2 • (A * X * Aᵀ))).trans_eq
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)])
    _ ≤ (1 + 2 * |h| * ‖A‖) * ‖X‖ + h ^ 2 * (‖A‖ ^ 2 * ‖X‖) :=
      add_le_add (frobenius_norm_lyapunov_linear_le A X h)
        (mul_le_mul_of_nonneg_left (frobenius_norm_mul_mul_transpose_le A X) (sq_nonneg h))
    _ = (1 + |h| * ‖A‖) ^ 2 * ‖X‖ := by rw [← sq_abs h]; ring

variable [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))]
/-- Forward-Euler differential Lyapunov action of a dense linear sub-step: for
$\Psi(z) = (I + (\Delta t / n_p) A) z$, symmetric `P`, and `δ ≠ 0`, `progInnerStep` equals
$P + (\Delta t / n_p)(A P + P A^{\top})$. -/
theorem progInnerStep_linear_univ (A : Matrix ι ι ℝ) (dt : ℝ) (np : ℕ) (xb : ι → ℝ)
    {δ : ℝ} (hδ : δ ≠ 0) {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    progInnerStep (fun z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) Set.univ xb δ P =
      P + (dt / (np : ℝ)) • (A * P + P * Aᵀ) := by
  have hfun : (fun z : ι → ℝ ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) =
      fun z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z + 0 := by ext z i; simp
  rw [progInnerStep_univ, hfun, progFiniteDiffCov_affine ((dt / (np : ℝ)) • A) 0 xb hδ hP,
    progLinearCov_eq_of_isSymm _ hP, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
    smul_add, add_assoc]
/-- Exact Frobenius norm $(\Delta t / n_p)^2 \|A P A^{\top}\|_F$ of the single-sub-step progressive
defect for symmetric `P` and `δ ≠ 0`. -/
theorem frobenius_norm_sub_progInnerStep_linear_eq (A : Matrix ι ι ℝ) (dt : ℝ) (np : ℕ)
    (xb : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0) {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    ‖(1 + (dt / (np : ℝ)) • A) * P * (1 + (dt / (np : ℝ)) • A)ᵀ -
        progInnerStep (fun z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) Set.univ xb δ P‖ =
      (dt / (np : ℝ)) ^ 2 * ‖A * P * Aᵀ‖ := by
  have hfun : (fun z : ι → ℝ ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) =
      fun z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z + 0 := by ext z i; simp
  rw [progInnerStep_univ, hfun, progFiniteDiffCov_affine ((dt / (np : ℝ)) • A) 0 xb hδ hP,
    sub_progLinearCov_eq ((dt / (np : ℝ)) • A) hP]
  simp only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul, ← sq, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (dt / (np : ℝ)))]
/-- Strict per-sub-step accuracy improvement for $n_p \ge 2$ when `Pa.IsSymm`, `δ ≠ 0`, `dt ≠ 0`,
and $A P^a A^{\top} \neq 0$. -/
theorem frobenius_norm_sub_progInnerStep_linear_lt_of_two_le {A Pa : Matrix ι ι ℝ} {dt δ : ℝ}
    {np : ℕ} (xb₁ xb₂ : ι → ℝ) (hPa : Pa.IsSymm) (hδ : δ ≠ 0) (hdt : dt ≠ 0)
    (hA : A * Pa * Aᵀ ≠ 0) (hnp : 2 ≤ np) :
    ‖(1 + (dt / (np : ℝ)) • A) * Pa * (1 + (dt / (np : ℝ)) • A)ᵀ -
        progInnerStep (fun z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) Set.univ xb₁ δ Pa‖ <
      ‖(1 + (dt / ((1 : ℕ) : ℝ)) • A) * Pa * (1 + (dt / ((1 : ℕ) : ℝ)) • A)ᵀ -
        progInnerStep (fun z ↦ (1 + (dt / ((1 : ℕ) : ℝ)) • A) *ᵥ z) Set.univ xb₂ δ Pa‖ := by
  rw [frobenius_norm_sub_progInnerStep_linear_eq A dt np xb₁ hδ hPa,
    frobenius_norm_sub_progInnerStep_linear_eq A dt 1 xb₂ hδ hPa]
  have hnp_gt : (1 : ℝ) < (np : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (np : ℝ) := Nat.ofNat_le_cast.mpr hnp; nlinarith
  have hsq_lt : (dt / (np : ℝ)) ^ 2 < (dt / ((1 : ℕ) : ℝ)) ^ 2 := by
    rw [Nat.cast_one, div_one, div_pow]; exact div_lt_self (sq_pos_of_ne_zero hdt) hnp_gt
  exact mul_lt_mul_of_pos_right hsq_lt (norm_pos_iff.mpr hA)

private lemma frobenius_norm_innerRec_linear_le (A : Matrix ι ι ℝ) (dt : ℝ) (np : ℕ)
    (xa : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) (s : ℕ) :
    ‖Nat.rec (motive := fun _ ↦ Matrix ι ι ℝ) Pa
        (fun r Pr ↦ progInnerStep (fun z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) Set.univ
          (progRefinedStateSeq (fun _ z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) xa r) δ Pr) s‖ ≤
      ((1 + |dt / (np : ℝ)| * ‖A‖) ^ 2) ^ s * ‖Pa‖ := by
  set h := dt / (np : ℝ); set q := (1 + |h| * ‖A‖) ^ 2
  induction s with
  | zero => simp
  | succ r ih =>
    set Pr := Nat.rec (motive := fun _ ↦ Matrix ι ι ℝ) Pa
      (fun r Pr ↦ progInnerStep (fun z ↦ (1 + h • A) *ᵥ z) Set.univ
        (progRefinedStateSeq (fun _ z ↦ (1 + h • A) *ᵥ z) xa r) δ Pr) r
    change ‖progInnerStep (fun z ↦ (1 + h • A) *ᵥ z) Set.univ _ δ Pr‖ ≤ q ^ (r + 1) * ‖Pa‖
    rw [progInnerStep_linear_univ A dt np _ hδ (isSymm_innerRec _ Set.univ xa δ hPa r)]
    have hstep : ‖Pr + h • (A * Pr + Pr * Aᵀ)‖ ≤ q * ‖Pr‖ :=
      (frobenius_norm_lyapunov_linear_le A Pr h).trans <| mul_le_mul_of_nonneg_right
        (by dsimp only [q]; nlinarith [sq_nonneg (|h| * ‖A‖)]) (norm_nonneg Pr)
    calc
      ‖Pr + h • (A * Pr + Pr * Aᵀ)‖ ≤ q * ‖Pr‖ := hstep
      _ ≤ q * (q ^ r * ‖Pa‖) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = q ^ (r + 1) * ‖Pa‖ := by rw [pow_succ', mul_assoc]

private lemma frobenius_norm_pow_sub_step_le (A : Matrix ι ι ℝ) (dt : ℝ) (np : ℕ)
    (xa : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0) {Pa : Matrix ι ι ℝ} (hPa : Pa.IsSymm) (s : ℕ) :
    ‖((1 + (dt / (np : ℝ)) • A) ^ s) * Pa * ((1 + (dt / (np : ℝ)) • A) ^ s)ᵀ -
        Nat.rec (motive := fun _ ↦ Matrix ι ι ℝ) Pa
          (fun r Pr ↦ progInnerStep (fun z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) Set.univ
            (progRefinedStateSeq (fun _ z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) xa r) δ Pr) s‖ ≤
      (s : ℝ) * ((1 + |dt / (np : ℝ)| * ‖A‖) ^ 2) ^ s *
        ((dt / (np : ℝ)) ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) := by
  set h := dt / (np : ℝ); set F := 1 + h • A; set q := (1 + |h| * ‖A‖) ^ 2
  have h1q : 1 ≤ q := one_le_pow₀ (by linarith [mul_nonneg (abs_nonneg h) (norm_nonneg A)])
  have hq0 : 0 ≤ q := by positivity
  induction s with
  | zero => simp
  | succ r ih =>
    set Er := (F ^ r) * Pa * (F ^ r)ᵀ
    set Pr := Nat.rec (motive := fun _ ↦ Matrix ι ι ℝ) Pa
      (fun j Pj ↦ progInnerStep (fun z ↦ F *ᵥ z) Set.univ
        (progRefinedStateSeq (fun _ z ↦ F *ᵥ z) xa j) δ Pj) r
    set stepPr := progInnerStep (fun z ↦ F *ᵥ z) Set.univ
      (progRefinedStateSeq (fun _ z ↦ F *ᵥ z) xa r) δ Pr
    have hsplit : (F ^ (r + 1)) * Pa * (F ^ (r + 1))ᵀ - stepPr =
        F * (Er - Pr) * Fᵀ + (F * Pr * Fᵀ - stepPr) := by
      rw [pow_succ', Matrix.transpose_mul]
      simp only [Er, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    have hLoc : ‖F * Pr * Fᵀ - stepPr‖ ≤ q ^ r * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) := by
      dsimp only [stepPr]
      rw [frobenius_norm_sub_progInnerStep_linear_eq A dt np _ hδ
        (isSymm_innerRec _ Set.univ xa δ hPa r)]
      have hPr_le := frobenius_norm_innerRec_linear_le A dt np xa hδ hPa r
      calc
        h ^ 2 * ‖A * Pr * Aᵀ‖ ≤ h ^ 2 * (‖A‖ ^ 2 * ‖Pr‖) :=
          mul_le_mul_of_nonneg_left (frobenius_norm_mul_mul_transpose_le A Pr) (sq_nonneg h)
        _ ≤ h ^ 2 * (‖A‖ ^ 2 * (q ^ r * ‖Pa‖)) := by gcongr
        _ = q ^ r * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) := by ring
    have hqs_le : q ^ r ≤ q ^ (r + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hq0 r) h1q
    change ‖(F ^ (r + 1)) * Pa * (F ^ (r + 1))ᵀ - stepPr‖ ≤ _
    rw [hsplit]
    calc
      ‖F * (Er - Pr) * Fᵀ + (F * Pr * Fᵀ - stepPr)‖
        ≤ q * ‖Er - Pr‖ + q ^ r * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) :=
          (norm_add_le _ _).trans (add_le_add (frobenius_norm_conj_one_add_smul_le A (Er - Pr) h)
            hLoc)
      _ ≤ q * ((r : ℝ) * q ^ r * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖)) +
            q ^ r * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) := by gcongr
      _ = ((r : ℝ) * q ^ (r + 1) + q ^ r) * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) := by rw [pow_succ']; ring
      _ ≤ ((r : ℝ) * q ^ (r + 1) + q ^ (r + 1)) * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((r + 1 : ℕ) : ℝ) * q ^ (r + 1) * (h ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) := by push_cast; ring

/-- Global $O(1 / n_p)$ Frobenius error bound for inner-loop step-size refinement: for any linear
sub-step family $\Psi_s(z) = (I + \frac{\Delta t}{n_p} A) z$, symmetric `Pa`, `δ ≠ 0`, and
`0 < np`, the cumulative discrepancy after $n_p$ inner steps is bounded by
$\frac{e^{2 |\Delta t| \|A\|_F} \Delta t^2 \|A\|_F^2 \|P^a\|_F}{n_p}$. -/
theorem frobenius_norm_pow_add_sub_progRefinedBkgCov_le (A : Matrix ι ι ℝ) (dt : ℝ)
    {np : ℕ} (xa : ι → ℝ) {δ : ℝ} {Pa : Matrix ι ι ℝ} (Q : Matrix ι ι ℝ)
    (hnp : 0 < np) (hδ : δ ≠ 0) (hPa : Pa.IsSymm) :
    ‖(((1 + (dt / (np : ℝ)) • A) ^ np) * Pa * ((1 + (dt / (np : ℝ)) • A) ^ np)ᵀ + Q) -
        progRefinedBkgCov (fun _ z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) Set.univ xa δ Pa Q np‖ ≤
      (Real.exp (2 * |dt| * ‖A‖) * dt ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) / (np : ℝ) := by
  have hne : (np : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnp.ne'
  have hpos : (0 : ℝ) < (np : ℝ) := Nat.cast_pos.mpr hnp
  have hexp_bound : ((1 + |dt / (np : ℝ)| * ‖A‖) ^ 2) ^ np ≤ Real.exp (2 * |dt| * ‖A‖) := by
    rw [← pow_mul, abs_div, abs_of_pos hpos]
    have hbase : 1 + |dt| / (np : ℝ) * ‖A‖ ≤ Real.exp (|dt| / (np : ℝ) * ‖A‖) := by
      simpa [add_comm] using Real.add_one_le_exp (|dt| / (np : ℝ) * ‖A‖)
    calc
      (1 + |dt| / (np : ℝ) * ‖A‖) ^ (2 * np)
        ≤ (Real.exp (|dt| / (np : ℝ) * ‖A‖)) ^ (2 * np) :=
          pow_le_pow_left₀ (by positivity) hbase (2 * np)
      _ = Real.exp (((2 * np : ℕ) : ℝ) * (|dt| / (np : ℝ) * ‖A‖)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * |dt| * ‖A‖) := by congr 1; push_cast; field_simp [hne]
  have hstep := frobenius_norm_pow_sub_step_le A dt np xa hδ hPa np
  have halg : (np : ℝ) * Real.exp (2 * |dt| * ‖A‖) * ((dt / (np : ℝ)) ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) =
      (Real.exp (2 * |dt| * ‖A‖) * dt ^ 2 * ‖A‖ ^ 2 * ‖Pa‖) / (np : ℝ) := by field_simp [hne]
  rw [progRefinedBkgCov_def, add_sub_add_right_eq_sub]
  refine hstep.trans ?_
  rw [← halg]; gcongr
/-- Convergence of the cumulative inner-loop refinement discrepancy to `0` as $n_p \to \infty$. -/
theorem tendsto_frobenius_norm_pow_add_sub_progRefinedBkgCov (A : Matrix ι ι ℝ) (dt : ℝ)
    (xa : ι → ℝ) {δ : ℝ} {Pa : Matrix ι ι ℝ} (Q : Matrix ι ι ℝ) (hδ : δ ≠ 0) (hPa : Pa.IsSymm) :
    Filter.Tendsto
      (fun np : ℕ ↦
        ‖(((1 + (dt / (np : ℝ)) • A) ^ np) * Pa * ((1 + (dt / (np : ℝ)) • A) ^ np)ᵀ + Q) -
          progRefinedBkgCov (fun _ z ↦ (1 + (dt / (np : ℝ)) • A) *ᵥ z) Set.univ xa δ Pa Q np‖)
      Filter.atTop (nhds 0) := by
  let C : ℝ := Real.exp (2 * |dt| * ‖A‖) * dt ^ 2 * ‖A‖ ^ 2 * ‖Pa‖
  have hupper : Filter.Tendsto (fun np : ℕ ↦ C / (np : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [Filter.eventually_gt_atTop 0] with np hnp
  exact frobenius_norm_pow_add_sub_progRefinedBkgCov_le A dt xa Q hnp hδ hPa
end LyapunovSubstepping

/-- Component evaluation count $n_p (n + n N_{\mathrm{sp}})$ for `np` inner-loop progressive rounds
on an $n$-dimensional state space with maximum column sparsity $N_{\mathrm{sp}}$. -/
def progEKFEvalCount (n Nsp np : ℕ) : ℕ := np * (n + n * Nsp)
theorem progEKFEvalCount_def (n Nsp np : ℕ) : progEKFEvalCount n Nsp np = np * (n + n * Nsp) := rfl
/-- Factored form `progEKFEvalCount n Nsp np = np * n * (1 + Nsp)`. -/
theorem progEKFEvalCount_eq (n Nsp np : ℕ) : progEKFEvalCount n Nsp np = np * n * (1 + Nsp) := by
  rw [progEKFEvalCount_def]; ring
/-- Upper bound on total scalar component evaluations across `np` inner-loop rounds via
`maxColSparsity S`. -/
theorem mul_card_add_ncard_le_progEKFEvalCount {ι : Type*} [Fintype ι] (S : Set (ι × ι))
    (np : ℕ) :
    np * (Fintype.card ι + S.ncard) ≤ progEKFEvalCount (Fintype.card ι) (maxColSparsity S) np := by
  rw [progEKFEvalCount_def]
  exact Nat.mul_le_mul_left np (Nat.add_le_add_left (ncard_le_card_mul_maxColSparsity S) _)
/-- Lorenz-96 benchmark evaluation count for $n = 40$, $N_{\mathrm{sp}} = 7$, $n_p = 1$: `320`. -/
theorem progEKFEvalCount_lorenz96_sp7_np1 : progEKFEvalCount 40 7 1 = 320 := rfl
/-- Lorenz-96 benchmark evaluation count for $n = 40$, $N_{\mathrm{sp}} = 11$, $n_p = 1$: `480`. -/
theorem progEKFEvalCount_lorenz96_sp11_np1 : progEKFEvalCount 40 11 1 = 480 := rfl
/-- Lorenz-96 benchmark evaluation count for $n = 40$, $N_{\mathrm{sp}} = 11$, $n_p = 2$: `960`. -/
theorem progEKFEvalCount_lorenz96_sp11_np2 : progEKFEvalCount 40 11 2 = 960 := rfl

end StepSizeRefinement

end Papers.arxiv_1810_04236
