module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Ricardo Baptista, Enoch Luk,
   Andrew Stuart, "Learning Optimal Filters Using Variational Inference", arXiv:2406.18066 (v1),
   https://arxiv.org/abs/2406.18066. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Fixed-Gain Gaussian Filtering, Extended Kalman Covariance Recursion, and Optimal Kalman Gain

This module formalizes the fixed-gain linear Gaussian filter recursion, the generalized extended
Kalman filter recursion with frozen gain, the variational optimality of the exact Kalman gain,
and the steady-state Kalman filter from Eviatar Bach, Ricardo Baptista, Enoch Luk, and Andrew
Stuart, *Learning Optimal Filters Using Variational Inference*, arXiv:2406.18066 (v1), under
standard Lean axioms.

## Main declarations

- Fixed-gain linear Gaussian filter (`Papers.arxiv_2406_18066`): `fixedGainForecastMean`,
  `fixedGainForecastCov`, `fixedGainAnalysisMean`, `fixedGainAnalysisCov`,
  `posDef_fixedGainAnalysisCov_of_posDef`, `fixedGainMeanSeq`, `fixedGainForecastMeanSeq`,
  `fixedGainCovSeq`, `fixedGainForecastCovSeq`, `posDef_fixedGainCovSeq`, together with symmetry,
  positive-semidefiniteness, positive-definiteness for arbitrary gains $K$ when
  $\widehat{C}, \Gamma \succ 0$, and full-observation ($H = I$) theorems.
- Generalized extended Kalman filter with fixed gain (`Papers.arxiv_2406_18066`):
  `nonlinearFixedGainForecastCov`, `nonlinearFixedGainMeanSeq`,
  `nonlinearFixedGainForecastMeanSeq`, `nonlinearFixedGainCovSeq`,
  `nonlinearFixedGainForecastCovSeq`, `nonlinearFixedGainMeanSeq_linear_eq`,
  `nonlinearFixedGainCovSeq_linear_eq`, `posDef_nonlinearFixedGainCovSeq`,
  `hasFDerivAt_affine_mulVec`, `fderiv_affine_mulVec`,
  `nonlinearFixedGainCovSeq_fderiv_affine_eq`, `jacobianMatrix`,
  `jacobianMatrix_affine_mulVec`, `nonlinearFixedGainCovSeq_jacobianMatrix_affine_eq`.
- Optimal Kalman gain and steady state (`Papers.arxiv_2406_18066`):
  `fixedGainAnalysisCov_eq_kalmanMeasUpdateCov_add_quad`, `fixedGainAnalysisCov_kalmanFilterGain`,
  `trace_kalmanMeasUpdateCov_le_fixedGainAnalysisCov`, `trace_fixedGainAnalysisCov_eq_iff`,
  `klDiv_fixedGain_kalman_eq_zero_at_kalmanFilterGain`, `klDiv_fixedGain_kalman_ne_top`,
  `klDiv_fixedGain_kalman_eq_zero_iff`, `IsSteadyStateKalman`,
  `fixedGainCovSeq_eq_steady_of_isSteadyStateKalman`,
  `fixedGainMeanSeq_eq_kalman_of_isSteadyStateKalman`, `exists_isSteadyStateKalman_posDef_witness`.

## Source correspondence

- Section 3.3:
  `fixedGainForecastMean`, `fixedGainForecastCov`, `fixedGainAnalysisMean`,
  `fixedGainAnalysisCov`, `posDef_fixedGainAnalysisCov_of_posDef`, `fixedGainMeanSeq`,
  `fixedGainForecastMeanSeq`, `fixedGainCovSeq`, `fixedGainForecastCovSeq`,
  `posDef_fixedGainCovSeq`, `fixedGainAnalysisMean_one`, `fixedGainAnalysisCov_one`.
- Section 3.4:
  `nonlinearFixedGainForecastCov`, `nonlinearFixedGainMeanSeq`,
  `nonlinearFixedGainForecastMeanSeq`, `nonlinearFixedGainCovSeq`,
  `nonlinearFixedGainForecastCovSeq`, `nonlinearFixedGainMeanSeq_linear_eq`,
  `nonlinearFixedGainCovSeq_linear_eq`, `posDef_nonlinearFixedGainCovSeq`,
  `hasFDerivAt_affine_mulVec`, `fderiv_affine_mulVec`,
  `nonlinearFixedGainCovSeq_fderiv_affine_eq`, `jacobianMatrix`,
  `jacobianMatrix_affine_mulVec`, `nonlinearFixedGainCovSeq_jacobianMatrix_affine_eq`.
- Appendix A.2:
  `fixedGainAnalysisCov_eq_kalmanMeasUpdateCov_add_quad`, `fixedGainAnalysisCov_kalmanFilterGain`,
  `posSemidef_fixedGainAnalysisCov_sub_kalmanMeasUpdateCov`,
  `trace_kalmanMeasUpdateCov_le_fixedGainAnalysisCov`, `trace_fixedGainAnalysisCov_eq_iff`,
  `kalmanPosteriorGaussian`, `fixedGainPosteriorGaussian`,
  `klDiv_fixedGain_kalman_eq_zero_at_kalmanFilterGain`, `klDiv_fixedGain_kalman_ne_top`,
  `klDiv_fixedGain_kalman_eq_zero_iff`, `IsSteadyStateKalman`,
  `fixedGainCovSeq_eq_steady_of_isSteadyStateKalman`,
  `fixedGainMeanSeq_eq_kalman_of_isSteadyStateKalman`, `exists_isSteadyStateKalman_posDef_witness`.

## Formalization notes

None.
-/

public section

open Matrix MeasureTheory ProbabilityTheory InformationTheory WithLp
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_18066

/-! ### 1. Fixed-Gain Gaussian Filter Recursion -/

section FixedGainLinearFilter
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Single-step linear forecast mean $\widehat{m}_{j+1} = A m_j$. -/
def fixedGainForecastMean (A : Matrix ι ι ℝ) (m : ι → ℝ) : ι → ℝ := A *ᵥ m
/-- Definitional unfolding of `fixedGainForecastMean`. -/
lemma fixedGainForecastMean_def (A : Matrix ι ι ℝ) (m : ι → ℝ) :
    fixedGainForecastMean A m = A *ᵥ m := by rfl
/-- Coordinate evaluation of `fixedGainForecastMean`. -/
@[simp, grind =] lemma fixedGainForecastMean_apply (A : Matrix ι ι ℝ) (m : ι → ℝ) (i : ι) :
    fixedGainForecastMean A m i = (A *ᵥ m) i := by rfl
/-- The linear forecast mean maps the zero vector to zero. -/
@[simp] lemma fixedGainForecastMean_zero (A : Matrix ι ι ℝ) :
    fixedGainForecastMean A (0 : ι → ℝ) = 0 := by
  rw [fixedGainForecastMean_def, mulVec_zero]
/-- Linearity of `fixedGainForecastMean` over vector addition. -/
lemma fixedGainForecastMean_add (A : Matrix ι ι ℝ) (m₁ m₂ : ι → ℝ) :
    fixedGainForecastMean A (m₁ + m₂) =
      fixedGainForecastMean A m₁ + fixedGainForecastMean A m₂ := by
  rw [fixedGainForecastMean_def, mulVec_add]; rfl
/-- Linearity of `fixedGainForecastMean` over vector subtraction. -/
lemma fixedGainForecastMean_sub (A : Matrix ι ι ℝ) (m₁ m₂ : ι → ℝ) :
    fixedGainForecastMean A (m₁ - m₂) =
      fixedGainForecastMean A m₁ - fixedGainForecastMean A m₂ := by
  rw [fixedGainForecastMean_def, mulVec_sub]; rfl
/-- Single-step linear forecast covariance $\widehat{C}_{j+1} = A C_j A^\top + \Sigma$. -/
def fixedGainForecastCov (A Q C : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * C * Aᵀ + Q
/-- Definitional unfolding of `fixedGainForecastCov`. -/
lemma fixedGainForecastCov_def (A Q C : Matrix ι ι ℝ) :
    fixedGainForecastCov A Q C = A * C * Aᵀ + Q := by rfl
/-- Entry `(i, j)` of `fixedGainForecastCov A Q C`. -/
@[simp, grind =] lemma fixedGainForecastCov_apply (A Q C : Matrix ι ι ℝ) (i j : ι) :
    fixedGainForecastCov A Q C i j = (A * C * Aᵀ + Q) i j := by rfl
/-- Bridge from `fixedGainForecastCov` to `ProbabilityTheory.kalmanTimeUpdateCov` with $G = I$. -/
lemma fixedGainForecastCov_eq_kalmanTimeUpdateCov [DecidableEq ι] (A Q C : Matrix ι ι ℝ) :
    fixedGainForecastCov A Q C =
      ProbabilityTheory.kalmanTimeUpdateCov A (1 : Matrix ι ι ℝ) Q C := by
  rw [fixedGainForecastCov_def, ProbabilityTheory.kalmanTimeUpdateCov_def,
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
/-- Symmetry preservation of `fixedGainForecastCov` when $C$ and $Q$ are symmetric. -/
lemma isSymm_fixedGainForecastCov (A : Matrix ι ι ℝ) {Q C : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hQ : Q.IsSymm) : (fixedGainForecastCov A Q C).IsSymm := by
  rw [fixedGainForecastCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq, hQ.eq, Matrix.mul_assoc]
/-- Positive semidefiniteness of `fixedGainForecastCov` when $C \succeq 0$ and $Q \succeq 0$. -/
theorem posSemidef_fixedGainForecastCov (A : Matrix ι ι ℝ) {Q C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hQ : Q.PosSemidef) : (fixedGainForecastCov A Q C).PosSemidef :=
  (hC.mul_mul_conjTranspose_same A).add hQ
/-- Strict positive definiteness of `fixedGainForecastCov` when $C \succeq 0$ and $Q \succ 0$. -/
theorem posDef_fixedGainForecastCov (A : Matrix ι ι ℝ) {Q C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hQ : Q.PosDef) : (fixedGainForecastCov A Q C).PosDef :=
  hQ.posSemidef_add (hC.mul_mul_conjTranspose_same A)
/-- Single-step fixed-gain analysis mean update
$m_{j+1} = \widehat{m}_{j+1} + K (y^\dagger_{j+1} - H \widehat{m}_{j+1})$. -/
def fixedGainAnalysisMean (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (mHat : ι → ℝ) (y : κ → ℝ) : ι → ℝ :=
  mHat + K *ᵥ (y - H *ᵥ mHat)
/-- Definitional unfolding of `fixedGainAnalysisMean`. -/
lemma fixedGainAnalysisMean_def (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (mHat : ι → ℝ) (y : κ → ℝ) :
    fixedGainAnalysisMean H K mHat y = mHat + K *ᵥ (y - H *ᵥ mHat) := by rfl
/-- Coordinate evaluation of `fixedGainAnalysisMean`. -/
@[simp, grind =] lemma fixedGainAnalysisMean_apply (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (mHat : ι → ℝ) (y : κ → ℝ) (i : ι) :
    fixedGainAnalysisMean H K mHat y i = (mHat + K *ᵥ (y - H *ᵥ mHat)) i := by rfl
/-- Linear combination form $m_{j+1} = (I - K H)\widehat{m}_{j+1} + K y^\dagger_{j+1}$ of
`fixedGainAnalysisMean`. -/
theorem fixedGainAnalysisMean_eq_one_sub_mulVec_add [DecidableEq ι]
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (mHat : ι → ℝ) (y : κ → ℝ) :
    fixedGainAnalysisMean H K mHat y = (1 - K * H) *ᵥ mHat + K *ᵥ y := by
  rw [fixedGainAnalysisMean_def, mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec]; abel
/-- Full-observation ($H = I$) specialization of `fixedGainAnalysisMean`:
$m_{j+1} = (I - K)\widehat{m}_{j+1} + K y^\dagger_{j+1}$. -/
theorem fixedGainAnalysisMean_one [DecidableEq ι] (K : Matrix ι ι ℝ) (mHat y : ι → ℝ) :
    fixedGainAnalysisMean (1 : Matrix ι ι ℝ) K mHat y = (1 - K) *ᵥ mHat + K *ᵥ y := by
  rw [fixedGainAnalysisMean_eq_one_sub_mulVec_add, Matrix.mul_one]
/-- Single-step fixed-gain analysis covariance update (Joseph formula):
$C_{j+1} = (I - K H)\widehat{C}_{j+1}(I - K H)^\top + K \Gamma K^\top$. -/
def fixedGainAnalysisCov [DecidableEq ι] (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) (CHat : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - K * H) * CHat * (1 - K * H)ᵀ + K * Γ * Kᵀ
/-- Definitional unfolding of `fixedGainAnalysisCov`. -/
lemma fixedGainAnalysisCov_def [DecidableEq ι] (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) (CHat : Matrix ι ι ℝ) :
    fixedGainAnalysisCov H Γ K CHat = (1 - K * H) * CHat * (1 - K * H)ᵀ + K * Γ * Kᵀ := by rfl
/-- Entry `(i, j)` of `fixedGainAnalysisCov H Γ K CHat`. -/
@[simp, grind =] lemma fixedGainAnalysisCov_apply [DecidableEq ι] (H : Matrix κ ι ℝ)
    (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) (CHat : Matrix ι ι ℝ) (i j : ι) :
    fixedGainAnalysisCov H Γ K CHat i j =
      (((1 : Matrix ι ι ℝ) - K * H) * CHat * ((1 : Matrix ι ι ℝ) - K * H)ᵀ + K * Γ * Kᵀ) i j :=
        by rfl
/-- Full-observation ($H = I$) specialization of `fixedGainAnalysisCov`:
$C_{j+1} = (I - K)\widehat{C}_{j+1}(I - K)^\top + K \Gamma K^\top$. -/
theorem fixedGainAnalysisCov_one [DecidableEq ι] (Γ K CHat : Matrix ι ι ℝ) :
    fixedGainAnalysisCov (1 : Matrix ι ι ℝ) Γ K CHat =
      (1 - K) * CHat * (1 - K)ᵀ + K * Γ * Kᵀ := by
  rw [fixedGainAnalysisCov_def, Matrix.mul_one]
/-- Symmetry preservation of `fixedGainAnalysisCov` when $\widehat{C}$ and $\Gamma$ are
symmetric. -/
lemma isSymm_fixedGainAnalysisCov [DecidableEq ι] (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (K : Matrix ι κ ℝ) {CHat : Matrix ι ι ℝ} (hC : CHat.IsSymm) (hΓ : Γ.IsSymm) :
    (fixedGainAnalysisCov H Γ K CHat).IsSymm := by
  rw [fixedGainAnalysisCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq, hΓ.eq,
    Matrix.mul_assoc, Matrix.mul_assoc]
/-- Positive semidefiniteness of the Joseph analysis covariance `fixedGainAnalysisCov` for every
candidate gain $K$ when $\widehat{C} \succeq 0$ and $\Gamma \succeq 0$. -/
theorem posSemidef_fixedGainAnalysisCov [DecidableEq ι] (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (K : Matrix ι κ ℝ) {CHat : Matrix ι ι ℝ} (hC : CHat.PosSemidef) (hΓ : Γ.PosSemidef) :
    (fixedGainAnalysisCov H Γ K CHat).PosSemidef :=
  (hC.mul_mul_conjTranspose_same (1 - K * H)).add (hΓ.mul_mul_conjTranspose_same K)
/-- Strict positive definiteness of `fixedGainAnalysisCov` when $\widehat{C} \succ 0$,
$\Gamma \succeq 0$, and $I - K H$ is invertible (`IsUnit`). -/
theorem posDef_fixedGainAnalysisCov [DecidableEq ι] {H : Matrix κ ι ℝ} {Γ : Matrix κ κ ℝ}
    {K : Matrix ι κ ℝ} {CHat : Matrix ι ι ℝ} (hC : CHat.PosDef) (hΓ : Γ.PosSemidef)
    (hU : IsUnit (1 - K * H)) : (fixedGainAnalysisCov H Γ K CHat).PosDef := by
  have hdet : (1 - K * H).det ≠ 0 := ((1 - K * H).isUnit_iff_isUnit_det.mp hU).ne_zero
  have hTdet : (1 - K * H)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have h1 : ((1 - K * H) * CHat * (1 - K * H)ᵀ).PosDef := by
    simpa using hC.conjTranspose_mul_mul_same (B := (1 - K * H)ᵀ)
      (Matrix.mulVec_injective_of_isUnit ((1 - K * H)ᵀ.isUnit_iff_isUnit_det.mpr (Ne.isUnit hTdet)))
  exact h1.add_posSemidef (hΓ.mul_mul_conjTranspose_same K)
/-- Strict positive definiteness of `fixedGainAnalysisCov` for every candidate gain $K$ whenever
$\widehat{C} \succ 0$ and $\Gamma \succ 0$ (without assuming invertibility of $I - K H$). -/
theorem posDef_fixedGainAnalysisCov_of_posDef [DecidableEq ι] (H : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} (K : Matrix ι κ ℝ) {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosDef) (hΓ : Γ.PosDef) : (fixedGainAnalysisCov H Γ K CHat).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(posSemidef_fixedGainAnalysisCov H K hC.posSemidef hΓ.posSemidef).isHermitian,
      fun x hx ↦ ?_⟩
  rw [fixedGainAnalysisCov_def, Matrix.add_mulVec, dotProduct_add]
  have h1 : star x ⬝ᵥ (((1 - K * H) * CHat * (1 - K * H)ᵀ) *ᵥ x) =
      star ((1 - K * H)ᵀ *ᵥ x) ⬝ᵥ (CHat *ᵥ ((1 - K * H)ᵀ *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      star_trivial, star_trivial, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h2 : star x ⬝ᵥ ((K * Γ * Kᵀ) *ᵥ x) = star (Kᵀ *ᵥ x) ⬝ᵥ (Γ *ᵥ (Kᵀ *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      star_trivial, star_trivial, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [h1, h2]
  have h1nn := hC.posSemidef.dotProduct_mulVec_nonneg ((1 - K * H)ᵀ *ᵥ x)
  have h2nn := hΓ.posSemidef.dotProduct_mulVec_nonneg (Kᵀ *ᵥ x)
  by_cases hKx : Kᵀ *ᵥ x = 0
  · have hux : (1 - K * H)ᵀ *ᵥ x = x := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.sub_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hKx, Matrix.mulVec_zero, sub_zero]
    rw [hux]; linarith [hC.dotProduct_mulVec_pos hx]
  · linarith [hΓ.dotProduct_mulVec_pos hKx]

section LinearSeq
variable (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
variable (K : Matrix ι κ ℝ) (m₀ : ι → ℝ) (C₀ : Matrix ι ι ℝ) (y : ℕ → κ → ℝ)
/-- Multi-step fixed-gain analysis mean sequence $m_j$ initialized at $m_0$ with observations
$y_j$ (representing $y^\dagger_{j+1}$). -/
def fixedGainMeanSeq : ℕ → ι → ℝ
  | 0 => m₀
  | j + 1 => fixedGainAnalysisMean H K (fixedGainForecastMean A (fixedGainMeanSeq j)) (y j)
/-- Definitional recursor form of `fixedGainMeanSeq`. -/
lemma fixedGainMeanSeq_def :
    fixedGainMeanSeq A H K m₀ y =
      Nat.rec m₀ fun j mj ↦ fixedGainAnalysisMean H K (fixedGainForecastMean A mj) (y j) := by
  funext j; induction j with | zero => rfl | succ j ih => simp [fixedGainMeanSeq, ih]
/-- Initial analysis mean `fixedGainMeanSeq A H K m₀ y 0 = m₀`. -/
@[simp, grind =] lemma fixedGainMeanSeq_zero : fixedGainMeanSeq A H K m₀ y 0 = m₀ := by rfl
/-- One-step recursion for `fixedGainMeanSeq` at step $j + 1$. -/
@[simp, grind =] lemma fixedGainMeanSeq_succ (j : ℕ) :
    fixedGainMeanSeq A H K m₀ y (j + 1) =
      fixedGainAnalysisMean H K
        (fixedGainForecastMean A (fixedGainMeanSeq A H K m₀ y j)) (y j) := by rfl
/-- Multi-step fixed-gain forecast mean sequence $\widehat{m}_{j+1} = A m_j$ indexed by step $j$. -/
def fixedGainForecastMeanSeq (j : ℕ) : ι → ℝ :=
  fixedGainForecastMean A (fixedGainMeanSeq A H K m₀ y j)
/-- Definitional unfolding of `fixedGainForecastMeanSeq`. -/
lemma fixedGainForecastMeanSeq_def :
    fixedGainForecastMeanSeq A H K m₀ y =
      fun j ↦ fixedGainForecastMean A (fixedGainMeanSeq A H K m₀ y j) := by rfl
/-- Evaluation of `fixedGainForecastMeanSeq` at step $j$. -/
@[simp, grind =] lemma fixedGainForecastMeanSeq_apply (j : ℕ) :
    fixedGainForecastMeanSeq A H K m₀ y j =
      fixedGainForecastMean A (fixedGainMeanSeq A H K m₀ y j) := by rfl

variable [DecidableEq ι]
/-- Multi-step fixed-gain analysis covariance sequence $C_j$ initialized at $C_0$. -/
def fixedGainCovSeq : ℕ → Matrix ι ι ℝ
  | 0 => C₀
  | j + 1 => fixedGainAnalysisCov H Γ K (fixedGainForecastCov A Q (fixedGainCovSeq j))
/-- Definitional recursor form of `fixedGainCovSeq`. -/
lemma fixedGainCovSeq_def :
    fixedGainCovSeq A H Q Γ K C₀ =
      Nat.rec C₀ fun _ Cj ↦ fixedGainAnalysisCov H Γ K (fixedGainForecastCov A Q Cj) := by
  funext j; induction j with | zero => rfl | succ j ih => simp [fixedGainCovSeq, ih]
/-- Initial analysis covariance `fixedGainCovSeq A H Q Γ K C₀ 0 = C₀`. -/
@[simp, grind =] lemma fixedGainCovSeq_zero : fixedGainCovSeq A H Q Γ K C₀ 0 = C₀ := by rfl
/-- One-step recursion for `fixedGainCovSeq` at step $j + 1$. -/
@[simp, grind =] lemma fixedGainCovSeq_succ (j : ℕ) :
    fixedGainCovSeq A H Q Γ K C₀ (j + 1) =
      fixedGainAnalysisCov H Γ K (fixedGainForecastCov A Q (fixedGainCovSeq A H Q Γ K C₀ j)) :=
        by rfl
/-- Multi-step fixed-gain forecast covariance sequence
$\widehat{C}_{j+1} = A C_j A^\top + \Sigma$ indexed by step $j$. -/
def fixedGainForecastCovSeq (j : ℕ) : Matrix ι ι ℝ :=
  fixedGainForecastCov A Q (fixedGainCovSeq A H Q Γ K C₀ j)
/-- Definitional unfolding of `fixedGainForecastCovSeq`. -/
lemma fixedGainForecastCovSeq_def :
    fixedGainForecastCovSeq A H Q Γ K C₀ =
      fun j ↦ fixedGainForecastCov A Q (fixedGainCovSeq A H Q Γ K C₀ j) := by rfl
/-- Evaluation of `fixedGainForecastCovSeq` at step $j$. -/
@[simp, grind =] lemma fixedGainForecastCovSeq_apply (j : ℕ) :
    fixedGainForecastCovSeq A H Q Γ K C₀ j =
      fixedGainForecastCov A Q (fixedGainCovSeq A H Q Γ K C₀ j) := by rfl
end LinearSeq

section LinearPositivity
variable [DecidableEq ι] (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
variable {Q : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} (K : Matrix ι κ ℝ) {C₀ : Matrix ι ι ℝ}
/-- Symmetry of `fixedGainCovSeq` at every step $j \in \mathbb{N}$ when $C_0, Q, \Gamma$ are
symmetric. -/
theorem isSymm_fixedGainCovSeq (hC₀ : C₀.IsSymm) (hQ : Q.IsSymm) (hΓ : Γ.IsSymm) (j : ℕ) :
    (fixedGainCovSeq A H Q Γ K C₀ j).IsSymm := by
  induction j with
  | zero => exact hC₀
  | succ j ih =>
    rw [fixedGainCovSeq_succ]
    exact isSymm_fixedGainAnalysisCov H K (isSymm_fixedGainForecastCov A ih hQ) hΓ
/-- Positive semidefiniteness of `fixedGainCovSeq` at every step $j \in \mathbb{N}$ when
$C_0, Q, \Gamma \succeq 0$. -/
theorem posSemidef_fixedGainCovSeq (hC₀ : C₀.PosSemidef) (hQ : Q.PosSemidef)
    (hΓ : Γ.PosSemidef) (j : ℕ) : (fixedGainCovSeq A H Q Γ K C₀ j).PosSemidef := by
  induction j with
  | zero => exact hC₀
  | succ j ih =>
    rw [fixedGainCovSeq_succ]
    exact posSemidef_fixedGainAnalysisCov H K (posSemidef_fixedGainForecastCov A ih hQ) hΓ
/-- Positive semidefiniteness of `fixedGainForecastCovSeq` at every step $j \in \mathbb{N}$ when
$C_0, Q, \Gamma \succeq 0$. -/
theorem posSemidef_fixedGainForecastCovSeq (hC₀ : C₀.PosSemidef) (hQ : Q.PosSemidef)
    (hΓ : Γ.PosSemidef) (j : ℕ) : (fixedGainForecastCovSeq A H Q Γ K C₀ j).PosSemidef :=
  posSemidef_fixedGainForecastCov A (posSemidef_fixedGainCovSeq A H K hC₀ hQ hΓ j) hQ
/-- Strict positive definiteness of `fixedGainForecastCovSeq` at every step $j \in \mathbb{N}$
when $C_0 \succeq 0$, $Q \succ 0$, and $\Gamma \succeq 0$. -/
theorem posDef_fixedGainForecastCovSeq (hC₀ : C₀.PosSemidef) (hQ : Q.PosDef)
    (hΓ : Γ.PosSemidef) (j : ℕ) : (fixedGainForecastCovSeq A H Q Γ K C₀ j).PosDef :=
  posDef_fixedGainForecastCov A (posSemidef_fixedGainCovSeq A H K hC₀ hQ.posSemidef hΓ j) hQ
/-- Strict positive definiteness of `fixedGainCovSeq` at every step $j \in \mathbb{N}$ for every
candidate gain $K$ when $C_0 \succ 0$, $Q \succ 0$, and $\Gamma \succ 0$. -/
theorem posDef_fixedGainCovSeq (hC₀ : C₀.PosDef) (hQ : Q.PosDef) (hΓ : Γ.PosDef) (j : ℕ) :
    (fixedGainCovSeq A H Q Γ K C₀ j).PosDef := by
  cases j with
  | zero => exact hC₀
  | succ j =>
    rw [fixedGainCovSeq_succ]
    exact posDef_fixedGainAnalysisCov_of_posDef H K
      (posDef_fixedGainForecastCovSeq A H K hC₀.posSemidef hQ hΓ.posSemidef j) hΓ
end LinearPositivity
end FixedGainLinearFilter

/-! ### 2. Generalized Extended Kalman Filter with Fixed Gain -/

section FixedGainExtendedKalmanFilter
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Single-step linearized forecast covariance $\widehat{C}_{j+1} = J_j C_j J_j^\top + \Sigma$ for
a nonlinear forward operator $\Psi$ with Jacobian $J_j$. -/
def nonlinearFixedGainForecastCov (J Q C : Matrix ι ι ℝ) : Matrix ι ι ℝ := J * C * Jᵀ + Q
/-- Definitional unfolding of `nonlinearFixedGainForecastCov`. -/
lemma nonlinearFixedGainForecastCov_def (J Q C : Matrix ι ι ℝ) :
    nonlinearFixedGainForecastCov J Q C = J * C * Jᵀ + Q := by rfl
/-- Entry `(i, j)` of `nonlinearFixedGainForecastCov J Q C`. -/
@[simp, grind =] lemma nonlinearFixedGainForecastCov_apply (J Q C : Matrix ι ι ℝ) (i j : ι) :
    nonlinearFixedGainForecastCov J Q C i j = (J * C * Jᵀ + Q) i j := by rfl
/-- Coincidence of `nonlinearFixedGainForecastCov J Q C` with `fixedGainForecastCov J Q C`. -/
lemma nonlinearFixedGainForecastCov_eq_fixedGainForecastCov (J Q C : Matrix ι ι ℝ) :
    nonlinearFixedGainForecastCov J Q C = fixedGainForecastCov J Q C := by rfl

section NonlinearSeq
variable (Ψ : (ι → ℝ) → (ι → ℝ)) (J : (ι → ℝ) → Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
variable (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ)
variable (m₀ : ι → ℝ) (C₀ : Matrix ι ι ℝ) (y : ℕ → κ → ℝ)
/-- Multi-step nonlinear fixed-gain analysis mean sequence $m_j$ for forward model $\Psi$ and
linear observation matrix $H$. -/
def nonlinearFixedGainMeanSeq : ℕ → ι → ℝ
  | 0 => m₀
  | j + 1 => fixedGainAnalysisMean H K (Ψ (nonlinearFixedGainMeanSeq j)) (y j)
/-- Definitional recursor form of `nonlinearFixedGainMeanSeq`. -/
lemma nonlinearFixedGainMeanSeq_def :
    nonlinearFixedGainMeanSeq Ψ H K m₀ y =
      Nat.rec m₀ fun j mj ↦ fixedGainAnalysisMean H K (Ψ mj) (y j) := by
  funext j; induction j with | zero => rfl | succ j ih => simp [nonlinearFixedGainMeanSeq, ih]
/-- Initial nonlinear fixed-gain analysis mean `nonlinearFixedGainMeanSeq Ψ H K m₀ y 0 = m₀`. -/
@[simp, grind =] lemma nonlinearFixedGainMeanSeq_zero :
    nonlinearFixedGainMeanSeq Ψ H K m₀ y 0 = m₀ := by rfl
/-- One-step recursion for `nonlinearFixedGainMeanSeq` at step $j + 1$. -/
@[simp, grind =] lemma nonlinearFixedGainMeanSeq_succ (j : ℕ) :
    nonlinearFixedGainMeanSeq Ψ H K m₀ y (j + 1) =
      fixedGainAnalysisMean H K (Ψ (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) (y j) := by rfl
/-- Multi-step nonlinear fixed-gain forecast mean sequence $\widehat{m}_{j+1} = \Psi(m_j)$. -/
def nonlinearFixedGainForecastMeanSeq (j : ℕ) : ι → ℝ :=
  Ψ (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)
/-- Definitional unfolding of `nonlinearFixedGainForecastMeanSeq`. -/
lemma nonlinearFixedGainForecastMeanSeq_def :
    nonlinearFixedGainForecastMeanSeq Ψ H K m₀ y =
      fun j ↦ Ψ (nonlinearFixedGainMeanSeq Ψ H K m₀ y j) := by rfl
/-- Evaluation of `nonlinearFixedGainForecastMeanSeq` at step $j$. -/
@[simp, grind =] lemma nonlinearFixedGainForecastMeanSeq_apply (j : ℕ) :
    nonlinearFixedGainForecastMeanSeq Ψ H K m₀ y j =
      Ψ (nonlinearFixedGainMeanSeq Ψ H K m₀ y j) := by rfl

variable [DecidableEq ι]
/-- Multi-step generalized extended Kalman analysis covariance sequence $C_j$ with state-dependent
Jacobian $J_j = J(m_j)$ and frozen gain $K$. -/
def nonlinearFixedGainCovSeq : ℕ → Matrix ι ι ℝ
  | 0 => C₀
  | j + 1 =>
      fixedGainAnalysisCov H Γ K
        (nonlinearFixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) Q
          (nonlinearFixedGainCovSeq j))
/-- Definitional recursor form of `nonlinearFixedGainCovSeq`. -/
lemma nonlinearFixedGainCovSeq_def :
    nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y =
      Nat.rec C₀ fun j Cj ↦
        fixedGainAnalysisCov H Γ K
          (nonlinearFixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) Q Cj) := by
  funext j; induction j with | zero => rfl | succ j ih => simp [nonlinearFixedGainCovSeq, ih]
/-- Initial covariance `nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y 0 = C₀`. -/
@[simp, grind =] lemma nonlinearFixedGainCovSeq_zero :
    nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y 0 = C₀ := by rfl
/-- One-step recursion for `nonlinearFixedGainCovSeq` at step $j + 1$. -/
@[simp, grind =] lemma nonlinearFixedGainCovSeq_succ (j : ℕ) :
    nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y (j + 1) =
      fixedGainAnalysisCov H Γ K
        (nonlinearFixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) Q
          (nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y j)) := by rfl
/-- Multi-step linearized forecast covariance sequence
$\widehat{C}_{j+1} = J(m_j) C_j J(m_j)^\top + \Sigma$. -/
def nonlinearFixedGainForecastCovSeq (j : ℕ) : Matrix ι ι ℝ :=
  nonlinearFixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) Q
    (nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y j)
/-- Definitional unfolding of `nonlinearFixedGainForecastCovSeq`. -/
lemma nonlinearFixedGainForecastCovSeq_def :
    nonlinearFixedGainForecastCovSeq Ψ J H Q Γ K m₀ C₀ y =
      fun j ↦ nonlinearFixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) Q
        (nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y j) := by rfl
/-- Evaluation of `nonlinearFixedGainForecastCovSeq` at step $j$. -/
@[simp, grind =] lemma nonlinearFixedGainForecastCovSeq_apply (j : ℕ) :
    nonlinearFixedGainForecastCovSeq Ψ J H Q Γ K m₀ C₀ y j =
      nonlinearFixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) Q
        (nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y j) := by rfl
end NonlinearSeq

/-- When $\Psi(m) = A m$, `nonlinearFixedGainMeanSeq` reduces to `fixedGainMeanSeq`. -/
theorem nonlinearFixedGainMeanSeq_linear_eq (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (m₀ : ι → ℝ) (y : ℕ → κ → ℝ) (j : ℕ) :
    nonlinearFixedGainMeanSeq (fun m ↦ A *ᵥ m) H K m₀ y j =
      fixedGainMeanSeq A H K m₀ y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [nonlinearFixedGainMeanSeq_succ, fixedGainMeanSeq_succ, ih, fixedGainForecastMean_def]
/-- When $\Psi(m) = A m$ and $J(m) = A$, `nonlinearFixedGainCovSeq` reduces to
`fixedGainCovSeq`. -/
theorem nonlinearFixedGainCovSeq_linear_eq [DecidableEq ι] (A : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ)
    (m₀ : ι → ℝ) (C₀ : Matrix ι ι ℝ) (y : ℕ → κ → ℝ) (j : ℕ) :
    nonlinearFixedGainCovSeq (fun m ↦ A *ᵥ m) (fun _ ↦ A) H Q Γ K m₀ C₀ y j =
      fixedGainCovSeq A H Q Γ K C₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [nonlinearFixedGainCovSeq_succ, fixedGainCovSeq_succ, ih,
      nonlinearFixedGainForecastCov_eq_fixedGainForecastCov]

section NonlinearPositivity
variable [DecidableEq ι] (Ψ : (ι → ℝ) → (ι → ℝ)) (J : (ι → ℝ) → Matrix ι ι ℝ)
variable (H : Matrix κ ι ℝ) {Q : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} (K : Matrix ι κ ℝ)
variable (m₀ : ι → ℝ) {C₀ : Matrix ι ι ℝ} (y : ℕ → κ → ℝ)
/-- Positive semidefiniteness of `nonlinearFixedGainCovSeq` at every step $j \in \mathbb{N}$ when
$C_0, Q, \Gamma \succeq 0$. -/
theorem posSemidef_nonlinearFixedGainCovSeq (hC₀ : C₀.PosSemidef) (hQ : Q.PosSemidef)
    (hΓ : Γ.PosSemidef) (j : ℕ) :
    (nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y j).PosSemidef := by
  induction j with
  | zero => exact hC₀
  | succ j ih =>
    rw [nonlinearFixedGainCovSeq_succ, nonlinearFixedGainForecastCov_eq_fixedGainForecastCov]
    exact posSemidef_fixedGainAnalysisCov H K
      (posSemidef_fixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j)) ih hQ) hΓ
/-- Strict positive definiteness of `nonlinearFixedGainForecastCovSeq` at every step
$j \in \mathbb{N}$ when $C_0 \succeq 0$, $Q \succ 0$, and $\Gamma \succeq 0$. -/
theorem posDef_nonlinearFixedGainForecastCovSeq (hC₀ : C₀.PosSemidef) (hQ : Q.PosDef)
    (hΓ : Γ.PosSemidef) (j : ℕ) :
    (nonlinearFixedGainForecastCovSeq Ψ J H Q Γ K m₀ C₀ y j).PosDef := by
  rw [nonlinearFixedGainForecastCovSeq_apply,
    nonlinearFixedGainForecastCov_eq_fixedGainForecastCov]
  exact posDef_fixedGainForecastCov (J (nonlinearFixedGainMeanSeq Ψ H K m₀ y j))
    (posSemidef_nonlinearFixedGainCovSeq Ψ J H K m₀ y hC₀ hQ.posSemidef hΓ j) hQ
/-- Strict positive definiteness of `nonlinearFixedGainCovSeq` at every step $j \in \mathbb{N}$
for every candidate gain $K$ when $C_0 \succ 0$, $Q \succ 0$, and $\Gamma \succ 0$. -/
theorem posDef_nonlinearFixedGainCovSeq (hC₀ : C₀.PosDef) (hQ : Q.PosDef) (hΓ : Γ.PosDef) (j : ℕ) :
    (nonlinearFixedGainCovSeq Ψ J H Q Γ K m₀ C₀ y j).PosDef := by
  cases j with
  | zero => exact hC₀
  | succ j =>
    rw [nonlinearFixedGainCovSeq_succ]
    exact posDef_fixedGainAnalysisCov_of_posDef H K
      (posDef_nonlinearFixedGainForecastCovSeq Ψ J H K m₀ y hC₀.posSemidef hQ hΓ.posSemidef j) hΓ
end NonlinearPositivity

section NonlinearJacobian
/-- Fréchet derivative of the affine map $m \mapsto A m + b$ at $m$. -/
theorem hasFDerivAt_affine_mulVec (A : Matrix ι ι ℝ) (b m : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ A *ᵥ x + b) A.mulVecLin.toContinuousLinearMap m := by
  simpa [Matrix.mulVecLin_apply] using A.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const b
/-- Fréchet derivative operator `fderiv ℝ` of the affine map $m \mapsto A m + b$ at $m$. -/
theorem fderiv_affine_mulVec (A : Matrix ι ι ℝ) (b m : ι → ℝ) :
    fderiv ℝ (fun x : ι → ℝ ↦ A *ᵥ x + b) m = A.mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_affine_mulVec A b m).fderiv
/-- When $\Psi(m) = A m + b$ and $J(m)$ is the matrix of `fderiv ℝ Ψ m`,
`nonlinearFixedGainCovSeq` reduces to `fixedGainCovSeq`. -/
theorem nonlinearFixedGainCovSeq_fderiv_affine_eq [DecidableEq ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ)
    (m₀ : ι → ℝ) (C₀ : Matrix ι ι ℝ) (y : ℕ → κ → ℝ) (j : ℕ) :
    nonlinearFixedGainCovSeq (fun m ↦ A *ᵥ m + b)
        (fun m ↦ LinearMap.toMatrix'
          (fderiv ℝ (fun x ↦ A *ᵥ x + b) m : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
        H Q Γ K m₀ C₀ y j =
      fixedGainCovSeq A H Q Γ K C₀ j := by
  have hJ : ∀ m : ι → ℝ,
      LinearMap.toMatrix' (fderiv ℝ (fun x ↦ A *ᵥ x + b) m : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = A :=
    fun m ↦ by rw [fderiv_affine_mulVec]; exact LinearMap.toMatrix'_toLin' A
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nonlinearFixedGainCovSeq_succ, fixedGainCovSeq_succ, ih, hJ,
      nonlinearFixedGainForecastCov_eq_fixedGainForecastCov]
/-- Coordinate Jacobian matrix $J_\Psi(m)$ of $\Psi : (\iota \to \mathbb{R}) \to
(\iota \to \mathbb{R})$ at $m$, representing `fderiv ℝ Ψ m` in the standard basis. -/
noncomputable def jacobianMatrix [DecidableEq ι] (Ψ : (ι → ℝ) → (ι → ℝ)) (m : ι → ℝ) :
    Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ Ψ m : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
/-- Definitional unfolding of `jacobianMatrix`. -/
lemma jacobianMatrix_def [DecidableEq ι] (Ψ : (ι → ℝ) → (ι → ℝ)) (m : ι → ℝ) :
    jacobianMatrix Ψ m = LinearMap.toMatrix' (fderiv ℝ Ψ m : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := by rfl
/-- Entry `(i, j)` of `jacobianMatrix Ψ m`. -/
@[simp, grind =] lemma jacobianMatrix_apply [DecidableEq ι]
    (Ψ : (ι → ℝ) → (ι → ℝ)) (m : ι → ℝ) (i j : ι) :
    jacobianMatrix Ψ m i j = fderiv ℝ Ψ m (Pi.single j 1) i := by
  rw [jacobianMatrix_def, LinearMap.toMatrix'_apply]; rfl
/-- Computing `jacobianMatrix Ψ m` from an explicit Fréchet derivative `HasFDerivAt Ψ L m`. -/
theorem jacobianMatrix_eq_of_hasFDerivAt [DecidableEq ι] {Ψ : (ι → ℝ) → (ι → ℝ)}
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {m : ι → ℝ} (hΨ : HasFDerivAt Ψ L m) :
    jacobianMatrix Ψ m = LinearMap.toMatrix' (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := by
  rw [jacobianMatrix_def, hΨ.fderiv]
/-- The Jacobian matrix of the affine map $m \mapsto A m + b$ equals $A$ at every point $m$. -/
theorem jacobianMatrix_affine_mulVec [DecidableEq ι] (A : Matrix ι ι ℝ) (b m : ι → ℝ) :
    jacobianMatrix (fun x : ι → ℝ ↦ A *ᵥ x + b) m = A := by
  rw [jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_affine_mulVec A b m)]
  exact LinearMap.toMatrix'_toLin' A
/-- When $\Psi(m) = A m + b$ and $J(m) = \mathrm{jacobianMatrix}\;\Psi\;m$,
`nonlinearFixedGainCovSeq` reduces to `fixedGainCovSeq`. -/
theorem nonlinearFixedGainCovSeq_jacobianMatrix_affine_eq [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : ι → ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ)
    (m₀ : ι → ℝ) (C₀ : Matrix ι ι ℝ) (y : ℕ → κ → ℝ) (j : ℕ) :
    nonlinearFixedGainCovSeq (fun m ↦ A *ᵥ m + b) (jacobianMatrix (fun m ↦ A *ᵥ m + b))
        H Q Γ K m₀ C₀ y j =
      fixedGainCovSeq A H Q Γ K C₀ j :=
  nonlinearFixedGainCovSeq_fderiv_affine_eq A b H Q Γ K m₀ C₀ y j
end NonlinearJacobian
end FixedGainExtendedKalmanFilter

/-! ### 3. Exact Kalman Filter, Variational Optimality of the Kalman Gain, and Steady State -/

section KalmanOptimalityAndSteadyState
variable {ι κ : Type*}
private lemma diag_mul_mul_transpose_eq_dotProduct_mulVec [Fintype κ]
    (Δ : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (i : ι) :
    (Δ * S * Δᵀ) i i = star (Δ i) ⬝ᵥ (S *ᵥ Δ i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, star_trivial,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

variable [Fintype ι] [Fintype κ] [DecidableEq ι]
/-- Gaussian analysis distribution $\mathcal{N}(m_{j+1}(K), C_{j+1}(K))$ on
`EuclideanSpace ℝ ι` produced by a candidate gain $K$ from $(\widehat{m}, \widehat{C}, y)$. -/
noncomputable def fixedGainPosteriorGaussian (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) (mHat : ι → ℝ) (CHat : Matrix ι ι ℝ) (y : κ → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian
    (toLp 2 (fixedGainAnalysisMean H K mHat y)) (fixedGainAnalysisCov H Γ K CHat)
/-- Definitional unfolding of `fixedGainPosteriorGaussian`. -/
lemma fixedGainPosteriorGaussian_def (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ)
    (mHat : ι → ℝ) (CHat : Matrix ι ι ℝ) (y : κ → ℝ) :
    fixedGainPosteriorGaussian H Γ K mHat CHat y =
      ProbabilityTheory.multivariateGaussian
        (toLp 2 (fixedGainAnalysisMean H K mHat y)) (fixedGainAnalysisCov H Γ K CHat) := by rfl
/-- `fixedGainPosteriorGaussian` is a Borel probability measure on `EuclideanSpace ℝ ι`. -/
instance instIsProbabilityMeasureFixedGainPosteriorGaussian (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) (mHat : ι → ℝ) (CHat : Matrix ι ι ℝ) (y : κ → ℝ) :
    IsProbabilityMeasure (fixedGainPosteriorGaussian H Γ K mHat CHat y) := by
  rw [fixedGainPosteriorGaussian_def]; infer_instance

variable [DecidableEq κ]
/-- Completion-of-squares decomposition of `fixedGainAnalysisCov` around the optimal Kalman gain
$K^* = \mathrm{kalmanFilterGain}\;H\;\Gamma\;\widehat{C}$. -/
theorem fixedGainAnalysisCov_eq_kalmanMeasUpdateCov_add_quad (H : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} (K : Matrix ι κ ℝ) {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    fixedGainAnalysisCov H Γ K CHat =
      ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat +
        (K - ProbabilityTheory.kalmanFilterGain H Γ CHat) *
          ProbabilityTheory.kalmanInnovCov H Γ CHat *
          (K - ProbabilityTheory.kalmanFilterGain H Γ CHat)ᵀ := by
  rw [fixedGainAnalysisCov_def]; exact ProbabilityTheory.joseph_completion_of_squares H hC hΓ K
/-- At the optimal Kalman gain $K = \mathrm{kalmanFilterGain}\;H\;\Gamma\;\widehat{C}$, the Joseph
fixed-gain analysis covariance coincides with `ProbabilityTheory.kalmanMeasUpdateCov`. -/
theorem fixedGainAnalysisCov_kalmanFilterGain (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    {CHat : Matrix ι ι ℝ} (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    fixedGainAnalysisCov H Γ (ProbabilityTheory.kalmanFilterGain H Γ CHat) CHat =
      ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat := by
  rw [fixedGainAnalysisCov_eq_kalmanMeasUpdateCov_add_quad H
    (ProbabilityTheory.kalmanFilterGain H Γ CHat) hC hΓ, sub_self,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]
/-- Loewner optimality of the Kalman gain: for every candidate gain $K$, the excess covariance
`fixedGainAnalysisCov H Γ K CHat - kalmanMeasUpdateCov H Γ CHat` is positive semidefinite. -/
theorem posSemidef_fixedGainAnalysisCov_sub_kalmanMeasUpdateCov (H : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} (K : Matrix ι κ ℝ) {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    (fixedGainAnalysisCov H Γ K CHat -
      ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat).PosSemidef := by
  rw [fixedGainAnalysisCov_eq_kalmanMeasUpdateCov_add_quad H K hC hΓ, add_sub_cancel_left]
  exact (ProbabilityTheory.posDef_kalmanInnovCov H hC hΓ).posSemidef.mul_mul_conjTranspose_same
    (K - ProbabilityTheory.kalmanFilterGain H Γ CHat)
/-- Trace (minimum mean-square error) optimality of the Kalman gain: for every candidate gain $K$,
$\mathrm{tr}(\mathrm{kalmanMeasUpdateCov}\;H\;\Gamma\;\widehat{C}) \le
\mathrm{tr}(\mathrm{fixedGainAnalysisCov}\;H\;\Gamma\;K\;\widehat{C})$. -/
theorem trace_kalmanMeasUpdateCov_le_fixedGainAnalysisCov (H : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} (K : Matrix ι κ ℝ) {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    (ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat).trace ≤
      (fixedGainAnalysisCov H Γ K CHat).trace := by
  have hsub := (posSemidef_fixedGainAnalysisCov_sub_kalmanMeasUpdateCov H K hC hΓ).trace_nonneg
  rw [Matrix.trace_sub] at hsub; linarith
/-- Unique attainment of minimum trace: when $\widehat{C} \succeq 0$ and $\Gamma \succ 0$,
$\mathrm{tr}(\mathrm{fixedGainAnalysisCov}\;H\;\Gamma\;K\;\widehat{C}) =
\mathrm{tr}(\mathrm{kalmanMeasUpdateCov}\;H\;\Gamma\;\widehat{C})$ if and only if
$K = \mathrm{kalmanFilterGain}\;H\;\Gamma\;\widehat{C}$. -/
theorem trace_fixedGainAnalysisCov_eq_iff (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (K : Matrix ι κ ℝ) {CHat : Matrix ι ι ℝ} (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    (fixedGainAnalysisCov H Γ K CHat).trace =
        (ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat).trace ↔
      K = ProbabilityTheory.kalmanFilterGain H Γ CHat := by
  refine ⟨fun htr ↦ ?_, fun hK ↦ by rw [hK, fixedGainAnalysisCov_kalmanFilterGain H hC hΓ]⟩
  set Δ := K - ProbabilityTheory.kalmanFilterGain H Γ CHat
  set S := ProbabilityTheory.kalmanInnovCov H Γ CHat
  have hS : S.PosDef := ProbabilityTheory.posDef_kalmanInnovCov H hC hΓ
  rw [fixedGainAnalysisCov_eq_kalmanMeasUpdateCov_add_quad H K hC hΓ, Matrix.trace_add] at htr
  have hsum : ∑ i : ι, star (Δ i) ⬝ᵥ (S *ᵥ Δ i) = 0 := by
    have htr0 : (Δ * S * Δᵀ).trace = 0 := by linarith
    rw [← htr0, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ (diag_mul_mul_transpose_eq_dotProduct_mulVec Δ S i).symm
  have hrow : ∀ i : ι, Δ i = 0 := fun i ↦ by
    by_contra hne
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      hS.posSemidef.dotProduct_mulVec_nonneg (Δ j)).mp hsum i (Finset.mem_univ i)
    linarith [hS.dotProduct_mulVec_pos hne]
  exact sub_eq_zero.mp (Matrix.ext fun i j ↦ congr_fun (hrow i) j)
/-- Exact Kalman posterior Gaussian distribution
$\mathcal{N}(m_{j+1}(K^*), \mathcal{U}(H, \Gamma, \widehat{C}))$ on `EuclideanSpace ℝ ι`. -/
noncomputable def kalmanPosteriorGaussian (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (mHat : ι → ℝ) (CHat : Matrix ι ι ℝ) (y : κ → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian
    (toLp 2 (fixedGainAnalysisMean H (ProbabilityTheory.kalmanFilterGain H Γ CHat) mHat y))
    (ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat)
/-- Definitional unfolding of `kalmanPosteriorGaussian`. -/
lemma kalmanPosteriorGaussian_def (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (mHat : ι → ℝ) (CHat : Matrix ι ι ℝ) (y : κ → ℝ) :
    kalmanPosteriorGaussian H Γ mHat CHat y =
      ProbabilityTheory.multivariateGaussian
        (toLp 2 (fixedGainAnalysisMean H (ProbabilityTheory.kalmanFilterGain H Γ CHat) mHat y))
        (ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat) := by rfl
/-- `kalmanPosteriorGaussian` is a Borel probability measure on `EuclideanSpace ℝ ι`. -/
instance instIsProbabilityMeasureKalmanPosteriorGaussian (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (mHat : ι → ℝ) (CHat : Matrix ι ι ℝ) (y : κ → ℝ) :
    IsProbabilityMeasure (kalmanPosteriorGaussian H Γ mHat CHat y) := by
  rw [kalmanPosteriorGaussian_def]; infer_instance
/-- When $K = \mathrm{kalmanFilterGain}\;H\;\Gamma\;\widehat{C}$, `fixedGainPosteriorGaussian`
coincides with `kalmanPosteriorGaussian`. -/
theorem fixedGainPosteriorGaussian_kalmanFilterGain (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (mHat : ι → ℝ) {CHat : Matrix ι ι ℝ} (y : κ → ℝ) (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    fixedGainPosteriorGaussian H Γ (ProbabilityTheory.kalmanFilterGain H Γ CHat) mHat CHat y =
      kalmanPosteriorGaussian H Γ mHat CHat y := by
  rw [fixedGainPosteriorGaussian_def, kalmanPosteriorGaussian_def,
    fixedGainAnalysisCov_kalmanFilterGain H hC hΓ]
/-- **Variational Bayes optimality of the exact Kalman gain**: when $\widehat{C} \succeq 0$ and
$\Gamma \succ 0$, evaluating the fixed-gain Gaussian filter at the exact Kalman gain
$K^* = \mathrm{kalmanFilterGain}\;H\;\Gamma\;\widehat{C}$ achieves zero KL divergence against the
exact Kalman posterior. -/
theorem klDiv_fixedGain_kalman_eq_zero_at_kalmanFilterGain (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (mHat : ι → ℝ) {CHat : Matrix ι ι ℝ} (y : κ → ℝ) (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    InformationTheory.klDiv
        (fixedGainPosteriorGaussian H Γ
          (ProbabilityTheory.kalmanFilterGain H Γ CHat) mHat CHat y)
        (kalmanPosteriorGaussian H Γ mHat CHat y) = 0 := by
  rw [fixedGainPosteriorGaussian_kalmanFilterGain H mHat y hC hΓ, InformationTheory.klDiv_self]
/-- Finiteness of the Kullback–Leibler divergence between `fixedGainPosteriorGaussian` and
`kalmanPosteriorGaussian` for every gain $K$ whenever $\widehat{C} \succ 0$ and $\Gamma \succ 0$. -/
theorem klDiv_fixedGain_kalman_ne_top (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} (K : Matrix ι κ ℝ)
    (mHat : ι → ℝ) {CHat : Matrix ι ι ℝ} (y : κ → ℝ) (hC : CHat.PosDef) (hΓ : Γ.PosDef) :
    InformationTheory.klDiv
        (fixedGainPosteriorGaussian H Γ K mHat CHat y)
        (kalmanPosteriorGaussian H Γ mHat CHat y) ≠ ∞ := by
  rw [fixedGainPosteriorGaussian_def, kalmanPosteriorGaussian_def]
  exact InformationTheory.klDiv_multivariateGaussian_ne_top
    (posDef_fixedGainAnalysisCov_of_posDef H K hC hΓ)
    (ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef H hC hΓ)
/-- **Unique variational Bayes optimality of the exact Kalman gain**: when $\widehat{C} \succeq 0$
and $\Gamma \succ 0$, the Kullback–Leibler divergence from the fixed-gain Gaussian analysis
distribution to the exact Kalman posterior vanishes if and only if
$K = \mathrm{kalmanFilterGain}\;H\;\Gamma\;\widehat{C}$. -/
theorem klDiv_fixedGain_kalman_eq_zero_iff (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (K : Matrix ι κ ℝ) (mHat : ι → ℝ) {CHat : Matrix ι ι ℝ} (y : κ → ℝ)
    (hC : CHat.PosSemidef) (hΓ : Γ.PosDef) :
    InformationTheory.klDiv
        (fixedGainPosteriorGaussian H Γ K mHat CHat y)
        (kalmanPosteriorGaussian H Γ mHat CHat y) = 0 ↔
      K = ProbabilityTheory.kalmanFilterGain H Γ CHat := by
  refine ⟨fun hkl ↦ ?_, fun hK ↦ by
    rw [hK]; exact klDiv_fixedGain_kalman_eq_zero_at_kalmanFilterGain H mHat y hC hΓ⟩
  have hEq := congrArg TauCeti.covMatrix (InformationTheory.klDiv_eq_zero_iff.mp hkl)
  rw [fixedGainPosteriorGaussian_def, kalmanPosteriorGaussian_def,
    TauCeti.Probability.covMatrix_multivariateGaussian _
      (posSemidef_fixedGainAnalysisCov H K hC hΓ.posSemidef),
    TauCeti.Probability.covMatrix_multivariateGaussian _
      (ProbabilityTheory.posSemidef_kalmanMeasUpdateCov H hC hΓ)] at hEq
  exact (trace_fixedGainAnalysisCov_eq_iff H K hC hΓ).mp (congrArg Matrix.trace hEq)
/-- Steady-state Kalman filter equations for $(\widehat{C}_{\mathrm{steady}},
K_{\mathrm{steady}}, C_{\mathrm{steady}})$:
1. $\widehat{C}_{\mathrm{steady}} =
   A (I - K_{\mathrm{steady}} H)\widehat{C}_{\mathrm{steady}} A^\top + \Sigma$,
2. $K_{\mathrm{steady}} =
   \widehat{C}_{\mathrm{steady}} H^\top (H \widehat{C}_{\mathrm{steady}} H^\top + \Gamma)^{-1}$,
3. $C_{\mathrm{steady}} = (I - K_{\mathrm{steady}} H)\widehat{C}_{\mathrm{steady}}$. -/
def IsSteadyStateKalman (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (CHat_ss : Matrix ι ι ℝ) (K_ss : Matrix ι κ ℝ)
    (C_ss : Matrix ι ι ℝ) : Prop :=
  CHat_ss = A * (1 - K_ss * H) * CHat_ss * Aᵀ + Q ∧
    K_ss = CHat_ss * Hᵀ * (H * CHat_ss * Hᵀ + Γ)⁻¹ ∧
    C_ss = (1 - K_ss * H) * CHat_ss
/-- Definitional unfolding of `IsSteadyStateKalman`. -/
lemma isSteadyStateKalman_def (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (CHat_ss : Matrix ι ι ℝ) (K_ss : Matrix ι κ ℝ) (C_ss : Matrix ι ι ℝ) :
    IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss =
      (CHat_ss = A * (1 - K_ss * H) * CHat_ss * Aᵀ + Q ∧
        K_ss = CHat_ss * Hᵀ * (H * CHat_ss * Hᵀ + Γ)⁻¹ ∧
        C_ss = (1 - K_ss * H) * CHat_ss) := by rfl
/-- Characterization of `IsSteadyStateKalman`. -/
@[simp, grind =] lemma isSteadyStateKalman_iff (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (CHat_ss : Matrix ι ι ℝ) (K_ss : Matrix ι κ ℝ)
    (C_ss : Matrix ι ι ℝ) :
    IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss ↔
      CHat_ss = A * (1 - K_ss * H) * CHat_ss * Aᵀ + Q ∧
        K_ss = CHat_ss * Hᵀ * (H * CHat_ss * Hᵀ + Γ)⁻¹ ∧
        C_ss = (1 - K_ss * H) * CHat_ss := Iff.rfl

section SteadyState
variable {A : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {Q : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ}
variable {CHat_ss : Matrix ι ι ℝ} {K_ss : Matrix ι κ ℝ} {C_ss : Matrix ι ι ℝ}
/-- Under `IsSteadyStateKalman`, $K_{\mathrm{steady}}$ equals `kalmanFilterGain H Γ CHat_ss`. -/
lemma IsSteadyStateKalman.gain_eq_kalmanFilterGain
    (hSS : IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss) :
    K_ss = ProbabilityTheory.kalmanFilterGain H Γ CHat_ss := hSS.2.1
/-- Under `IsSteadyStateKalman`, $C_{\mathrm{steady}}$ equals `kalmanMeasUpdateCov H Γ CHat_ss`. -/
lemma IsSteadyStateKalman.cov_eq_kalmanMeasUpdateCov
    (hSS : IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss) :
    C_ss = ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat_ss := by
  rw [hSS.2.2, hSS.gain_eq_kalmanFilterGain, ProbabilityTheory.kalmanMeasUpdateCov_def]
/-- Under `IsSteadyStateKalman`,
$\widehat{C}_{\mathrm{steady}} = \mathrm{fixedGainForecastCov}\;A\;Q\;C_{\mathrm{steady}}$. -/
lemma IsSteadyStateKalman.forecastCov_eq (hSS : IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss) :
    fixedGainForecastCov A Q C_ss = CHat_ss := by
  rw [fixedGainForecastCov_def, hSS.2.2, ← Matrix.mul_assoc A (1 - K_ss * H) CHat_ss]
  exact hSS.1.symm
/-- Under `IsSteadyStateKalman` with $\widehat{C}_{\mathrm{steady}} \succeq 0$ and
$\Gamma \succ 0$, `fixedGainAnalysisCov H Γ K_ss CHat_ss = C_ss`. -/
theorem IsSteadyStateKalman.analysisCov_eq (hSS : IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss)
    (hCHat : CHat_ss.PosSemidef) (hΓ : Γ.PosDef) :
    fixedGainAnalysisCov H Γ K_ss CHat_ss = C_ss := by
  rw [hSS.gain_eq_kalmanFilterGain, fixedGainAnalysisCov_kalmanFilterGain H hCHat hΓ,
    hSS.cov_eq_kalmanMeasUpdateCov]
/-- **Steady-state invariance of the fixed-gain covariance recursion**: when initialized at
$C_0 = C_{\mathrm{steady}}$ with constant gain $K = K_{\mathrm{steady}}$, `fixedGainCovSeq` and
`fixedGainForecastCovSeq` remain constant at $(C_{\mathrm{steady}}, \widehat{C}_{\mathrm{steady}})$
for all $j \in \mathbb{N}$. -/
theorem fixedGainCovSeq_eq_steady_of_isSteadyStateKalman
    (hSS : IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss)
    (hCHat : CHat_ss.PosSemidef) (hΓ : Γ.PosDef) (j : ℕ) :
    fixedGainCovSeq A H Q Γ K_ss C_ss j = C_ss ∧
      fixedGainForecastCovSeq A H Q Γ K_ss C_ss j = CHat_ss := by
  have hC : ∀ n : ℕ, fixedGainCovSeq A H Q Γ K_ss C_ss n = C_ss := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [fixedGainCovSeq_succ, ih, hSS.forecastCov_eq, hSS.analysisCov_eq hCHat hΓ]
  exact ⟨hC j, by rw [fixedGainForecastCovSeq_apply, hC j, hSS.forecastCov_eq]⟩
/-- **Steady-state invariance of the exact time-varying Kalman covariance and gain sequences**:
when initialized at $P_0 = C_{\mathrm{steady}}$, `filteredCov`, `predictedCov`, and `seqKalmanGain`
remain constant at $(C_{\mathrm{steady}}, \widehat{C}_{\mathrm{steady}}, K_{\mathrm{steady}})$
for all $j \in \mathbb{N}$. -/
theorem kalmanCov_eq_steady_of_isSteadyStateKalman
    (hSS : IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss) (j : ℕ) :
    ProbabilityTheory.filteredCov C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
        (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) j = C_ss ∧
      ProbabilityTheory.predictedCov C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
        (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) j = CHat_ss ∧
      ProbabilityTheory.seqKalmanGain C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
        (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) j = K_ss := by
  have hFilt : ∀ n : ℕ, ProbabilityTheory.filteredCov C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
      (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) n = C_ss := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ProbabilityTheory.filteredCov_succ, ProbabilityTheory.predictedCov_apply, ih,
        ← fixedGainForecastCov_eq_kalmanTimeUpdateCov, hSS.forecastCov_eq,
        ← hSS.cov_eq_kalmanMeasUpdateCov]
  have hPred : ProbabilityTheory.predictedCov C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
      (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) j = CHat_ss := by
    rw [ProbabilityTheory.predictedCov_apply, hFilt j,
      ← fixedGainForecastCov_eq_kalmanTimeUpdateCov, hSS.forecastCov_eq]
  refine ⟨hFilt j, hPred, ?_⟩
  change ProbabilityTheory.kalmanFilterGain H Γ _ = K_ss
  rw [hPred, ← hSS.gain_eq_kalmanFilterGain]
/-- **Coincidence of the steady-state fixed-gain filter mean with the exact Kalman filter mean**:
under `IsSteadyStateKalman`, `fixedGainMeanSeq A H K_ss m₀ y` coincides at every step $j \in
\mathbb{N}$ with `ProbabilityTheory.filteredState` initialized at $(m_0, C_{\mathrm{steady}})$. -/
theorem fixedGainMeanSeq_eq_kalman_of_isSteadyStateKalman
    (hSS : IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss)
    (m₀ : ι → ℝ) (y : ℕ → κ → ℝ) (j : ℕ) :
    fixedGainMeanSeq A H K_ss m₀ y j =
      ProbabilityTheory.filteredState m₀ C_ss (fun _ ↦ A)
        (fun _ ↦ (0 : Matrix ι ι ℝ)) (fun _ ↦ (0 : ι → ℝ))
        (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hK := (kalmanCov_eq_steady_of_isSteadyStateKalman hSS j).2.2
    rw [fixedGainMeanSeq_succ, ProbabilityTheory.filteredState_succ,
      ProbabilityTheory.seqInnovation_apply, ProbabilityTheory.predictedState_apply,
      zero_mulVec, add_zero, hK, ← ih, fixedGainAnalysisMean_def, fixedGainForecastMean_def]
end SteadyState

/-- **Non-degenerate intended-domain witness for `IsSteadyStateKalman`**: on any nonempty finite
index type `ι`, the stable linear-Gaussian system with $A = \frac{1}{2} I \neq 0$, $H = I$,
$\Sigma = \frac{7}{8} I \succ 0$, and $\Gamma = I \succ 0$ admits the strictly positive-definite
steady-state solution $\widehat{C}_{\mathrm{steady}} = I \succ 0$,
$K_{\mathrm{steady}} = \frac{1}{2} I \neq 0$, and $C_{\mathrm{steady}} = \frac{1}{2} I \succ 0$. -/
theorem exists_isSteadyStateKalman_posDef_witness [Nonempty ι] :
    ∃ (A H Q Γ CHat_ss K_ss C_ss : Matrix ι ι ℝ),
      A ≠ 0 ∧ K_ss ≠ 0 ∧
      Q.PosDef ∧ Γ.PosDef ∧ CHat_ss.PosDef ∧ C_ss.PosDef ∧
      IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hHalfNe : ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h i₀) i₀; simp at h0
  have hInv2 : ((1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ))⁻¹ = (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]; norm_num)
  refine ⟨(1 / 2 : ℝ) • 1, 1, (7 / 8 : ℝ) • 1, 1, 1, (1 / 2 : ℝ) • 1, (1 / 2 : ℝ) • 1,
    hHalfNe, hHalfNe, Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one, Matrix.PosDef.one,
    Matrix.PosDef.one.smul (by norm_num), ?_, ?_, ?_⟩
  · ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]; norm_num
  · simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, hInv2]
  · ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
end KalmanOptimalityAndSteadyState

end Papers.arxiv_2406_18066
