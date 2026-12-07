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

/-!
# Variational Optimality, Error Propagation, and Iterative Equivalence of Multi-Model DA

Variational completion-of-squares optimality, model-space error propagation, iterative MM-DA
equivalence, sequential permutation invariance, and the  counterexample for
`arXiv:2202.02272v1` (`mmda_arxiv_final.tex`, Sections 1.2.1–1.2.2).

Singular-covariance gain equations, singular PSD order-independence, Woodbury equivalence,
diagonal weights, infinite-observation-noise limits, asymptotic non-vanishing weights, and
two-model synchronization continue in `Papers.arxiv_2202_02272.ComputationAndSync`.

## Main declarations

* Variational and direct MM-DA:
  `multiModelObjective_completion_of_squares`, `mmAnalysisState_le_multiModelObjective`,
  `multiModelObjective_eq_min_iff`, `vecCov_mmModelAnalysisError_eq_mmModelAnalysisCov`,
  `vecCov_linearForecastError_eq_forecastCovProp`,
  `vecCov_twoStep_mmForecastError_eq_forecastCovProp`.
* Iterative MM-DA:
  `mmIterativeForecast_eq_mmForecastOnly`, `mmIterativeAnalysis_eq_mmAnalysis`,
  `mmSequentialAssimilate_eq_of_perm`, `daAssimilateObs_daFoldModels_eq_mmIterativeAnalysis`,
  `exists_literal_obs_assim1_counterexample`.

## Formalization Notes

*  (`mmda_arxiv_final.tex:242`): omits the transpose on the first
  $\mathbf{H}$ factor. `exists_literal_obs_assim1_counterexample` exhibits a counterexample on
  `Fin 2`, while `kalmanPseudoGain` repairs it using $\mathbf{H}^\top$.
-/

public section

namespace Papers.arxiv_2202_02272

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

private lemma inv_eq_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A * B = 1) : A⁻¹ = B := by
  have hdet : IsUnit A.det :=
    IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, h, Matrix.det_one])
  calc A⁻¹ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    _ = B := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-! ### Variational formulation, direct solution, and linear error propagation -/

section VariationalAndDirect

/-- Nonnegativity of `weightedQuadForm A v` for any positive-semidefinite matrix `A`. -/
theorem weightedQuadForm_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (v : ι → ℝ) : 0 ≤ weightedQuadForm A v := by
  rw [weightedQuadForm_apply]; simpa using hA.dotProduct_mulVec_nonneg v

/-- For a positive-definite matrix `A`, `weightedQuadForm A v = 0` holds iff `v = 0`. -/
theorem weightedQuadForm_eq_zero_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (v : ι → ℝ) : weightedQuadForm A v = 0 ↔ v = 0 := by
  rw [weightedQuadForm_apply]
  refine ⟨fun hv ↦ by_contra fun hne ↦ ?_, fun hv ↦ by simp [hv]⟩
  linarith [show 0 < v ⬝ᵥ (A *ᵥ v) by simpa using hA.dotProduct_mulVec_pos hne]

private lemma posDef_transpose_mul_mul_of_injective {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} (hA : A.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * A * B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hA.posSemidef.conjTranspose_mul_mul_same B).isHermitian fun x hx ↦ ?_
  have hdot : star x ⬝ᵥ ((Bᵀ * A * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hdot]; exact hA.dotProduct_mulVec_pos fun h0 ↦ hx (hB (by simpa using h0))

section MultiModelPosDef
variable {μ nx ny : Type*} {nm : μ → Type*} [Fintype μ] [Fintype nx]
  [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] (G : ∀ m, Matrix (nm m) nx ℝ)

/-- Positive definiteness of `mmForecastPrecision G Pf` when `G m_r` is injective on vectors. -/
theorem posDef_mmForecastPrecision_of_injective {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    (hPf : ∀ m, (Pf m).PosDef) (m_r : μ) (hG : Function.Injective (G m_r).mulVec) :
    (mmForecastPrecision G Pf).PosDef := by
  classical
  rw [mmForecastPrecision_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m_r)]
  exact (posDef_transpose_mul_mul_of_injective (hPf m_r).inv hG).add_posSemidef
    (Matrix.posSemidef_sum _ fun m _ ↦ (hPf m).inv.posSemidef.conjTranspose_mul_mul_same (G m))

/-- Positive definiteness of `mmForecastOnlyCov G Pf` when `G m_r` is injective on vectors. -/
theorem posDef_mmForecastOnlyCov_of_injective [DecidableEq nx] {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    (hPf : ∀ m, (Pf m).PosDef) (m_r : μ) (hG : Function.Injective (G m_r).mulVec) :
    (mmForecastOnlyCov G Pf).PosDef :=
  mmForecastOnlyCov_def G Pf ▸ (posDef_mmForecastPrecision_of_injective G hPf m_r hG).inv

omit [Fintype nx] in
/-- Positive definiteness of `mmAnalysisPrecision G Pf R H` from `mmForecastPrecision` and `R`. -/
theorem posDef_mmAnalysisPrecision_of_posDef [Finite nx] [Fintype ny] [DecidableEq ny]
    (Pf : ∀ m, Matrix (nm m) (nm m) ℝ) {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ)
    (hFcst : (mmForecastPrecision G Pf).PosDef) (hR : R.PosDef) :
    (mmAnalysisPrecision G Pf R H).PosDef :=
  mmAnalysisPrecision_def G Pf R H ▸
    hFcst.add_posSemidef (hR.inv.posSemidef.conjTranspose_mul_mul_same H)

/-- Positive definiteness of `mmAnalysisPrecision G Pf R H` when `G m_r` is injective. -/
theorem posDef_mmAnalysisPrecision_of_injective [Fintype ny] [DecidableEq ny]
    {Pf : ∀ m, Matrix (nm m) (nm m) ℝ} {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ)
    (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef) (m_r : μ)
    (hG : Function.Injective (G m_r).mulVec) : (mmAnalysisPrecision G Pf R H).PosDef :=
  posDef_mmAnalysisPrecision_of_posDef G Pf H
    (posDef_mmForecastPrecision_of_injective G hPf m_r hG) hR

/-- Positive definiteness of `mmAnalysisCov G Pf R H` when `G m_r` is injective. -/
theorem posDef_mmAnalysisCov_of_injective [DecidableEq nx] [Fintype ny] [DecidableEq ny]
    {Pf : ∀ m, Matrix (nm m) (nm m) ℝ} {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ)
    (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef) (m_r : μ)
    (hG : Function.Injective (G m_r).mulVec) : (mmAnalysisCov G Pf R H).PosDef :=
  mmAnalysisCov_def G Pf R H ▸ (posDef_mmAnalysisPrecision_of_injective G H hPf hR m_r hG).inv
end MultiModelPosDef

/-- Positive definiteness of `mmForecastPrecision` and `mmForecastOnlyCov` when `G m_r = 1`. -/
theorem posDef_mmForecastPrecision_of_eq_one {μ nx : Type*} [Fintype μ] [Fintype nx]
    [DecidableEq nx] (G : μ → Matrix nx nx ℝ) {Pf : μ → Matrix nx nx ℝ}
    (hPf : ∀ m, (Pf m).PosDef) (m_r : μ) (hG : G m_r = 1) :
    (mmForecastPrecision G Pf).PosDef ∧ (mmForecastOnlyCov G Pf).PosDef := by
  have hinj : Function.Injective (G m_r).mulVec := by rw [hG]; intro u v h; simpa using h
  exact ⟨posDef_mmForecastPrecision_of_injective G hPf m_r hinj,
    posDef_mmForecastOnlyCov_of_injective G hPf m_r hinj⟩

/-- Positive definiteness of `mmAnalysisPrecision` and `mmAnalysisCov` when `G m_r = 1`. -/
theorem posDef_mmAnalysis_of_eq_one {μ nx ny : Type*} [Fintype μ] [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (G : μ → Matrix nx nx ℝ) {Pf : μ → Matrix nx nx ℝ}
    {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ) (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef)
    (m_r : μ) (hG : G m_r = 1) :
    (mmAnalysisPrecision G Pf R H).PosDef ∧ (mmAnalysisCov G Pf R H).PosDef := by
  have hinj : Function.Injective (G m_r).mulVec := by rw [hG]; intro u v h; simpa using h
  exact ⟨posDef_mmAnalysisPrecision_of_injective G H hPf hR m_r hinj,
    posDef_mmAnalysisCov_of_injective G H hPf hR m_r hinj⟩

private lemma weightedQuadForm_affine_expand {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) (xa d : n → ℝ) (z : m → ℝ) :
    weightedQuadForm A (B *ᵥ (xa + d) - z) = weightedQuadForm A (B *ᵥ xa - z) +
      2 * (d ⬝ᵥ ((Bᵀ * A * B) *ᵥ xa - (Bᵀ * A) *ᵥ z)) + d ⬝ᵥ ((Bᵀ * A * B) *ᵥ d) := by
  have hsplit : B *ᵥ (xa + d) - z = (B *ᵥ xa - z) + B *ᵥ d := by rw [Matrix.mulVec_add]; abel
  have hsymm : ∀ u v : m → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have hB : ∀ w : m → ℝ, (B *ᵥ d) ⬝ᵥ w = d ⬝ᵥ (Bᵀ *ᵥ w) := fun w ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hsplit, weightedQuadForm_apply, weightedQuadForm_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct, add_dotProduct, hsymm (B *ᵥ xa - z) (B *ᵥ d), hB (A *ᵥ (B *ᵥ xa - z)),
    hB (A *ᵥ (B *ᵥ d))]
  have hlin : Bᵀ *ᵥ (A *ᵥ (B *ᵥ xa - z)) = (Bᵀ * A * B) *ᵥ xa - (Bᵀ * A) *ᵥ z := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hlin, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]; ring

section VariationalOptimality
variable {μ nx ny : Type*} {nm : μ → Type*} [Fintype μ] [Fintype nx] [DecidableEq nx]
  [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
  (G : ∀ m, Matrix (nm m) nx ℝ)

/-- Normal equation satisfied by `mmAnalysisState` under positive-definite precision. -/
theorem mmAnalysisPrecision_mulVec_mmAnalysisState (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ)
    (hPrec : (mmAnalysisPrecision G Pf R H).PosDef) :
    mmAnalysisPrecision G Pf R H *ᵥ mmAnalysisState G Pf R H xf y =
      mmAnalysisInfoVec G Pf R H xf y := by
  rw [mmAnalysisState_def, mmAnalysisCov_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((mmAnalysisPrecision G Pf R H).isUnit_iff_isUnit_det.mp
      hPrec.isUnit), Matrix.one_mulVec]

/-- Exact quadratic completion of squares for `multiModelObjective` around `mmAnalysisState`. -/
theorem multiModelObjective_completion_of_squares {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ) (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef)
    (hPrec : (mmAnalysisPrecision G Pf R H).PosDef) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ)
    (x : nx → ℝ) :
    multiModelObjective G Pf R H xf y x =
      multiModelObjective G Pf R H xf y (mmAnalysisState G Pf R H xf y) +
        weightedQuadForm (mmAnalysisPrecision G Pf R H) (x - mmAnalysisState G Pf R H xf y) := by
  set xa := mmAnalysisState G Pf R H xf y; set d := x - xa
  have hx : x = xa + d := (add_sub_cancel xa x).symm
  have hm : ∀ m, weightedQuadForm (Pf m)⁻¹ (G m *ᵥ x - xf m) =
      weightedQuadForm (Pf m)⁻¹ (G m *ᵥ xa - xf m) +
        2 * (d ⬝ᵥ (((G m)ᵀ * (Pf m)⁻¹ * G m) *ᵥ xa - ((G m)ᵀ * (Pf m)⁻¹) *ᵥ xf m)) +
        d ⬝ᵥ (((G m)ᵀ * (Pf m)⁻¹ * G m) *ᵥ d) := fun m ↦ by
    rw [hx]; exact weightedQuadForm_affine_expand (hPf m).inv.isHermitian.isSymm (G m) xa d (xf m)
  have hy := hx ▸ weightedQuadForm_affine_expand hR.inv.isHermitian.isSymm H xa d y
  have hn := sub_eq_zero.mpr (mmAnalysisPrecision_mulVec_mmAnalysisState G Pf R H xf y hPrec)
  rw [mmAnalysisPrecision_def, Matrix.add_mulVec, mmAnalysisInfoVec_def] at hn
  have hcross : (∑ m, 2 * (d ⬝ᵥ (((G m)ᵀ * (Pf m)⁻¹ * G m) *ᵥ xa - ((G m)ᵀ * (Pf m)⁻¹) *ᵥ xf m))) +
      2 * (d ⬝ᵥ ((Hᵀ * R⁻¹ * H) *ᵥ xa - (Hᵀ * R⁻¹) *ᵥ y)) = 0 := by
    rw [← Finset.mul_sum, ← mul_add, ← dotProduct_sum, ← dotProduct_add, Finset.sum_sub_distrib,
      ← Matrix.sum_mulVec, ← mmForecastPrecision_def, ← mmForecastInfoVec_def,
      show (mmForecastPrecision G Pf *ᵥ xa - mmForecastInfoVec G Pf xf) +
        ((Hᵀ * R⁻¹ * H) *ᵥ xa - (Hᵀ * R⁻¹) *ᵥ y) = 0 by simpa only [← hn] using by abel,
      dotProduct_zero, mul_zero]
  have hquad : (∑ m, d ⬝ᵥ (((G m)ᵀ * (Pf m)⁻¹ * G m) *ᵥ d)) + d ⬝ᵥ ((Hᵀ * R⁻¹ * H) *ᵥ d) =
      weightedQuadForm (mmAnalysisPrecision G Pf R H) d := by
    rw [← dotProduct_sum, ← dotProduct_add, ← Matrix.sum_mulVec, ← mmForecastPrecision_def,
      ← Matrix.add_mulVec, ← mmAnalysisPrecision_def, weightedQuadForm_apply]
  rw [multiModelObjective_apply, multiModelObjective_apply, Finset.sum_congr rfl fun m _ ↦ hm m,
    hy, Finset.sum_add_distrib, Finset.sum_add_distrib]; linarith

/-- Global optimality of `mmAnalysisState` for `multiModelObjective`. -/
theorem mmAnalysisState_le_multiModelObjective {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ) (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef)
    (hPrec : (mmAnalysisPrecision G Pf R H).PosDef) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ)
    (x : nx → ℝ) :
    multiModelObjective G Pf R H xf y (mmAnalysisState G Pf R H xf y) ≤
      multiModelObjective G Pf R H xf y x := by
  rw [multiModelObjective_completion_of_squares G H hPf hR hPrec xf y x]
  linarith [weightedQuadForm_nonneg hPrec.posSemidef (x - mmAnalysisState G Pf R H xf y)]

/-- Equality at the minimum of `multiModelObjective` holds if and only if `x = mmAnalysisState`. -/
theorem multiModelObjective_eq_min_iff {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ) (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef)
    (hPrec : (mmAnalysisPrecision G Pf R H).PosDef) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ)
    (x : nx → ℝ) :
    multiModelObjective G Pf R H xf y x =
      multiModelObjective G Pf R H xf y (mmAnalysisState G Pf R H xf y) ↔
        x = mmAnalysisState G Pf R H xf y := by
  rw [multiModelObjective_completion_of_squares G H hPf hR hPrec xf y x, add_eq_left,
    weightedQuadForm_eq_zero_iff hPrec, sub_eq_zero]
end VariationalOptimality

section SingleModelReduction
variable {μ nx ny : Type*} [Fintype μ] [Unique μ] [Fintype nx] [DecidableEq nx]
  [Fintype ny] [DecidableEq ny] (G : μ → Matrix nx nx ℝ)

/-- Single-model reduction of `multiModelObjective` to `singleModelObjective`. -/
theorem multiModelObjective_unique (Pf : μ → Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (H : Matrix ny nx ℝ) (xf : μ → nx → ℝ) (y : ny → ℝ) (hG : G default = 1) (x : nx → ℝ) :
    multiModelObjective G Pf R H xf y x =
      singleModelObjective (Pf default) R H (xf default) y x := by
  rw [multiModelObjective_apply, singleModelObjective_apply, Finset.univ_unique,
    Finset.sum_singleton, hG, Matrix.one_mulVec]

/-- Single-model reduction of `mmAnalysisCov` to `kalmanMeasUpdateCov`. -/
theorem mmAnalysisCov_unique {Pf : μ → Matrix nx nx ℝ} {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ)
    (hG : G default = 1) (hPf : (Pf default).PosDef) (hR : R.PosDef) :
    mmAnalysisCov G Pf R H = kalmanMeasUpdateCov H R (Pf default) := by
  rw [mmAnalysisCov_def, mmAnalysisPrecision_def, mmForecastPrecision_def, Finset.univ_unique,
    Finset.sum_singleton, hG, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    kalmanMeasUpdateCov_eq_inv_precision H hPf hR]

/-- Single-model reduction of `mmAnalysisState` to the standard Kalman state update. -/
theorem mmAnalysisState_unique {Pf : μ → Matrix nx nx ℝ} {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ)
    (xf : μ → nx → ℝ) (y : ny → ℝ) (hG : G default = 1) (hPf : (Pf default).PosDef)
    (hR : R.PosDef) :
    mmAnalysisState G Pf R H xf y =
      xf default + kalmanFilterGain H R (Pf default) *ᵥ (y - H *ᵥ xf default) := by
  set P := Pf default; set Pa := kalmanMeasUpdateCov H R P
  have hPaPinv : Pa * P⁻¹ = 1 - kalmanFilterGain H R P * H := by
    dsimp only [Pa]
    rw [kalmanMeasUpdateCov_def, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hPf.isUnit), Matrix.mul_one]
  have hPaHT : Pa * (Hᵀ * R⁻¹) = kalmanFilterGain H R P := by
    dsimp only [Pa]; rw [← Matrix.mul_assoc, ← kalmanFilterGain_eq_mul_inv H hPf.posSemidef hR]
  rw [mmAnalysisState_def, mmAnalysisCov_unique G H hG hPf hR, mmAnalysisInfoVec_def,
    mmForecastInfoVec_def, Finset.univ_unique, Finset.sum_singleton, hG, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hPaPinv, Matrix.mulVec_mulVec,
    hPaHT, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
end SingleModelReduction

/-- Unique global minimization of `singleModelObjective` by the Kalman state update. -/
theorem singleModelObjective_eq_min_iff {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] {Pf : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    (H : Matrix ny nx ℝ) (hPf : Pf.PosDef) (hR : R.PosDef) (xf : nx → ℝ) (y : ny → ℝ)
    (x : nx → ℝ) :
    (∀ z, singleModelObjective Pf R H xf y
        (xf + kalmanFilterGain H R Pf *ᵥ (y - H *ᵥ xf)) ≤ singleModelObjective Pf R H xf y z) ∧
      (singleModelObjective Pf R H xf y x =
        singleModelObjective Pf R H xf y (xf + kalmanFilterGain H R Pf *ᵥ (y - H *ᵥ xf)) ↔
          x = xf + kalmanFilterGain H R Pf *ᵥ (y - H *ᵥ xf)) := by
  let G : Unit → Matrix nx nx ℝ := fun _ ↦ 1
  let PfU : Unit → Matrix nx nx ℝ := fun _ ↦ Pf
  let xfU : Unit → nx → ℝ := fun _ ↦ xf
  have hPfU : ∀ m : Unit, (PfU m).PosDef := fun _ ↦ hPf
  have hPrec := (posDef_mmAnalysis_of_eq_one G H hPfU hR () rfl).1
  have hobj : ∀ z : nx → ℝ,
      singleModelObjective Pf R H xf y z = multiModelObjective G PfU R H xfU y z :=
    fun z ↦ (multiModelObjective_unique G PfU R H xfU y rfl z).symm
  simp_rw [hobj]
  rw [← mmAnalysisState_unique (Pf := PfU) G H xfU y rfl hPf hR]
  exact ⟨mmAnalysisState_le_multiModelObjective G H hPfU hR hPrec xfU y,
    multiModelObjective_eq_min_iff G H hPfU hR hPrec xfU y x⟩

/-- Positive-semidefinite preservation of `mmModelAnalysisCov G Pa m`. -/
theorem posSemidef_mmModelAnalysisCov {μ nx : Type*} {nm : μ → Type*}
    [Fintype nx] [∀ m, Finite (nm m)] (G : ∀ m, Matrix (nm m) nx ℝ)
    {Pa : Matrix nx nx ℝ} (hPa : Pa.PosSemidef) (m : μ) :
    (mmModelAnalysisCov G Pa m).PosSemidef :=
  mmModelAnalysisCov_def G Pa m ▸ hPa.mul_mul_conjTranspose_same (G m)

/-- Positive-semidefinite preservation of `predictabilityCov M Pa`. -/
theorem posSemidef_predictabilityCov {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {Pa : Matrix ι ι ℝ} (hPa : Pa.PosSemidef) : (predictabilityCov M Pa).PosSemidef :=
  predictabilityCov_def M Pa ▸ hPa.mul_mul_conjTranspose_same M

/-- Positive-semidefinite preservation of `forecastCovProp M Pa Q`. -/
theorem posSemidef_forecastCovProp {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {Pa Q : Matrix ι ι ℝ} (hPa : Pa.PosSemidef) (hQ : Q.PosSemidef) :
    (forecastCovProp M Pa Q).PosSemidef :=
  forecastCovProp_def M Pa Q ▸ (posSemidef_predictabilityCov M hPa).add hQ

private lemma linearForecastError_eq {Ω μ nx : Type*} {nm : μ → Type*}
    [Fintype nx] [∀ m, Fintype (nm m)] (G : ∀ m, Matrix (nm m) nx ℝ) (m : μ)
    (M : Matrix (nm m) (nm m) ℝ) (x_t x_t_next : Ω → nx → ℝ) (xa_m η : Ω → nm m → ℝ)
    (hevol : ∀ ω, G m *ᵥ x_t_next ω = M *ᵥ (G m *ᵥ x_t ω) + η ω) :
    (fun ω ↦ G m *ᵥ x_t_next ω - linearForecastState M (xa_m ω)) =
      fun ω ↦ M *ᵥ (G m *ᵥ x_t ω - xa_m ω) + η ω := by
  ext ω i
  simp only [hevol ω, linearForecastState_def, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring

section LinearErrorPropagation
variable {Ω μ nx : Type*} {nm : μ → Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype nx] (G : ∀ m, Matrix (nm m) nx ℝ) (m : μ)

/-- Zero-mean preservation under model-space projection `mmModelAnalysisState`.
-/
theorem vecMean_mmModelAnalysisError_eq_zero (x_t xa : Ω → nx → ℝ)
    (herr_int : ∀ i, Integrable (fun ω ↦ (x_t ω - xa ω) i) P)
    (herr_mean : vecMean P (fun ω ↦ x_t ω - xa ω) = 0) :
    vecMean P (fun ω ↦ G m *ᵥ x_t ω - mmModelAnalysisState G (xa ω) m) = 0 := by
  have hEq : (fun ω ↦ G m *ᵥ x_t ω - mmModelAnalysisState G (xa ω) m) =
      fun ω ↦ G m *ᵥ (x_t ω - xa ω) := funext fun ω ↦ by
    rw [mmModelAnalysisState_def, Matrix.mulVec_sub]
  rw [hEq, vecMean_mulVec (G m) herr_int, herr_mean, Matrix.mulVec_zero]

/-- Exact model-space analysis covariance propagation `vecCov = mmModelAnalysisCov G Pa m`. -/
theorem vecCov_mmModelAnalysisError_eq_mmModelAnalysisCov [IsFiniteMeasure P] (x_t xa : Ω → nx → ℝ)
    (Pa : Matrix nx nx ℝ) (herr_L2 : ∀ i, MemLp (fun ω ↦ (x_t ω - xa ω) i) 2 P)
    (herr_cov : vecCov P (fun ω ↦ x_t ω - xa ω) = Pa) :
    vecCov P (fun ω ↦ G m *ᵥ x_t ω - mmModelAnalysisState G (xa ω) m) =
      mmModelAnalysisCov G Pa m := by
  have hEq : (fun ω ↦ G m *ᵥ x_t ω - mmModelAnalysisState G (xa ω) m) =
      fun ω ↦ G m *ᵥ (x_t ω - xa ω) := funext fun ω ↦ by
    rw [mmModelAnalysisState_def, Matrix.mulVec_sub]
  rw [hEq, vecCov_mulVec (G m) herr_L2, herr_cov, mmModelAnalysisCov_def]

section ForecastError
variable [∀ m, Fintype (nm m)] (M : Matrix (nm m) (nm m) ℝ)
  (x_t x_t_next : Ω → nx → ℝ) (xa_m η : Ω → nm m → ℝ)

/-- Zero-mean preservation of forecast error under linear model state evolution. -/
theorem vecMean_linearForecastError_eq_zero
    (hevol : ∀ ω, G m *ᵥ x_t_next ω = M *ᵥ (G m *ᵥ x_t ω) + η ω)
    (herr_int : ∀ i, Integrable (fun ω ↦ (G m *ᵥ x_t ω - xa_m ω) i) P)
    (hη_int : ∀ i, Integrable (fun ω ↦ η ω i) P)
    (herr_mean : vecMean P (fun ω ↦ G m *ᵥ x_t ω - xa_m ω) = 0) (hη_mean : vecMean P η = 0) :
    vecMean P (fun ω ↦ G m *ᵥ x_t_next ω - linearForecastState M (xa_m ω)) = 0 := by
  have hM_int : ∀ i, Integrable (fun ω ↦ (M *ᵥ (G m *ᵥ x_t ω - xa_m ω)) i) P := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (herr_int j).const_mul (M i j)
  rw [linearForecastError_eq G m M x_t x_t_next xa_m η hevol, vecMean_add hM_int hη_int,
    vecMean_mulVec M herr_int, herr_mean, hη_mean, Matrix.mulVec_zero, add_zero]

/-- Exact forecast error covariance propagation `vecCov = forecastCovProp M Pa_m Q_m`. -/
theorem vecCov_linearForecastError_eq_forecastCovProp [IsFiniteMeasure P]
    (Pa_m Q_m : Matrix (nm m) (nm m) ℝ)
    (hevol : ∀ ω, G m *ᵥ x_t_next ω = M *ᵥ (G m *ᵥ x_t ω) + η ω)
    (herr_L2 : ∀ i, MemLp (fun ω ↦ (G m *ᵥ x_t ω - xa_m ω) i) 2 P)
    (hη_L2 : ∀ i, MemLp (fun ω ↦ η ω i) 2 P)
    (herr_cov : vecCov P (fun ω ↦ G m *ᵥ x_t ω - xa_m ω) = Pa_m) (hη_cov : vecCov P η = Q_m)
    (huncorr : IsVecUncorrelated P (fun ω ↦ G m *ᵥ x_t ω - xa_m ω) η) :
    vecCov P (fun ω ↦ G m *ᵥ x_t_next ω - linearForecastState M (xa_m ω)) =
      forecastCovProp M Pa_m Q_m := by
  rw [linearForecastError_eq G m M x_t x_t_next xa_m η hevol,
    vecCov_add_of_isVecUncorrelated (memLp_mulVec M herr_L2) hη_L2
      (isVecUncorrelated_mulVec_left herr_L2 hη_L2 huncorr M),
    vecCov_mulVec M herr_L2, herr_cov, hη_cov, forecastCovProp_def, predictabilityCov_def]

/-- Two-step forecast-cycle propagation composing model-space projection (–
) with linear dynamics and additive model error. -/
theorem vecCov_twoStep_mmForecastError_eq_forecastCovProp [IsFiniteMeasure P]
    (xa : Ω → nx → ℝ) (Pa : Matrix nx nx ℝ) (Q_m : Matrix (nm m) (nm m) ℝ)
    (hevol : ∀ ω, G m *ᵥ x_t_next ω = M *ᵥ (G m *ᵥ x_t ω) + η ω)
    (herr_L2 : ∀ i, MemLp (fun ω ↦ (x_t ω - xa ω) i) 2 P)
    (hη_L2 : ∀ j, MemLp (fun ω ↦ η ω j) 2 P)
    (herr_cov : vecCov P (fun ω ↦ x_t ω - xa ω) = Pa) (hη_cov : vecCov P η = Q_m)
    (huncorr : IsVecUncorrelated P (fun ω ↦ x_t ω - xa ω) η) :
    vecCov P (fun ω ↦ G m *ᵥ x_t_next ω -
        linearForecastState M (mmModelAnalysisState G (xa ω) m)) =
      forecastCovProp M (mmModelAnalysisCov G Pa m) Q_m := by
  have hProjEq : ∀ ω, G m *ᵥ x_t ω - mmModelAnalysisState G (xa ω) m =
      G m *ᵥ (x_t ω - xa ω) := fun ω ↦ by
    rw [mmModelAnalysisState_def, Matrix.mulVec_sub]
  have hProjL2 : ∀ j, MemLp (fun ω ↦ (G m *ᵥ x_t ω - mmModelAnalysisState G (xa ω) m) j) 2 P :=
    fun j ↦ by simpa only [hProjEq] using memLp_mulVec (G m) herr_L2 j
  have hProjUncorr :
      IsVecUncorrelated P (fun ω ↦ G m *ᵥ x_t ω - mmModelAnalysisState G (xa ω) m) η := by
    simpa only [hProjEq] using isVecUncorrelated_mulVec_left herr_L2 hη_L2 huncorr (G m)
  exact vecCov_linearForecastError_eq_forecastCovProp G m M x_t x_t_next
    (fun ω ↦ mmModelAnalysisState G (xa ω) m) η (mmModelAnalysisCov G Pa m) Q_m hevol
    hProjL2 hη_L2
    (vecCov_mmModelAnalysisError_eq_mmModelAnalysisCov G m x_t xa Pa herr_L2 herr_cov)
    hη_cov hProjUncorr
end ForecastError
end LinearErrorPropagation
end VariationalAndDirect

/-! ### Iterative solution, direct equivalence, permutation invariance, and counterexample -/

section IterativeSolution

private lemma kalmanPseudoStep_eta {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (xf : nx → ℝ) (P : Matrix nx nx ℝ) (y : nz → ℝ)
    (R : Matrix nz nz ℝ) (H : Matrix nz nx ℝ) :
    kalmanPseudoStep xf P y R H = (kalmanPseudoState xf P y R H, kalmanPseudoCov P R H) :=
  Prod.ext (kalmanPseudoStep_fst _ _ _ _ _) (kalmanPseudoStep_snd _ _ _ _ _)

private lemma pair_eq_of_posDef_inv_and_info {nx : Type*} [Fintype nx] [DecidableEq nx]
    {x : nx → ℝ} {P Q : Matrix nx nx ℝ} {b : nx → ℝ}
    (hP : P.PosDef) (hinv : P⁻¹ = Q) (hinfo : P⁻¹ *ᵥ x = b) : (x, P) = (Q⁻¹ *ᵥ b, Q⁻¹) := by
  have hPQ : P = Q⁻¹ := by
    rw [← hinv, Matrix.nonsing_inv_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)]
  refine Prod.ext ?_ hPQ
  rw [← hPQ, ← hinfo, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit), Matrix.one_mulVec]

/-- Agreement of `kalmanPseudoGain` with `kalmanFilterGain` when `P.PosSemidef` and `R.PosDef`. -/
theorem kalmanPseudoGain_eq_kalmanFilterGain {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : kalmanPseudoGain H R P = kalmanFilterGain H R P := by
  rw [kalmanPseudoGain_def, kalmanFilterGain_def,
    Matrix.covariancePseudoInverse_of_posDef
      (kalmanInnovCov_def H R P ▸ posDef_kalmanInnovCov H hP hR)]

section SingleStepPosDef
variable {nx nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]
  (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}

/-- Agreement of `kalmanPseudoCov` with `kalmanMeasUpdateCov` when `P.PosSemidef`, `R.PosDef`. -/
theorem kalmanPseudoCov_eq_kalmanMeasUpdateCov (hP : P.PosSemidef) (hR : R.PosDef) :
    kalmanPseudoCov P R H = kalmanMeasUpdateCov H R P := by
  rw [kalmanPseudoCov_def, kalmanPseudoGain_eq_kalmanFilterGain H hP hR, kalmanMeasUpdateCov_def]

/-- Positive definiteness of `kalmanPseudoCov P R H` when `P` and `R` are positive definite. -/
theorem posDef_kalmanPseudoCov (hP : P.PosDef) (hR : R.PosDef) :
    (kalmanPseudoCov P R H).PosDef :=
  kalmanPseudoCov_eq_kalmanMeasUpdateCov H hP.posSemidef hR ▸
    posDef_kalmanMeasUpdateCov_of_posDef H hP hR

/-- Additive precision update `(kalmanPseudoCov P R H)⁻¹ = P⁻¹ + Hᵀ * R⁻¹ * H`. -/
theorem inv_kalmanPseudoCov (hP : P.PosDef) (hR : R.PosDef) :
    (kalmanPseudoCov P R H)⁻¹ = P⁻¹ + Hᵀ * R⁻¹ * H :=
  kalmanPseudoCov_eq_kalmanMeasUpdateCov H hP.posSemidef hR ▸
    inv_kalmanMeasUpdateCov_eq_precision H hP hR

/-- Additive information-vector update for `kalmanPseudoState` under positive-definite `P, R`. -/
theorem inv_kalmanPseudoCov_mulVec_kalmanPseudoState (hP : P.PosDef) (hR : R.PosDef)
    (xf : nx → ℝ) (y : nz → ℝ) :
    (kalmanPseudoCov P R H)⁻¹ *ᵥ kalmanPseudoState xf P y R H = P⁻¹ *ᵥ xf + (Hᵀ * R⁻¹) *ᵥ y := by
  set Pa := kalmanMeasUpdateCov H R P
  have hPa : Pa.PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  have hK : Pa⁻¹ * kalmanFilterGain H R P = Hᵀ * R⁻¹ := by
    rw [kalmanFilterGain_eq_mul_inv H hP.posSemidef hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Pa (Pa.isUnit_iff_isUnit_det.mp hPa.isUnit), Matrix.one_mul]
  rw [kalmanPseudoCov_eq_kalmanMeasUpdateCov H hP.posSemidef hR, kalmanPseudoState_def,
    kalmanPseudoGain_eq_kalmanFilterGain H hP.posSemidef hR, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, hK, inv_kalmanMeasUpdateCov_eq_precision H hP hR, Matrix.add_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
end SingleStepPosDef

section SequentialInduction
variable {ι nx : Type*} {nz : ι → Type*} [Fintype nx] [DecidableEq nx]
  [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
  (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)

private lemma mmSequentialAssimilate_spec (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    {l : List ι} (hP : ∀ i ∈ l, (P i).PosDef) :
    (mmSequentialAssimilate G P z (x₀, P₀) l).2.PosDef ∧
      (mmSequentialAssimilate G P z (x₀, P₀) l).2⁻¹ =
        P₀⁻¹ + (l.map fun i ↦ (G i)ᵀ * (P i)⁻¹ * G i).sum ∧
      (mmSequentialAssimilate G P z (x₀, P₀) l).2⁻¹ *ᵥ
        (mmSequentialAssimilate G P z (x₀, P₀) l).1 =
          P₀⁻¹ *ᵥ x₀ + (l.map fun i ↦ ((G i)ᵀ * (P i)⁻¹) *ᵥ z i).sum := by
  induction l generalizing x₀ P₀ with
  | nil => simp [hP₀]
  | cons i tl ih =>
    have hi := hP i List.mem_cons_self
    obtain ⟨hp, hinv, hinfo⟩ := ih (kalmanPseudoState x₀ P₀ (z i) (P i) (G i))
      (posDef_kalmanPseudoCov (G i) hP₀ hi) (fun j hj ↦ hP j (List.mem_cons_of_mem i hj))
    rw [mmSequentialAssimilate_cons, kalmanPseudoStep_eta]
    exact ⟨hp, by rw [hinv, inv_kalmanPseudoCov (G i) hP₀ hi, List.map_cons, List.sum_cons,
        add_assoc],
      by rw [hinfo, inv_kalmanPseudoCov_mulVec_kalmanPseudoState (G i) hP₀ hi, List.map_cons,
        List.sum_cons, add_assoc]⟩

/-- Positive definiteness of the output covariance of `mmSequentialAssimilate`. -/
theorem posDef_mmSequentialAssimilate_snd (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    {l : List ι} (hP : ∀ i ∈ l, (P i).PosDef) :
    (mmSequentialAssimilate G P z (x₀, P₀) l).2.PosDef :=
  (mmSequentialAssimilate_spec G P z x₀ hP₀ hP).1

/-- Additive precision update across `mmSequentialAssimilate`. -/
theorem inv_mmSequentialAssimilate_snd (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    {l : List ι} (hP : ∀ i ∈ l, (P i).PosDef) :
    (mmSequentialAssimilate G P z (x₀, P₀) l).2⁻¹ =
      P₀⁻¹ + (l.map fun i ↦ (G i)ᵀ * (P i)⁻¹ * G i).sum :=
  (mmSequentialAssimilate_spec G P z x₀ hP₀ hP).2.1

/-- Additive information-vector update across `mmSequentialAssimilate`. -/
theorem inv_snd_mulVec_mmSequentialAssimilate_fst (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) {l : List ι} (hP : ∀ i ∈ l, (P i).PosDef) :
    (mmSequentialAssimilate G P z (x₀, P₀) l).2⁻¹ *ᵥ
      (mmSequentialAssimilate G P z (x₀, P₀) l).1 =
        P₀⁻¹ *ᵥ x₀ + (l.map fun i ↦ ((G i)ᵀ * (P i)⁻¹) *ᵥ z i).sum :=
  (mmSequentialAssimilate_spec G P z x₀ hP₀ hP).2.2

/-- Exact permutation invariance of `mmSequentialAssimilate` across any `List.Perm` reordering. -/
theorem mmSequentialAssimilate_eq_of_perm (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    {l₁ l₂ : List ι} (hl : l₁.Perm l₂) (hP : ∀ i ∈ l₁, (P i).PosDef) :
    mmSequentialAssimilate G P z (x₀, P₀) l₁ = mmSequentialAssimilate G P z (x₀, P₀) l₂ := by
  obtain ⟨hpos₁, hinv₁, hinfo₁⟩ := mmSequentialAssimilate_spec G P z x₀ hP₀ hP
  obtain ⟨hpos₂, hinv₂, hinfo₂⟩ := mmSequentialAssimilate_spec G P z x₀ hP₀
    (fun i hi ↦ hP i (hl.mem_iff.mpr hi))
  exact (pair_eq_of_posDef_inv_and_info hpos₁
      (by rw [hinv₁, hinv₂, (hl.map _).sum_eq]) (by rw [hinfo₁, hinfo₂, (hl.map _).sum_eq])).trans
    (pair_eq_of_posDef_inv_and_info hpos₂ rfl rfl).symm
end SequentialInduction

section IterativeEquivalence
variable {ny : Type*} {K : ℕ} {nm : Fin (K + 1) → Type*}
  [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
  (G : ∀ m, Matrix (nm m) (nm 0) ℝ) {Pf : ∀ m, Matrix (nm m) (nm m) ℝ} (xf : ∀ m, nm m → ℝ)

/-- Equivalence of iterative forecast combination `mmIterativeForecast` and the direct
forecast-only solution `(mmForecastOnlyState, mmForecastOnlyCov)` for `Fin (K + 1)` heterogeneous
models when reference model `0` satisfies `G 0 = 1`. -/
theorem mmIterativeForecast_eq_mmForecastOnly (hG₀ : G 0 = 1) (hPf : ∀ m, (Pf m).PosDef) :
    mmIterativeForecast (xf 0) (Pf 0) (fun k ↦ G k.succ) (fun k ↦ Pf k.succ)
      (fun k ↦ xf k.succ) = (mmForecastOnlyState G Pf xf, mmForecastOnlyCov G Pf) := by
  rw [mmIterativeForecast_def, mmForecastOnlyState_def, mmForecastOnlyCov_def]
  obtain ⟨hpos, hinv, hinfo⟩ := mmSequentialAssimilate_spec (fun k : Fin K ↦ G k.succ)
    (fun k : Fin K ↦ Pf k.succ) (fun k : Fin K ↦ xf k.succ) (xf 0) (hPf 0) (fun k _ ↦ hPf k.succ)
  refine pair_eq_of_posDef_inv_and_info hpos (hinv.trans ?_) (hinfo.trans ?_)
  · rw [mmForecastPrecision_def, Fin.sum_univ_succ, ← Fin.sum_univ_def, hG₀,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · rw [mmForecastInfoVec_def, Fin.sum_univ_succ, ← Fin.sum_univ_def, hG₀,
      Matrix.transpose_one, Matrix.one_mul]

/-- Equivalence of iterative multi-model Kalman analysis `mmIterativeAnalysis` and the direct
solution `(mmAnalysisState, mmAnalysisCov)` for `Fin (K + 1)` heterogeneous models (`G 0 = 1`). -/
theorem mmIterativeAnalysis_eq_mmAnalysis [Fintype ny] [DecidableEq ny] (y : ny → ℝ)
    {R : Matrix ny ny ℝ} (H : Matrix ny (nm 0) ℝ) (hG₀ : G 0 = 1) (hPf : ∀ m, (Pf m).PosDef)
    (hR : R.PosDef) :
    mmIterativeAnalysis (xf 0) (Pf 0) (fun k ↦ G k.succ) (fun k ↦ Pf k.succ)
      (fun k ↦ xf k.succ) y R H = (mmAnalysisState G Pf R H xf y, mmAnalysisCov G Pf R H) := by
  have hinj : Function.Injective (G 0).mulVec := by rw [hG₀]; intro u v h; simpa using h
  have hPprec := posDef_mmForecastPrecision_of_injective G hPf 0 hinj
  have hPfcst := posDef_mmForecastOnlyCov_of_injective G hPf 0 hinj
  rw [mmIterativeAnalysis_def, mmIterativeForecast_eq_mmForecastOnly G xf hG₀ hPf,
    kalmanPseudoStep_eta, mmAnalysisState_def, mmAnalysisCov_def]
  refine pair_eq_of_posDef_inv_and_info (posDef_kalmanPseudoCov H hPfcst hR) ?_ ?_
  · rw [inv_kalmanPseudoCov H hPfcst hR, mmForecastOnlyCov_def,
      Matrix.nonsing_inv_nonsing_inv _ ((mmForecastPrecision G Pf).isUnit_iff_isUnit_det.mp
        hPprec.isUnit), mmAnalysisPrecision_def]
  · rw [inv_kalmanPseudoCov_mulVec_kalmanPseudoState H hPfcst hR, mmForecastOnlyState_def,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((mmForecastOnlyCov G Pf).isUnit_iff_isUnit_det.mp hPfcst.isUnit),
      Matrix.one_mulVec, mmAnalysisInfoVec_def]
end IterativeEquivalence

section DAMethodBridge
variable {nx ny nz : Type*} {K : ℕ} {nm : Fin K → Type*} [Fintype nx] [DecidableEq nx]
  [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]

/-- Single-model Kalman assimilation operator extracting the standard-basis matrix of `calH` and
applying `kalmanPseudoStep`. -/
noncomputable def kalmanLinearDAMethod [Fintype nz] [DecidableEq nz] (xf : nx → ℝ)
    (Pf : Matrix nx nx ℝ) (y : nz → ℝ) (R : Matrix nz nz ℝ) (calH : (nx → ℝ) → (nz → ℝ)) :
    (nx → ℝ) × Matrix nx nx ℝ :=
  kalmanPseudoStep xf Pf y R (Matrix.of fun i j ↦ calH (Pi.single j 1) i)

/-- Definitional unfolding of `kalmanLinearDAMethod`. -/
lemma kalmanLinearDAMethod_def [Fintype nz] [DecidableEq nz] (xf : nx → ℝ)
    (Pf : Matrix nx nx ℝ) (y : nz → ℝ) (R : Matrix nz nz ℝ) (calH : (nx → ℝ) → (nz → ℝ)) :
    kalmanLinearDAMethod xf Pf y R calH =
      kalmanPseudoStep xf Pf y R (Matrix.of fun i j ↦ calH (Pi.single j 1) i) := by rfl

/-- Evaluating `kalmanLinearDAMethod` on `fun v ↦ H *ᵥ v` recovers `kalmanPseudoStep`. -/
@[simp] theorem kalmanLinearDAMethod_mulVec [Fintype nz] [DecidableEq nz] (xf : nx → ℝ)
    (Pf : Matrix nx nx ℝ) (y : nz → ℝ) (R : Matrix nz nz ℝ) (H : Matrix nz nx ℝ) :
    kalmanLinearDAMethod xf Pf y R (fun v ↦ H *ᵥ v) = kalmanPseudoStep xf Pf y R H := by
  rw [kalmanLinearDAMethod_def]; congr 1; ext i j; simp [Matrix.mulVec_single]

private lemma finRange_succ_eq_map_append (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_finRange]
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simpa using hi)]; ext; simp
  · have hi_eq : i = n := Nat.eq_of_lt_succ_of_not_lt (by simpa using h₁) hi
    subst hi_eq; rw [List.getElem_append_right (by simp)]; ext; simp

/-- Specializing `daFoldModels` to `kalmanLinearDAMethod` agrees with `mmIterativeForecast`. -/
theorem daFoldModels_kalmanLinearDAMethod_eq_mmIterativeForecast (xf₀ : nx → ℝ)
    (Pf₀ : Matrix nx nx ℝ) (G : ∀ k : Fin K, Matrix (nm k) nx ℝ)
    (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ) (xf : ∀ k : Fin K, nm k → ℝ) :
    daFoldModels (fun _ ↦ kalmanLinearDAMethod) (xf₀, Pf₀) xf Pf (fun k v ↦ G k *ᵥ v) =
      mmIterativeForecast xf₀ Pf₀ G Pf xf := by
  induction K with
  | zero => simp [mmIterativeForecast_def]
  | succ K ih =>
    rw [daFoldModels_succ, ih (fun k ↦ G k.castSucc) (fun k ↦ Pf k.castSucc)
        (fun k ↦ xf k.castSucc), kalmanLinearDAMethod_mulVec, mmIterativeForecast_def,
      mmIterativeForecast_def, mmSequentialAssimilate_def, mmSequentialAssimilate_def,
      finRange_succ_eq_map_append K, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map]

/-- Specializing `daAssimilateObs` and `daFoldModels` to `kalmanLinearDAMethod` agrees with
`mmIterativeAnalysis`. -/
theorem daAssimilateObs_daFoldModels_eq_mmIterativeAnalysis [Fintype ny] [DecidableEq ny]
    (xf₀ : nx → ℝ) (Pf₀ : Matrix nx nx ℝ) (G : ∀ k : Fin K, Matrix (nm k) nx ℝ)
    (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ) (xf : ∀ k : Fin K, nm k → ℝ)
    (y : ny → ℝ) (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) :
    daAssimilateObs kalmanLinearDAMethod
      (daFoldModels (fun _ ↦ kalmanLinearDAMethod) (xf₀, Pf₀) xf Pf (fun k v ↦ G k *ᵥ v))
      y R (fun v ↦ H *ᵥ v) = mmIterativeAnalysis xf₀ Pf₀ G Pf xf y R H := by
  rw [daAssimilateObs_apply, daFoldModels_kalmanLinearDAMethod_eq_mmIterativeForecast,
    kalmanLinearDAMethod_mulVec, mmIterativeAnalysis_def]
end DAMethodBridge

/-- Counterexample on `nx = ny = Fin 2` (`G = 1`, `Pf = 1`, `R = 1`) showing that the literal
un-transposed observation gain `P * H * (H * P * Hᵀ + R).covariancePseudoInverse` breaks
covariance symmetry and disagrees with both `mmAnalysisState` and `mmAnalysisCov`. -/
theorem exists_literal_obs_assim1_counterexample :
    ∃ (G Pf : Unit → Matrix (Fin 2) (Fin 2) ℝ) (R H : Matrix (Fin 2) (Fin 2) ℝ)
      (xf : Unit → Fin 2 → ℝ) (y : Fin 2 → ℝ),
      G () = 1 ∧ (Pf ()).PosDef ∧ R.PosDef ∧
      let P := Pf (); let K_lit := P * H * (H * P * Hᵀ + R).covariancePseudoInverse
      (xf () + K_lit *ᵥ (y - H *ᵥ xf ()) ≠ mmAnalysisState G Pf R H xf y ∧
        (1 - K_lit * H) * P ≠ mmAnalysisCov G Pf R H ∧ ¬ ((1 - K_lit * H) * P).IsSymm) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 1, H, fun _ ↦ 0, y, rfl, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (2 / 5 : ℝ) else if i = 1 ∧ j = 1 then (3 / 5 : ℝ) else (-1 / 5 : ℝ)
  have hS_pos : (H * Hᵀ + 1).PosDef := by
    simpa [kalmanInnovCov_def] using
      posDef_kalmanInnovCov H Matrix.PosDef.one.posSemidef Matrix.PosDef.one
  have hS_inv : (H * Hᵀ + 1)⁻¹ = Sinv := inv_eq_of_mul_eq_one (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hxa := mmAnalysisState_unique (Pf := fun _ ↦ 1) (R := 1) (fun _ : Unit ↦ 1) H
    (fun _ ↦ (0 : Fin 2 → ℝ)) y rfl Matrix.PosDef.one Matrix.PosDef.one
  have hPa := mmAnalysisCov_unique (Pf := fun _ ↦ 1) (R := 1) (fun _ : Unit ↦ 1) H rfl
    Matrix.PosDef.one Matrix.PosDef.one
  dsimp only; rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    Matrix.covariancePseudoInverse_of_posDef hS_pos, hS_inv]
  refine ⟨fun hx ↦ ?_, fun hP ↦ ?_, fun hsymm ↦ ?_⟩
  · have hx0 := congr_fun (hx.trans hxa) 0
    rw [kalmanFilterGain_def, Matrix.one_mul, Matrix.mul_one, hS_inv] at hx0
    simp only [H, Sinv, y, Matrix.mulVec_zero, sub_zero, zero_add, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at hx0; norm_num at hx0
  · have hP01 := congr_fun (congr_fun (hP.trans hPa) 0) 1
    rw [kalmanMeasUpdateCov_def, kalmanFilterGain_def, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, hS_inv] at hP01
    simp only [H, Sinv, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two] at hP01; norm_num at hP01
  · have h01 := congr_fun (congr_fun hsymm.eq 0) 1
    simp only [H, Sinv, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
end IterativeSolution

end Papers.arxiv_2202_02272
