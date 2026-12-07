module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Naomi Sagan, Varun
   Srivastava, Andrea J. Goldsmith, Mert Pilanci, "Compressing Large Language Models using Low
   Rank and Low Precision Decomposition", arXiv:2405.18886 (v1),
   https://arxiv.org/abs/2405.18886. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18886.Quantizer
public import Papers.arxiv_2405_18886.RankConstrainedRegression
public import Papers.arxiv_2405_18886.SpectralBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Data-Aware Low-Precision Low-Rank Factorization (`LPLRFactorize`)

Formalizes the calibration-aware low-precision low-rank factorization submodule (`LPLRFactorize`),
quantizer dynamic-range unsaturation bounds (Lemmas C.1–C.2), expected approximation error upper
bounds across arbitrary inner alternating least-squares iterations (Lemma C.3), and a `2 × 2`
counterexample to the literal un-transposed initialization in `arXiv:2405.18886v1`
(`main.tex:519-553, 676, 1359-1665`).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_18886

open Matrix MeasureTheory PaperLib PaperLib.Matrix ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

/-! ### 1. Scaled row Gram matrix and singular-value eigenvalue identities -/

/-- Scaled `m × m` row Gram matrix `(1 / m) • (X * Xᵀ)` of a calibration matrix `X`. -/
def rowGram {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((1 : ℝ) / (m : ℝ)) • (X * Xᵀ)
theorem rowGram_def {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) :
    rowGram X = ((1 : ℝ) / (m : ℝ)) • (X * Xᵀ) := by rfl

/-- For every calibration matrix `X`, `rowGram X` is positive semidefinite. -/
theorem posSemidef_rowGram {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) : (rowGram X).PosSemidef := by
  rw [rowGram_def, show X * Xᵀ = (Xᵀ)ᵀ * Xᵀ by rw [transpose_transpose]]
  exact (posSemidef_transpose_mul_self Xᵀ).smul (by positivity)

/-- For every calibration matrix `X`, `rowGram X` is symmetric (Hermitian). -/
theorem isHermitian_rowGram {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) : (rowGram X).IsHermitian :=
  (posSemidef_rowGram X).isHermitian

private lemma isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L₁ L₂ : E →ₗ[ℝ] E} (h : L₁ = L₂)
    (h₁ : L₁.IsSymmetric) (h₂ : L₂.IsSymmetric) {K : ℕ} (hn : Module.finrank ℝ E = K) :
    h₁.eigenvalues hn = h₂.eigenvalues hn := by subst h; rfl

/-- For `0 < m` and `i < m`, the `i`-th sorted eigenvalue of `rowGram X` is `(1 / m) * σ_i(X)²`. -/
theorem eigenvalues₀_rowGram_eq_singularValues_sq {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ)
    (hm : 0 < m) {i : ℕ} (hi : i < m) :
    (posSemidef_rowGram X).isHermitian.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact hi⟩ =
      (1 / (m : ℝ)) * (toEuclideanLin X).singularValues i ^ 2 := by
  let s : ℝ := Real.sqrt (1 / (m : ℝ)); let Y : Matrix (Fin m) (Fin d) ℝ := s • X
  have hs : s * s = 1 / (m : ℝ) := Real.mul_self_sqrt (by positivity)
  have hL : (rowGram X).toEuclideanLin = Y.toEuclideanLin ∘ₗ Y.toEuclideanLin.adjoint := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      show rowGram X = Y * Yᵀ by simp [Y, rowGram_def, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hs]]; simp only [toEuclideanLin, toLpLin_mul_same]
  have heig := isSymmetric_eigenvalues_congr hL
    (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_rowGram X).isHermitian)
    Y.toEuclideanLin.isSymmetric_self_comp_adjoint (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m))
  change (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_rowGram X).isHermitian).eigenvalues
      finrank_euclideanSpace ⟨i, _⟩ = _
  rw [heig, ← Y.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace (by rw [Fintype.card_fin]; exact hi), map_smul toEuclideanLin s X,
    LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, sq s, hs]

/-- For `0 < m` and `i < d`, the `i`-th sorted eigenvalue of `scaledHessian X` is
`(1 / m) * σ_i(X)²`. -/
theorem eigenvalues₀_scaledHessian_eq_singularValues_sq {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ)
    (hm : 0 < m) {i : ℕ} (hi : i < d) :
    (posSemidef_scaledHessian X).isHermitian.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact hi⟩ =
      (1 / (m : ℝ)) * (toEuclideanLin X).singularValues i ^ 2 := by
  let s : ℝ := Real.sqrt (1 / (m : ℝ)); let Y : Matrix (Fin m) (Fin d) ℝ := s • X
  have hs : s * s = 1 / (m : ℝ) := Real.mul_self_sqrt (by positivity)
  have hL : (scaledHessian X).toEuclideanLin = Y.toEuclideanLin.adjoint ∘ₗ Y.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      show scaledHessian X = Yᵀ * Y by simp [Y, scaledHessian_def, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hs]]; simp only [toEuclideanLin, toLpLin_mul_same]
  have heig := isSymmetric_eigenvalues_congr hL
    (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_scaledHessian X).isHermitian)
    Y.toEuclideanLin.isSymmetric_adjoint_comp_self (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d))
  change (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_scaledHessian X).isHermitian).eigenvalues
      finrank_euclideanSpace ⟨i, _⟩ = _
  rw [heig, ← Y.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace
      (by rw [Fintype.card_fin]; exact hi), map_smul toEuclideanLin s X,
    LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, sq s, hs]

/-- When `m ≤ d`, the first `m` sorted eigenvalues of `rowGram X` and `scaledHessian X` coincide. -/
theorem eigenvalues₀_rowGram_eq_scaledHessian {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ)
    (hm : m ≤ d) {i : ℕ} (hi : i < m) :
    (posSemidef_rowGram X).isHermitian.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact hi⟩ =
      (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨i, by rw [Fintype.card_fin]; exact hi.trans_le hm⟩ := by
  rw [eigenvalues₀_rowGram_eq_singularValues_sq X (Nat.zero_lt_of_lt hi) hi,
    eigenvalues₀_scaledHessian_eq_singularValues_sq X (Nat.zero_lt_of_lt hi) (hi.trans_le hm)]

/-- On square calibration `d × d` (`1 ≤ d`), the smallest eigenvalues of `rowGram X` and
`scaledHessian X` coincide. -/
theorem minEigenvalue_rowGram_eq_scaledHessian {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (hd : 1 ≤ d) :
    (posSemidef_rowGram X).isHermitian.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩ =
      (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨d - 1, by rw [Fintype.card_fin]; omega⟩ :=
  eigenvalues₀_rowGram_eq_scaledHessian X le_rfl (by omega)

/-! ### 2. Data-aware `LPLRFactorize` submodule, product dither laws, and measurability -/

/-- Primary unquantized left factor `V̀ * Σ̀ᵀ * I_k ∈ ℝ^{n × k}` of `LPLRFactorize`. -/
def lplrPrimaryFactor {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  let SX := Matrix.canonicalFullSVD X; let SY := Matrix.canonicalFullSVD (SX.Uᵀ * (X * Aᵀ))
  SY.V * SY.sigmaMatrixᵀ * firstCols m k
theorem lplrPrimaryFactor_def {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) :
    lplrPrimaryFactor A X k = (let SX := Matrix.canonicalFullSVD X
      let SY := Matrix.canonicalFullSVD (SX.Uᵀ * (X * Aᵀ))
      SY.V * SY.sigmaMatrixᵀ * firstCols m k) := by rfl

/-- Entrywise decidability of `IsMatrixUnsaturated R A` on finite index types. -/
instance instDecidableIsMatrixUnsaturated (R : ℝ) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : Decidable (IsMatrixUnsaturated R A) :=
  decidable_of_iff (∀ i j, |A i j| ≤ R) isMatrixUnsaturated_iff.symm

/-- Quantized initialization of `LPLRFactorize` with `(0, 0)` saturation fallback. -/
def lplrFactorizeInit {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (U_L0 : Matrix (Fin n) (Fin k) ℝ)
    (U_R0 : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ :=
  let L_unquant := lplrPrimaryFactor A X k; let L_0 := ditheredMatrixQuantize R_L B_L L_unquant U_L0
  let R_unquant := rightFactorUpdate A (scaledHessian X) L_0
  if IsMatrixUnsaturated R_L L_unquant ∧ IsMatrixUnsaturated R_R R_unquant then
    (L_0, ditheredMatrixQuantize R_R B_R R_unquant U_R0) else (0, 0)
theorem lplrFactorizeInit_def {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (U_L0 : Matrix (Fin n) (Fin k) ℝ) (U_R0 : Matrix (Fin k) (Fin d) ℝ) :
    lplrFactorizeInit A X k R_L B_L R_R B_R U_L0 U_R0 =
      (let L_unquant := lplrPrimaryFactor A X k
       let L_0 := ditheredMatrixQuantize R_L B_L L_unquant U_L0
       let R_unquant := rightFactorUpdate A (scaledHessian X) L_0
       if IsMatrixUnsaturated R_L L_unquant ∧ IsMatrixUnsaturated R_R R_unquant then
         (L_0, ditheredMatrixQuantize R_R B_R R_unquant U_R0) else (0, 0)) := by rfl

/-- One inner alternating least-squares quantized refinement step of `LPLRFactorize`. -/
def lplrInnerStep {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
      (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ))
    (U_step : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) :
    (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
      (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) :=
  let R_next := ditheredMatrixQuantize R_R B_R
    (rightFactorUpdate A (scaledHessian X) state.1.1) U_step.1
  let L_next := ditheredMatrixQuantize R_L B_L (leftFactorUpdate A X state.1.2) U_step.2
  ((L_next, R_next), if lplrObjective A X L_next R_next < lplrObjective A X state.2.1 state.2.2
    then (L_next, R_next) else state.2)
theorem lplrInnerStep_def {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
      (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ))
    (U_step : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) :
    lplrInnerStep A X R_L B_L R_R B_R state U_step =
      let R_next := ditheredMatrixQuantize R_R B_R
        (rightFactorUpdate A (scaledHessian X) state.1.1) U_step.1
      let L_next := ditheredMatrixQuantize R_L B_L (leftFactorUpdate A X state.1.2) U_step.2
      ((L_next, R_next), if lplrObjective A X L_next R_next < lplrObjective A X state.2.1 state.2.2
        then (L_next, R_next) else state.2) := by rfl

/-- Iterated execution of `T_in` alternating quantized refinement steps `lplrInnerStep`. -/
def lplrRunInner {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) : (T_in : ℕ) →
    ((Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
      (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ)) →
    (Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) →
    (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
      (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ)
  | 0, state, _ => state
  | T + 1, state, U_inner => lplrRunInner A X R_L B_L R_R B_R T
      (lplrInnerStep A X R_L B_L R_R B_R state (U_inner 0)) (fun i ↦ U_inner i.succ)

/-- Complete `LPLRFactorize` submodule with `T_in` alternating quantized refinement steps,
best-iterate `MinError` tracking, and `(0, 0)` saturation fallback. -/
def lplrFactorize {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (T_in : ℕ) (U_L0 : Matrix (Fin n) (Fin k) ℝ)
    (U_R0 : Matrix (Fin k) (Fin d) ℝ)
    (U_inner : Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ :=
  let L_unquant := lplrPrimaryFactor A X k; let L_0 := ditheredMatrixQuantize R_L B_L L_unquant U_L0
  let R_unquant := rightFactorUpdate A (scaledHessian X) L_0
  if IsMatrixUnsaturated R_L L_unquant ∧ IsMatrixUnsaturated R_R R_unquant then
    let init := (L_0, ditheredMatrixQuantize R_R B_R R_unquant U_R0)
    (lplrRunInner A X R_L B_L R_R B_R T_in (init, init) U_inner).2 else (0, 0)
theorem lplrFactorize_def {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (T_in : ℕ) (U_L0 : Matrix (Fin n) (Fin k) ℝ)
    (U_R0 : Matrix (Fin k) (Fin d) ℝ)
    (U_inner : Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) :
    lplrFactorize A X k R_L B_L R_R B_R T_in U_L0 U_R0 U_inner =
      (let L_unquant := lplrPrimaryFactor A X k
       let L_0 := ditheredMatrixQuantize R_L B_L L_unquant U_L0
       let R_unquant := rightFactorUpdate A (scaledHessian X) L_0
       if IsMatrixUnsaturated R_L L_unquant ∧ IsMatrixUnsaturated R_R R_unquant then
         let init := (L_0, ditheredMatrixQuantize R_R B_R R_unquant U_R0)
         (lplrRunInner A X R_L B_L R_R B_R T_in (init, init) U_inner).2 else (0, 0)) := by rfl

@[simp, grind =] theorem lplrFactorize_zero {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (U_L0 : Matrix (Fin n) (Fin k) ℝ) (U_R0 : Matrix (Fin k) (Fin d) ℝ)
    (U_inner : Fin 0 → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) :
    lplrFactorize A X k R_L B_L R_R B_R 0 U_L0 U_R0 U_inner =
      lplrFactorizeInit A X k R_L B_L R_R B_R U_L0 U_R0 := by rfl

/-- Product probability measure of independent uniform dithers `(U_L0, U_R0)`. -/
def lplrInitMeasure (n d k : ℕ) : Measure (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) :=
  (uniformMatrixMeasure (Fin n) (Fin k)).prod (uniformMatrixMeasure (Fin k) (Fin d))
theorem lplrInitMeasure_def (n d k : ℕ) : lplrInitMeasure n d k =
    (uniformMatrixMeasure (Fin n) (Fin k)).prod (uniformMatrixMeasure (Fin k) (Fin d)) := by rfl

/-- `lplrInitMeasure n d k` is a probability measure. -/
instance instIsProbabilityMeasureLplrInitMeasure (n d k : ℕ) :
    IsProbabilityMeasure (lplrInitMeasure n d k) := by rw [lplrInitMeasure_def]; infer_instance

/-- Product probability measure over `(U_L0, U_R0)` and `T_in` inner-loop dither pairs. -/
def lplrDitherMeasure (n d k T_in : ℕ) :
    Measure ((Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
      (Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ)) :=
  (lplrInitMeasure n d k).prod (Measure.pi fun _ : Fin T_in ↦
    (uniformMatrixMeasure (Fin k) (Fin d)).prod (uniformMatrixMeasure (Fin n) (Fin k)))
theorem lplrDitherMeasure_def (n d k T_in : ℕ) : lplrDitherMeasure n d k T_in =
    (lplrInitMeasure n d k).prod (Measure.pi fun _ : Fin T_in ↦
      (uniformMatrixMeasure (Fin k) (Fin d)).prod (uniformMatrixMeasure (Fin n) (Fin k))) := by rfl

/-- `lplrDitherMeasure n d k T_in` is a probability measure. -/
instance instIsProbabilityMeasureLplrDitherMeasure (n d k T_in : ℕ) :
    IsProbabilityMeasure (lplrDitherMeasure n d k T_in) := by
  rw [lplrDitherMeasure_def]; infer_instance

private abbrev FactorPair (n k d : ℕ) := Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ
private abbrev InnerDither (n k d T_in : ℕ) :=
  Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ

/-- Every output pair `(L, R)` of `lplrFactorize` satisfies `(L * R).rank ≤ k`. -/
theorem lplrFactorize_rank_le {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (T_in : ℕ)
    (U_L0 : Matrix (Fin n) (Fin k) ℝ) (U_R0 : Matrix (Fin k) (Fin d) ℝ)
    (U_inner : Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) :
    let out := lplrFactorize A X k R_L B_L R_R B_R T_in U_L0 U_R0 U_inner
    (out.1 * out.2).rank ≤ k :=
  (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin k))

private lemma lplrRunInner_mem_codebook {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {R_L : ℝ} {B_L : ℕ} {R_R : ℝ} {B_R : ℕ}
    (hRL : 0 ≤ R_L) (hBL : 1 ≤ B_L) (hRR : 0 ≤ R_R) (hBR : 1 ≤ B_R) :
    ∀ (T_in : ℕ) (state : FactorPair n k d × FactorPair n k d) (U_inner : InnerDither n k d T_in),
      IsMatrixInCodebook (quantizerCodebook R_L B_L) state.2.1 →
      IsMatrixInCodebook (quantizerCodebook R_R B_R) state.2.2 →
      IsMatrixInCodebook (quantizerCodebook R_L B_L)
        (lplrRunInner A X R_L B_L R_R B_R T_in state U_inner).2.1 ∧
      IsMatrixInCodebook (quantizerCodebook R_R B_R)
        (lplrRunInner A X R_L B_L R_R B_R T_in state U_inner).2.2
  | 0, _, _, hL, hR => ⟨hL, hR⟩
  | T + 1, state, U_inner, hL, hR => by
    refine lplrRunInner_mem_codebook A X hRL hBL hRR hBR T _ _ ?_ ?_ <;>
      (rw [lplrInnerStep_def]; dsimp only; split_ifs)
    exacts [ditheredMatrixQuantize_mem_codebook hRL hBL _ _, hL,
      ditheredMatrixQuantize_mem_codebook hRR hBR _ _, hR]

/-- On the unsaturated initialization event, both factors returned by `lplrFactorize` belong to
their respective uniform quantizer codebooks when `0 ≤ R_L`, `1 ≤ B_L`, `0 ≤ R_R`, `1 ≤ B_R`. -/
theorem lplrFactorize_mem_codebook_of_unsaturated {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) {R_L : ℝ} {B_L : ℕ} {R_R : ℝ} {B_R : ℕ}
    (hRL : 0 ≤ R_L) (hBL : 1 ≤ B_L) (hRR : 0 ≤ R_R) (hBR : 1 ≤ B_R) (T_in : ℕ)
    (U_L0 : Matrix (Fin n) (Fin k) ℝ) (U_R0 : Matrix (Fin k) (Fin d) ℝ)
    (U_inner : Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ)
    (hunsat_L : IsMatrixUnsaturated R_L (lplrPrimaryFactor A X k))
    (hunsat_R : IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X)
      (ditheredMatrixQuantize R_L B_L (lplrPrimaryFactor A X k) U_L0))) :
    let out := lplrFactorize A X k R_L B_L R_R B_R T_in U_L0 U_R0 U_inner
    IsMatrixInCodebook (quantizerCodebook R_L B_L) out.1 ∧
      IsMatrixInCodebook (quantizerCodebook R_R B_R) out.2 := by
  dsimp only; rw [lplrFactorize_def]; dsimp only; rw [ite_eq_left ⟨hunsat_L, hunsat_R⟩]
  exact lplrRunInner_mem_codebook A X hRL hBL hRR hBR T_in _ U_inner
    (ditheredMatrixQuantize_mem_codebook hRL hBL _ _)
    (ditheredMatrixQuantize_mem_codebook hRR hBR _ _)

private lemma lplrRunInner_objective_le {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) :
    ∀ (T_in : ℕ) (state : FactorPair n k d × FactorPair n k d) (U_inner : InnerDither n k d T_in),
      let out := (lplrRunInner A X R_L B_L R_R B_R T_in state U_inner).2
      lplrObjective A X out.1 out.2 ≤ lplrObjective A X state.2.1 state.2.2
  | 0, _, _ => le_rfl
  | T + 1, state, U_inner => (lplrRunInner_objective_le A X R_L B_L R_R B_R T _ _).trans <| by
      rw [lplrInnerStep_def]; dsimp only; split_ifs with hlt; exacts [hlt.le, le_rfl]

/-- Best-iterate tracking ensures `lplrFactorize` never exceeds `lplrFactorizeInit` in error. -/
theorem lplrObjective_lplrFactorize_le_init {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (T_in : ℕ)
    (U_L0 : Matrix (Fin n) (Fin k) ℝ) (U_R0 : Matrix (Fin k) (Fin d) ℝ)
    (U_inner : Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) :
    let out := lplrFactorize A X k R_L B_L R_R B_R T_in U_L0 U_R0 U_inner
    let init := lplrFactorizeInit A X k R_L B_L R_R B_R U_L0 U_R0
    lplrObjective A X out.1 out.2 ≤ lplrObjective A X init.1 init.2 := by
  dsimp only; rw [lplrFactorize_def, lplrFactorizeInit_def]; dsimp only; split_ifs
  exacts [lplrRunInner_objective_le A X R_L B_L R_R B_R T_in _ U_inner, le_rfl]

private def extendedCodebookSet (R : ℝ) (B : ℕ) (p q : ℕ) : Set (Matrix (Fin p) (Fin q) ℝ) :=
  Matrix.of '' (Set.pi Set.univ fun _ : Fin p ↦
    Set.pi Set.univ fun _ : Fin q ↦ ((insert (0 : ℝ) (quantizerCodebook R B) : Finset ℝ) : Set ℝ))
private lemma finite_extendedCodebookSet (R : ℝ) (B : ℕ) (p q : ℕ) :
    (extendedCodebookSet R B p q).Finite :=
  (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Finset.finite_toSet _).image Matrix.of
private lemma zero_mem_extendedCodebookSet (R : ℝ) (B : ℕ) (p q : ℕ) :
    (0 : Matrix (Fin p) (Fin q) ℝ) ∈ extendedCodebookSet R B p q :=
  ⟨0, fun _ _ _ _ ↦ Finset.mem_coe.mpr (Finset.mem_insert_self 0 _), by ext; rfl⟩
private lemma ditheredMatrixQuantize_mem_extendedCodebookSet (R : ℝ) (B : ℕ) {p q : ℕ}
    (M U : Matrix (Fin p) (Fin q) ℝ) :
    ditheredMatrixQuantize R B M U ∈ extendedCodebookSet R B p q := by
  refine ⟨fun i j ↦ ditheredScalarQuantize R B (M i j) (U i j), fun i _ j _ ↦ ?_,
    (ditheredMatrixQuantize_def R B M U).symm⟩
  dsimp only; rw [Finset.mem_coe, Finset.mem_insert]; by_cases hRB : R ≤ 0 ∨ B = 0
  · exact Or.inl (by rw [ditheredScalarQuantize_def, ite_eq_left hRB])
  · push Not at hRB; exact Or.inr (ditheredScalarQuantize_mem_codebook hRB.1.le (by omega) _ _)
private lemma range_ditheredMatrixQuantize_finite (R : ℝ) (B : ℕ) {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) : (Set.range (ditheredMatrixQuantize R B M)).Finite :=
  (finite_extendedCodebookSet R B p q).subset fun _ ⟨U, hU⟩ ↦
    hU ▸ ditheredMatrixQuantize_mem_extendedCodebookSet R B M U
private abbrev extPairSet (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (n k d : ℕ) :=
  extendedCodebookSet R_L B_L n k ×ˢ extendedCodebookSet R_R B_R k d
private lemma finite_extPairSet (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (n k d : ℕ) :
    (extPairSet R_L B_L R_R B_R n k d).Finite :=
  (finite_extendedCodebookSet R_L B_L n k).prod (finite_extendedCodebookSet R_R B_R k d)
private lemma lplrRunInner_mem_extPairSet {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) :
    ∀ (T_in : ℕ) (state : FactorPair n k d × FactorPair n k d) (U_inner : InnerDither n k d T_in),
      state.2 ∈ extPairSet R_L B_L R_R B_R n k d →
      (lplrRunInner A X R_L B_L R_R B_R T_in state U_inner).2 ∈ extPairSet R_L B_L R_R B_R n k d
  | 0, _, _, h2 => h2
  | T + 1, state, U_inner, h2 => lplrRunInner_mem_extPairSet A X R_L B_L R_R B_R T _ _ <| by
      rw [lplrInnerStep_def]; dsimp only; split_ifs
      exacts [⟨ditheredMatrixQuantize_mem_extendedCodebookSet R_L B_L _ _,
        ditheredMatrixQuantize_mem_extendedCodebookSet R_R B_R _ _⟩, h2]

/-- Across all dither realizations, `lplrFactorize` takes values in a finite set of factor pairs. -/
theorem lplrFactorize_range_finite {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (T_in : ℕ) :
    (Set.range fun ω : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
        (Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) ↦
      lplrFactorize A X k R_L B_L R_R B_R T_in ω.1.1 ω.1.2 ω.2).Finite :=
  (finite_extPairSet R_L B_L R_R B_R n k d).subset <| by
    rintro _ ⟨ω, rfl⟩; dsimp only; rw [lplrFactorize_def]; dsimp only; split_ifs
    exacts [lplrRunInner_mem_extPairSet A X R_L B_L R_R B_R T_in _ ω.2
      ⟨ditheredMatrixQuantize_mem_extendedCodebookSet R_L B_L _ _,
        ditheredMatrixQuantize_mem_extendedCodebookSet R_R B_R _ _⟩,
      ⟨zero_mem_extendedCodebookSet R_L B_L n k, zero_mem_extendedCodebookSet R_R B_R k d⟩]

private lemma lplrFactorizeInit_range_finite {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) :
    (Set.range fun p : FactorPair n k d ↦
      lplrFactorizeInit A X k R_L B_L R_R B_R p.1 p.2).Finite :=
  (finite_extPairSet R_L B_L R_R B_R n k d).subset <| by
    rintro _ ⟨p, rfl⟩; dsimp only; rw [lplrFactorizeInit_def]; dsimp only; split_ifs
    exacts [⟨ditheredMatrixQuantize_mem_extendedCodebookSet R_L B_L _ _,
      ditheredMatrixQuantize_mem_extendedCodebookSet R_R B_R _ _⟩,
      ⟨zero_mem_extendedCodebookSet R_L B_L n k, zero_mem_extendedCodebookSet R_R B_R k d⟩]
private instance instMeasurableSingletonMatrix (p q : ℕ) :
    MeasurableSingletonClass (Matrix (Fin p) (Fin q) ℝ) := ⟨fun M ↦ by
  rw [show ({M} : Set (Matrix (Fin p) (Fin q) ℝ)) = ⋂ i : Fin p, ⋂ j : Fin q,
    (fun N : Matrix (Fin p) (Fin q) ℝ ↦ N i j) ⁻¹' {M i j} by ext N; simp [← Matrix.ext_iff]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    Matrix.measurable_apply (measurableSet_singleton (M i j))⟩
private lemma measurable_uncurry_of_finite_range {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {f : Ω₁ → α} (hf : Measurable f) (hfin : (Set.range f).Finite)
    {g : α → Ω₂ → β} (hg : ∀ a, Measurable (g a)) :
    Measurable fun p : Ω₁ × Ω₂ ↦ g (f p.1) p.2 := fun t ht ↦ by
  rw [show (fun p : Ω₁ × Ω₂ ↦ g (f p.1) p.2) ⁻¹' t =
      ⋃ a ∈ Set.range f, (f ⁻¹' {a}) ×ˢ (g a ⁻¹' t) by
    ext ⟨ω₁, ω₂⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨f ω₁, ⟨ω₁, rfl⟩, rfl, h⟩, fun ⟨a, _, ha, h⟩ ↦ ha ▸ h⟩]
  exact MeasurableSet.biUnion hfin.countable fun a _ ↦
    (hf (measurableSet_singleton a)).prod (hg a ht)
private lemma measurable_comp_of_finite_range {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {f : Ω → α} (hf : Measurable f) (hfin : (Set.range f).Finite) (g : α → β) :
    Measurable fun ω ↦ g (f ω) :=
  (measurable_uncurry_of_finite_range hf hfin (Ω₂ := Unit) (g := fun a _ ↦ g a)
    fun _ ↦ measurable_const).comp (measurable_id.prodMk (measurable_const (a := ())))
private lemma integrable_comp_of_finite_range {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → α} (hf : Measurable f)
    (hfin : (Set.range f).Finite) (g : α → ℝ) : Integrable (fun ω ↦ g (f ω)) μ := by
  obtain ⟨C, hC⟩ := (hfin.image fun a ↦ |g a|).bddAbove
  exact Integrable.of_bound (measurable_comp_of_finite_range hf hfin g).aestronglyMeasurable C
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ⟨f ω, ⟨ω, rfl⟩, rfl⟩)
private lemma integrable_comp_ditheredMatrixError {p q : ℕ} (R : ℝ) (B : ℕ)
    (M : Matrix (Fin p) (Fin q) ℝ) {μ : Measure (Matrix (Fin p) (Fin q) ℝ)} [IsFiniteMeasure μ]
    (g : Matrix (Fin p) (Fin q) ℝ → ℝ) :
    Integrable (fun U ↦ g (ditheredMatrixError R B M U)) μ := by
  simp_rw [ditheredMatrixError_def]; exact integrable_comp_of_finite_range
    (measurable_ditheredMatrixQuantize R B M) (range_ditheredMatrixQuantize_finite R B M)
    fun Q ↦ g (Q - M)
private lemma measurableSet_unsaturated_secondary {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ)
    (L_unquant : Matrix (Fin n) (Fin k) ℝ) : MeasurableSet {U_L : Matrix (Fin n) (Fin k) ℝ |
      IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X)
        (ditheredMatrixQuantize R_L B_L L_unquant U_L))} := by
  let g : Matrix (Fin n) (Fin k) ℝ → Bool := fun L ↦
    decide (IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X) L))
  convert measurable_comp_of_finite_range (measurable_ditheredMatrixQuantize R_L B_L L_unquant)
    (range_ditheredMatrixQuantize_finite R_L B_L L_unquant) g (measurableSet_singleton true) using 1
  ext U_L; simp [g]

/-- Joint measurability of `(U_L0, U_R0) ↦ lplrFactorizeInit A X k R_L B_L R_R B_R U_L0 U_R0`. -/
@[fun_prop] theorem measurable_lplrFactorizeInit {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) :
    Measurable fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ ↦
      lplrFactorizeInit A X k R_L B_L R_R B_R p.1 p.2 := by
  let L_unquant := lplrPrimaryFactor A X k
  let g : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin d) ℝ → FactorPair n k d := fun L_0 U_R0 ↦
    if IsMatrixUnsaturated R_L L_unquant ∧
        IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X) L_0) then
      (L_0, ditheredMatrixQuantize R_R B_R (rightFactorUpdate A (scaledHessian X) L_0) U_R0)
    else (0, 0)
  rw [show (fun p : FactorPair n k d ↦ lplrFactorizeInit A X k R_L B_L R_R B_R p.1 p.2) =
    fun p ↦ g (ditheredMatrixQuantize R_L B_L L_unquant p.1) p.2 by
      funext p; rw [lplrFactorizeInit_def]]
  refine measurable_uncurry_of_finite_range (measurable_ditheredMatrixQuantize R_L B_L L_unquant)
    (range_ditheredMatrixQuantize_finite R_L B_L L_unquant) (g := g) fun L_0 ↦ ?_
  dsimp only [g]; split_ifs
  exacts [measurable_const.prodMk (measurable_ditheredMatrixQuantize R_R B_R _), measurable_const]

private lemma lplrInnerStep_range_finite {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (state : FactorPair n k d × FactorPair n k d) :
    (Set.range (lplrInnerStep A X R_L B_L R_R B_R state)).Finite := by
  let hS := finite_extPairSet R_L B_L R_R B_R n k d
  refine (hS.prod (hS.insert state.2)).subset ?_; rintro _ ⟨u, rfl⟩; rw [lplrInnerStep_def]
  refine ⟨⟨ditheredMatrixQuantize_mem_extendedCodebookSet R_L B_L _ _,
    ditheredMatrixQuantize_mem_extendedCodebookSet R_R B_R _ _⟩, ?_⟩; dsimp only; split_ifs
  exacts [Set.mem_insert_of_mem _ ⟨ditheredMatrixQuantize_mem_extendedCodebookSet R_L B_L _ _,
    ditheredMatrixQuantize_mem_extendedCodebookSet R_R B_R _ _⟩, Set.mem_insert _ _]
private lemma measurable_lplrInnerStep {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (state : FactorPair n k d × FactorPair n k d) :
    Measurable (lplrInnerStep A X R_L B_L R_R B_R state) := by
  let f : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ → FactorPair n k d := fun u ↦
    (ditheredMatrixQuantize R_L B_L (leftFactorUpdate A X state.1.2) u.2,
      ditheredMatrixQuantize R_R B_R (rightFactorUpdate A (scaledHessian X) state.1.1) u.1)
  have hf : Measurable f := ((measurable_ditheredMatrixQuantize R_L B_L _).comp
    measurable_snd).prodMk ((measurable_ditheredMatrixQuantize R_R B_R _).comp measurable_fst)
  have hfin : (Set.range f).Finite := ((range_ditheredMatrixQuantize_finite R_L B_L _).prod
    (range_ditheredMatrixQuantize_finite R_R B_R _)).subset <| by
      rintro _ ⟨u, rfl⟩; exact ⟨⟨u.2, rfl⟩, ⟨u.1, rfl⟩⟩
  exact measurable_comp_of_finite_range hf hfin fun p ↦
    (p, if lplrObjective A X p.1 p.2 < lplrObjective A X state.2.1 state.2.2 then p else state.2)
private lemma measurable_lplrRunInner {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) :
    ∀ (T_in : ℕ) (state : FactorPair n k d × FactorPair n k d),
      Measurable (lplrRunInner A X R_L B_L R_R B_R T_in state)
  | 0, _ => measurable_const
  | T + 1, state => by
    have hsplit : Measurable fun U_inner : InnerDither n k d (T + 1) ↦
        (U_inner 0, fun i : Fin T ↦ U_inner i.succ) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ)
    change Measurable fun U_inner : InnerDither n k d (T + 1) ↦ lplrRunInner A X R_L B_L R_R B_R T
      (lplrInnerStep A X R_L B_L R_R B_R state (U_inner 0)) (fun i ↦ U_inner i.succ)
    exact (measurable_uncurry_of_finite_range (measurable_lplrInnerStep A X R_L B_L R_R B_R state)
      (lplrInnerStep_range_finite A X R_L B_L R_R B_R state)
      fun s ↦ measurable_lplrRunInner A X R_L B_L R_R B_R T s).comp hsplit

/-- Joint measurability of `lplrFactorize` across `(U_L0, U_R0)` and `U_inner`. -/
@[fun_prop] theorem measurable_lplrFactorize {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ) (T_in : ℕ) :
    Measurable fun ω : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
        (Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) ↦
      lplrFactorize A X k R_L B_L R_R B_R T_in ω.1.1 ω.1.2 ω.2 := by
  let L_unquant := lplrPrimaryFactor A X k
  let g : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin d) ℝ × InnerDither n k d T_in →
      FactorPair n k d := fun L_0 q ↦
    let R_unquant := rightFactorUpdate A (scaledHessian X) L_0
    if IsMatrixUnsaturated R_L L_unquant ∧ IsMatrixUnsaturated R_R R_unquant then
      let init := (L_0, ditheredMatrixQuantize R_R B_R R_unquant q.1)
      (lplrRunInner A X R_L B_L R_R B_R T_in (init, init) q.2).2 else (0, 0)
  have hassoc : Measurable fun ω : FactorPair n k d × InnerDither n k d T_in ↦
      (ω.1.1, (ω.1.2, ω.2)) := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  rw [show (fun ω : FactorPair n k d × InnerDither n k d T_in ↦
        lplrFactorize A X k R_L B_L R_R B_R T_in ω.1.1 ω.1.2 ω.2) =
      (fun r : Matrix (Fin n) (Fin k) ℝ × (Matrix (Fin k) (Fin d) ℝ × InnerDither n k d T_in) ↦
        g (ditheredMatrixQuantize R_L B_L L_unquant r.1) r.2) ∘
        fun ω : FactorPair n k d × InnerDither n k d T_in ↦ (ω.1.1, (ω.1.2, ω.2)) by
    funext ω; rw [Function.comp_apply, lplrFactorize_def]]
  refine (measurable_uncurry_of_finite_range (measurable_ditheredMatrixQuantize R_L B_L L_unquant)
    (range_ditheredMatrixQuantize_finite R_L B_L L_unquant) (g := g) fun L_0 ↦ ?_).comp hassoc
  dsimp only [g]; split_ifs
  · exact measurable_uncurry_of_finite_range
      (measurable_ditheredMatrixQuantize R_R B_R (rightFactorUpdate A (scaledHessian X) L_0))
      (range_ditheredMatrixQuantize_finite R_R B_R (rightFactorUpdate A (scaledHessian X) L_0))
      fun R_0 ↦ measurable_snd.comp
        (measurable_lplrRunInner A X R_L B_L R_R B_R T_in ((L_0, R_0), (L_0, R_0)))
  · exact measurable_const

/-! ### 3. Quantizer dynamic-range bounds (primary deterministic & secondary high-probability) -/

private lemma l2_opNorm_transpose_eq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
private lemma l2_opNorm_le_one_of_transpose_mul_eq_one {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self U, conjTranspose_eq_transpose_of_trivial, hU]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg U]
private lemma l2_opNorm_le_one_of_mul_transpose_eq_one {p q : ℕ} {V : Matrix (Fin p) (Fin q) ℝ}
    (hV : V * Vᵀ = 1) : ‖V‖ ≤ 1 := by
  rw [← l2_opNorm_transpose_eq]; exact l2_opNorm_le_one_of_transpose_mul_eq_one (by simpa using hV)
private def rectDiag (m n : ℕ) (σ : ℕ → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then σ i else 0
@[simp] private lemma rectDiag_apply (m n : ℕ) (σ : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag m n σ i j = if (i : ℕ) = (j : ℕ) then σ i else 0 := rfl
private lemma rectDiag_self (n : ℕ) (σ : ℕ → ℝ) :
    rectDiag n n σ = diagonal fun i : Fin n ↦ σ i := by
  ext i j; simp [diagonal_apply, Fin.ext_iff]
private lemma isFullSVD_mul_transpose_U {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.U * S.Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hS.1
private lemma isFullSVD_transpose_mul_U {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.Uᵀ * S.U = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hS.1
private lemma isFullSVD_mul_transpose_V {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.V * S.Vᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hS.2.1
private lemma isFullSVD_transpose_mul_V {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.Vᵀ * S.V = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hS.2.1
private lemma isFullSVD_eq_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : A = S.U * S.sigmaMatrix * S.Vᵀ := hS.2.2.2.2
private lemma isFullSVD_sigmaMatrix_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) :
    S.sigmaMatrix = rectDiag m n (toEuclideanLin A).singularValues := by
  ext i j; rw [FullSVD.sigmaMatrix_apply, rectDiag_apply]; by_cases h : (i : ℕ) = (j : ℕ)
  · rw [dite_eq_left h, ite_eq_left h]
    exact hS.singularValues_eq ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩
  · rw [dite_eq_right h, ite_eq_right h]
private lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by simpa using frobNorm_smul (-1 : ℝ) A
private lemma rectDiag_mul_rectDiag_eq (m p n : ℕ) (f g : ℕ → ℝ) :
    rectDiag m p f * rectDiag p n g = rectDiag m n fun i ↦ if i < p then f i * g i else 0 := by
  ext i j; rw [Matrix.mul_apply, rectDiag_apply]; by_cases hip : (i : ℕ) < p
  · rw [Finset.sum_eq_single ⟨i, hip⟩]
    · simp only [rectDiag_apply, hip, ↓reduceIte]; split_ifs with hij <;> simp [hij]
    · intro t _ ht; rw [rectDiag_apply, ite_eq_right fun h ↦ ht (Fin.ext h.symm), zero_mul]
    · exact fun hc ↦ absurd (Finset.mem_univ _) hc
  · rw [Finset.sum_eq_zero fun t _ ↦ by
      rw [rectDiag_apply, ite_eq_right fun h : (i : ℕ) = (t : ℕ) ↦ hip (h ▸ t.2), zero_mul]]
    by_cases hij : (i : ℕ) = (j : ℕ)
    exacts [((ite_eq_left hij).trans (ite_eq_right hip)).symm, (ite_eq_right hij).symm]
private lemma transpose_rectDiag_eq (m n : ℕ) (σ : ℕ → ℝ) : (rectDiag m n σ)ᵀ = rectDiag n m σ := by
  ext i j; rw [transpose_apply, rectDiag_apply, rectDiag_apply]; by_cases h : (j : ℕ) = (i : ℕ)
  exacts [by rw [ite_eq_left h, ite_eq_left h.symm, h],
    by rw [ite_eq_right h, ite_eq_right (Ne.symm h)]]
private lemma l2_opNorm_firstCols_le_one (m k : ℕ) : ‖firstCols m k‖ ≤ 1 := by
  have hmul : firstCols m k * (firstCols m k)ᵀ =
      diagonal fun i : Fin m ↦ if (i : ℕ) < k then (1 : ℝ) else 0 := by
    change rectDiag m k (fun _ ↦ 1) * (rectDiag m k fun _ ↦ 1)ᵀ = _
    rw [transpose_rectDiag_eq, rectDiag_mul_rectDiag_eq, rectDiag_self]; simp only [one_mul]
  have hsq : ‖(firstCols m k)ᵀ‖ * ‖(firstCols m k)ᵀ‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self (firstCols m k)ᵀ, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose, hmul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_; split_ifs <;> norm_num
  rw [l2_opNorm_transpose_eq] at hsq; nlinarith [norm_nonneg (firstCols m k)]
private lemma l2_opNorm_fullSVD_sigma_le {m n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X)
    (SY : Matrix.FullSVD m n) (hSY : SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ))) :
    ‖SY.sigmaMatrix‖ ≤ (toEuclideanLin (X * Aᵀ)).singularValues 0 := by
  have hSig : SY.sigmaMatrix = SY.Uᵀ * (SX.Uᵀ * (X * Aᵀ)) * SY.V := by
    calc SY.sigmaMatrix = (SY.Uᵀ * SY.U) * SY.sigmaMatrix * (SY.Vᵀ * SY.V) := by
          rw [isFullSVD_transpose_mul_U hSY, isFullSVD_transpose_mul_V hSY,
            Matrix.one_mul, Matrix.mul_one]
      _ = SY.Uᵀ * (SY.U * SY.sigmaMatrix * SY.Vᵀ) * SY.V := by simp only [Matrix.mul_assoc]
      _ = SY.Uᵀ * (SX.Uᵀ * (X * Aᵀ)) * SY.V := by rw [← isFullSVD_eq_mul hSY]
  rw [← l2_opNorm_eq_singularValues_zero (X * Aᵀ), hSig]
  have hU1 := l2_opNorm_transpose_eq SY.U ▸ l2_opNorm_le_one_of_transpose_mul_eq_one
    (isFullSVD_transpose_mul_U hSY)
  have hU2 := l2_opNorm_transpose_eq SX.U ▸ l2_opNorm_le_one_of_transpose_mul_eq_one
    (isFullSVD_transpose_mul_U hSX)
  have hV1 := l2_opNorm_le_one_of_mul_transpose_eq_one (isFullSVD_mul_transpose_V hSY)
  exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ((l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))).trans
    ((mul_le_mul (mul_le_mul hU1 (mul_le_mul hU2 le_rfl (norm_nonneg _) zero_le_one)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one) hV1 (norm_nonneg _)
      (by positivity)).trans_eq (by ring))

/-- Primary transposed SVD factor `SY.V * SY.sigmaMatrixᵀ * firstCols m k` has spectral norm
`≤ σ_0(X * Aᵀ)` and is unsaturated at dynamic range `R = σ_0(X * Aᵀ)`. -/
theorem isMatrixUnsaturated_lplr_primary_svd {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X)
    (SY : Matrix.FullSVD m n) (hSY : SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ))) (k : ℕ) :
    ‖SY.V * SY.sigmaMatrixᵀ * firstCols m k‖ ≤ (toEuclideanLin (X * Aᵀ)).singularValues 0 ∧
      IsMatrixUnsaturated ((toEuclideanLin (X * Aᵀ)).singularValues 0)
        (SY.V * SY.sigmaMatrixᵀ * firstCols m k) := by
  have hV := l2_opNorm_le_one_of_mul_transpose_eq_one (isFullSVD_mul_transpose_V hSY)
  have hI := l2_opNorm_firstCols_le_one m k
  have hS := l2_opNorm_transpose_eq SY.sigmaMatrix ▸
    l2_opNorm_fullSVD_sigma_le A X SX hSX SY hSY
  have hnorm : ‖SY.V * SY.sigmaMatrixᵀ * firstCols m k‖ ≤
      (toEuclideanLin (X * Aᵀ)).singularValues 0 :=
    ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul hV hS (norm_nonneg _) zero_le_one) hI
        (norm_nonneg _) (mul_nonneg zero_le_one
          ((toEuclideanLin (X * Aᵀ)).singularValues_nonneg 0))).trans_eq (by ring))
  exact ⟨hnorm, isMatrixUnsaturated_iff.mpr fun i j ↦ (abs_entry_le_l2_opNorm _ i j).trans hnorm⟩

/-- Choosing `R_L = σ_0(X * Aᵀ)` guarantees deterministic unsaturation of `lplrPrimaryFactor`. -/
theorem isMatrixUnsaturated_lplr_primary {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) :
    IsMatrixUnsaturated ((toEuclideanLin (X * Aᵀ)).singularValues 0) (lplrPrimaryFactor A X k) :=
  (isMatrixUnsaturated_lplr_primary_svd A X (Matrix.canonicalFullSVD X)
    (Matrix.isFullSVD_canonicalFullSVD X)
    (Matrix.canonicalFullSVD ((Matrix.canonicalFullSVD X).Uᵀ * (X * Aᵀ)))
    (Matrix.isFullSVD_canonicalFullSVD _) k).2

/-- Spectral-norm and unsaturation bound for `(firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ`
at `σ_0`. -/
theorem isMatrixUnsaturated_lplr_literal_primary {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X)
    (SY : Matrix.FullSVD m n) (hSY : SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ))) (k : ℕ) :
    ‖(firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ‖ ≤ (toEuclideanLin (X * Aᵀ)).singularValues 0 ∧
      IsMatrixUnsaturated ((toEuclideanLin (X * Aᵀ)).singularValues 0)
        ((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ) := by
  have hnorm : ‖(firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ‖ ≤
      (toEuclideanLin (X * Aᵀ)).singularValues 0 := by
    rw [← l2_opNorm_transpose_eq, show ((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ)ᵀ =
      SY.V * SY.sigmaMatrixᵀ * firstCols m k by simp only [transpose_mul, transpose_transpose,
        Matrix.mul_assoc]]
    exact (isMatrixUnsaturated_lplr_primary_svd A X SX hSX SY hSY k).1
  exact ⟨hnorm, isMatrixUnsaturated_iff.mpr fun i j ↦ (abs_entry_le_l2_opNorm _ i j).trans hnorm⟩

private lemma l2_opNorm_pinv_le_inv_minSingularValue {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (hpos : 0 < M.minSingularValue) : ‖M.pinv‖ ≤ (M.minSingularValue)⁻¹ := by
  let P : Matrix (Fin p) (Fin p) ℝ := M * M.pinv
  have hP1 : ‖P‖ ≤ 1 := by
    have hP2 : ‖P‖ * ‖P‖ = ‖P‖ := by
      rw [← l2_opNorm_conjTranspose_mul_self P, (isHermitian_mul_pinv M).eq]
      dsimp [P]; rw [← Matrix.mul_assoc, mul_pinv_mul_self]
    nlinarith [norm_nonneg P]
  rw [l2_opNorm_def]; let L_pinv := (toEuclideanLin (𝕜 := ℝ) (m := Fin q) (n := Fin p)).trans
    LinearMap.toContinuousLinearMap M.pinv
  let L_P := (toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin p)).trans
    LinearMap.toContinuousLinearMap P
  refine ContinuousLinearMap.opNorm_le_bound L_pinv (inv_nonneg.mpr hpos.le) fun y ↦ ?_
  have hcoerc := M.minSingularValue_mul_norm_le (L_pinv y)
  have hPy : ‖L_P y‖ ≤ ‖y‖ := (L_P.le_opNorm y).trans
    ((l2_opNorm_def P ▸ mul_le_mul_of_nonneg_right hP1 (norm_nonneg y)).trans_eq (one_mul _))
  rw [show M.toEuclideanLin (L_pinv y) = L_P y by
    change M.toEuclideanLin (M.pinv.toEuclideanLin y) = (M * M.pinv).toEuclideanLin y
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]] at hcoerc
  exact (le_inv_mul_iff₀ hpos).mpr (hcoerc.trans hPy)
private lemma pinv_smul_real_ne_zero {m d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (M : Matrix (Fin m) (Fin d) ℝ) : (c • M).pinv = c⁻¹ • M.pinv := by
  have h1 : (c • M) * (c⁻¹ • M.pinv) = M * M.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h2 : (c⁻¹ • M.pinv) * (c • M) = M.pinv * M := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [h1, Matrix.mul_smul, mul_pinv_mul_self],
    by rw [h2, Matrix.mul_smul, pinv_mul_self_mul_pinv],
    h1 ▸ isHermitian_mul_pinv M, h2 ▸ isHermitian_pinv_mul M⟩
private lemma scaledHessian_mul_pinv_eq_pinv_mul_self {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ)
    (hm : 0 < m) : scaledHessian X * (scaledHessian X).pinv = X.pinv * X := by
  let G := Xᵀ * X; let D := (1 - G * G.pinv) * Xᵀ
  have hc : (1 : ℝ) / (m : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hHH : scaledHessian X * (scaledHessian X).pinv = G * G.pinv := by
    rw [scaledHessian_def, pinv_smul_real_ne_zero hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  have hDD : Dᵀᴴ * Dᵀ = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose,
      show D * Dᵀ = ((1 - G * G.pinv) * G) * (1 - G * G.pinv)ᵀ by simp [D, G, Matrix.mul_assoc],
      Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have hGX_tr : G * G.pinv * Xᵀ = Xᵀ := (sub_eq_zero.mp <| by
    simpa [D, Matrix.sub_mul] using congrArg transpose (conjTranspose_mul_self_eq_zero.mp hDD)).symm
  have hGsymm : (G * G.pinv)ᵀ = G * G.pinv := by
    simpa [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv G).eq
  have hXG : X * (G * G.pinv) = X := by
    simpa [transpose_mul, hGsymm] using congrArg transpose hGX_tr
  have hXsymm : (X.pinv * X)ᵀ = X.pinv * X := by
    simpa [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul X).eq
  have hXXt : X.pinv * X * Xᵀ = Xᵀ := by
    simpa [transpose_mul, hXsymm, Matrix.mul_assoc] using congrArg transpose (mul_pinv_mul_self X)
  rw [hHH, ← show X.pinv * X * (G * G.pinv) = G * G.pinv by
    rw [show X.pinv * X * (G * G.pinv) = ((X.pinv * X * Xᵀ) * X) * G.pinv by
      simp [G, Matrix.mul_assoc], hXXt], Matrix.mul_assoc X.pinv X, hXG]
private lemma minSingularValue_lplrPrimaryFactor {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (lplrPrimaryFactor A X k).minSingularValue =
      (toEuclideanLin (X * Aᵀ)).singularValues (k - 1) := by
  let SX := Matrix.canonicalFullSVD X; let hSX := Matrix.isFullSVD_canonicalFullSVD X
  let SY := Matrix.canonicalFullSVD (SX.Uᵀ * (X * Aᵀ))
  let hSY := Matrix.isFullSVD_canonicalFullSVD (SX.Uᵀ * (X * Aᵀ))
  let σ := (toEuclideanLin (X * Aᵀ)).singularValues
  have hUt_unit : SX.Uᵀ ∈ unitaryGroup (Fin m) ℝ := mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using isFullSVD_transpose_mul_U hSX)
  have hσY : (toEuclideanLin (SX.Uᵀ * (X * Aᵀ))).singularValues = σ :=
    singularValues_toEuclideanLin_unitary_mul (X * Aᵀ) ⟨SX.Uᵀ, hUt_unit⟩
  have hV_unit : SY.V ∈ unitaryGroup (Fin n) ℝ := mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using isFullSVD_mul_transpose_V hSY)
  let M : Matrix (Fin n) (Fin k) ℝ := SY.sigmaMatrixᵀ * firstCols m k
  have hL_sv : (toEuclideanLin (lplrPrimaryFactor A X k)).singularValues =
      (toEuclideanLin M).singularValues := by
    rw [show lplrPrimaryFactor A X k = SY.V * M by
      rw [lplrPrimaryFactor_def]; simp only [SX, SY, M, Matrix.mul_assoc]]
    exact singularValues_toEuclideanLin_unitary_mul M ⟨SY.V, hV_unit⟩
  let D : Matrix (Fin k) (Fin k) ℝ := diagonal fun j : Fin k ↦ σ j
  have hMtM : Mᵀ * M = Dᵀ * D := by
    rw [show M = rectDiag n m σ * rectDiag m k (fun _ ↦ 1) by
        dsimp [M]; rw [isFullSVD_sigmaMatrix_eq hSY, hσY, transpose_rectDiag_eq]; rfl,
      rectDiag_mul_rectDiag_eq, transpose_rectDiag_eq, rectDiag_mul_rectDiag_eq, rectDiag_self,
      show Dᵀ * D = diagonal fun j : Fin k ↦ σ j * σ j by
        dsimp [D]; rw [diagonal_transpose, diagonal_mul_diagonal]]
    congr 1; funext j; simp only [j.2.trans_le hkm, ↓reduceIte, mul_one]; split_ifs with hjn
    · rfl
    · have h0 : σ j = 0 := (toEuclideanLin (X * Aᵀ)).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using not_lt.mp hjn); simp [h0]
  have hsq {p : ℕ} (B : Matrix (Fin p) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
      ‖B.toEuclideanLin v‖ ^ 2 = ⟪v, (Bᵀ * B).toEuclideanLin v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hMD_norm (v : EuclideanSpace ℝ (Fin k)) : ‖M.toEuclideanLin v‖ = ‖D.toEuclideanLin v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hsq M v, hsq D v, hMtM])
  have hanti : Antitone fun j : Fin k ↦ ‖σ j‖ := fun a b hab ↦ by
    dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ((toEuclideanLin (X * Aᵀ)).singularValues_nonneg _),
      abs_of_nonneg ((toEuclideanLin (X * Aᵀ)).singularValues_nonneg _)]
    exact (toEuclideanLin (X * Aᵀ)).singularValues_antitone hab
  let idx : Fin k := ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
  rw [minSingularValue_def, Fintype.card_fin, hL_sv,
    LinearMap.singularValues_eq_of_norm_apply_eq hMD_norm]
  change (toEuclideanLin D).singularValues idx = σ idx; rw [toEuclideanLin_eq_toLin_orthonormal]
  have hdiag := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) ℝ)
    (fun j : Fin k ↦ σ j) (Equiv.refl _) hanti idx
  rwa [Equiv.refl_apply, Real.norm_eq_abs,
    abs_of_nonneg ((toEuclideanLin (X * Aᵀ)).singularValues_nonneg _)] at hdiag
private lemma b2_bit_budget_bounds {n k : ℕ} (hk1 : 1 ≤ k) {σ_1 σ_k K : ℝ}
    (hσ_k : 0 < σ_k) (hσk_le_σ1 : σ_k ≤ σ_1) {B_L : ℕ}
    (hB_L : Real.logb 2 ((4 * 36 * σ_1 / (σ_k * Real.log 2)) *
      (Real.sqrt n + Real.sqrt k + Real.sqrt K)) ≤ (B_L : ℝ)) :
    1 ≤ B_L ∧ ((4 * 36 * σ_1 / (σ_k * Real.log 2)) *
      (Real.sqrt n + Real.sqrt k + Real.sqrt K)) / 2 ≤ (2 : ℝ) ^ B_L - 1 ∧
      (n : ℝ) ≤ ((2 : ℝ) ^ B_L - 1) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := Real.log_two_lt_d9.trans_le (by norm_num)
  let S := Real.sqrt n + Real.sqrt k + Real.sqrt K; let M := (4 * 36 * σ_1 / (σ_k * Real.log 2)) * S
  have hk_one : (1 : ℝ) ≤ Real.sqrt k := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hS_ge : Real.sqrt n + 1 ≤ S := by dsimp [S]; linarith [Real.sqrt_nonneg K]
  have hcoeff : 144 ≤ 4 * 36 * σ_1 / (σ_k * Real.log 2) :=
    (by rw [le_div_iff₀ hlog2_pos]; linarith : (144 : ℝ) ≤ 144 / Real.log 2).trans
      ((by ring : (144 / Real.log 2) * (σ_1 / σ_k) = 4 * 36 * σ_1 / (σ_k * Real.log 2)) ▸
        le_mul_of_one_le_right (by positivity) ((one_le_div hσ_k).mpr hσk_le_σ1))
  have hM_ge : 144 * (Real.sqrt n + 1) ≤ M :=
    mul_le_mul hcoeff hS_ge (by positivity) (by positivity)
  have hn_nn := Real.sqrt_nonneg n
  have h2pow : M ≤ (2 : ℝ) ^ B_L := Real.rpow_natCast (2 : ℝ) B_L ▸
    (Real.logb_le_iff_le_rpow (by norm_num) (by nlinarith)).mp hB_L
  have hBL1 : 1 ≤ B_L := by by_contra h0; rw [show B_L = 0 by omega, pow_zero] at h2pow; nlinarith
  refine ⟨hBL1, by change M / 2 ≤ _; linarith,
    Real.sq_sqrt (Nat.cast_nonneg n) ▸ pow_le_pow_left₀ hn_nn (by linarith) 2⟩
private lemma logb_add_one_bit_budget {T : ℝ} (hT : 0 < T) {B : ℕ}
    (hB : Real.logb 2 (T + 1) ≤ (B : ℝ)) : 1 ≤ B ∧ T ^ 2 ≤ ((2 : ℝ) ^ B - 1) ^ 2 := by
  have hpow : T + 1 ≤ (2 : ℝ) ^ B := Real.rpow_natCast (2 : ℝ) B ▸
    (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mp hB
  have hB1 : 1 ≤ B := by by_contra h0; rw [show B = 0 by omega, pow_zero] at hpow; linarith
  exact ⟨hB1, pow_le_pow_left₀ hT.le (by linarith) 2⟩

/-- High-probability unsaturation of the secondary least-squares factor quantizer (`C = 36`). -/
theorem measureReal_unsaturated_lplr_secondary_ge {n d m k : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam_min : 0 < (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)
    (hσ_k : 0 < (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)) {ε : ℝ} (hε : 0 < ε) {B_L : ℕ}
    (hB_L : Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
        ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) * Real.log 2)) * (Real.sqrt n +
        Real.sqrt k + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / ε)))) ≤
      (B_L : ℝ)) :
    let lam_min_pos := (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
    let σ_1 := (toEuclideanLin (X * Aᵀ)).singularValues 0
    let σ_k := (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)
    let R_R := 2 * σ_1 / (σ_k * Real.sqrt ((m : ℝ) * lam_min_pos))
    1 - 0.25 * ε / Matrix.frobNorm (X * Aᵀ) ^ 2 ≤
      (uniformMatrixMeasure (Fin n) (Fin k)).real
        {U_L | IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X)
          (ditheredMatrixQuantize σ_1 B_L (lplrPrimaryFactor A X k) U_L))} := by
  intro lam_min_pos σ_1 σ_k R_R; have hm_pos : 0 < m := by omega
  have hσk_le_σ1 : σ_k ≤ σ_1 := (toEuclideanLin (X * Aᵀ)).singularValues_antitone (Nat.zero_le _)
  have hσ1_pos : 0 < σ_1 := hσ_k.trans_le hσk_le_σ1; have hσk_ne : σ_k ≠ 0 := hσ_k.ne'
  let F := Matrix.frobNorm (X * Aᵀ)
  have hσ1_le_F : σ_1 ≤ F := by
    dsimp only [σ_1]; rw [← l2_opNorm_eq_singularValues_zero (X * Aᵀ)]
    simpa only [F, Matrix.frobNorm_def, Real.norm_eq_abs, sq_abs] using
      (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul (X * Aᵀ)).1
  have hF2_pos : 0 < F ^ 2 := sq_pos_of_pos (hσ1_pos.trans_le hσ1_le_F)
  by_cases hbig : 8 * F ^ 2 / ε ≤ 1
  · have hge2 : 2 ≤ 0.25 * ε / F ^ 2 := by
      rw [le_div_iff₀ hF2_pos]; linarith [(div_le_one hε).mp hbig]
    exact (by linarith : 1 - 0.25 * ε / F ^ 2 ≤ 0).trans measureReal_nonneg
  · push Not at hbig; obtain ⟨hBL1, h2sub, _⟩ := b2_bit_budget_bounds hk1 hσ_k hσk_le_σ1 hB_L
    let t := Real.sqrt (Real.log (8 * F ^ 2 / ε)); let S := Real.sqrt n + Real.sqrt k + t
    let M := (4 * 36 * σ_1 / (σ_k * Real.log 2)) * S; let L_star := lplrPrimaryFactor A X k
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL_unsat : IsMatrixUnsaturated σ_1 L_star := isMatrixUnsaturated_lplr_primary A X k
    let E := ditheredMatrixError σ_1 B_L L_star
    have hprob := spectral_norm_bounded_subgaussian_matrix_prob_ge
      (P := uniformMatrixMeasure (Fin n) (Fin k)) (iIndepFun_ditheredMatrixError σ_1 B_L L_star)
      (fun i j ↦ (Matrix.measurable_apply.comp
        (measurable_ditheredMatrixError σ_1 B_L L_star)).aestronglyMeasurable)
      (fun i j ↦ integral_ditheredMatrixError_eq_zero hσ1_pos.le hBL1 hL_unsat i j)
      (quantizerResolution_nonneg hσ1_pos.le hBL1)
      (fun i j ↦ (ae_abs_ditheredMatrixError_le hσ1_pos.le hBL1 hL_unsat).mono fun _ h ↦ h i j)
      (t := t) (Real.sqrt_nonneg _)
    rw [show 2 * Real.exp (-t ^ 2) = 0.25 * ε / F ^ 2 by
      rw [Real.sq_sqrt (Real.log_pos hbig).le, Real.exp_neg,
        Real.exp_log (div_pos (by positivity) hε), inv_div]; ring] at hprob
    have hthresh : 18 * (quantizerResolution σ_1 B_L / Real.log 2) * S ≤ σ_k / 2 := by
      rw [quantizerResolution_def]
      have hden_pos : 0 < ((2 : ℝ) ^ B_L - 1) * Real.log 2 :=
        mul_pos (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hBL1]) hlog2_pos
      rw [show 18 * (2 * σ_1 / ((2 : ℝ) ^ B_L - 1) / Real.log 2) * S =
        (36 * σ_1 * S) / (((2 : ℝ) ^ B_L - 1) * Real.log 2) by rw [div_div]; ring,
        div_le_iff₀ hden_pos]
      exact (show (σ_k / 2) * ((M / 2) * Real.log 2) = 36 * σ_1 * S by
        dsimp only [M]; field_simp [hlog2_pos.ne', hσk_ne]; ring) ▸
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2sub hlog2_pos.le) (by positivity)
    have hAH_le : ‖A * scaledHessian X * (scaledHessian X).pinv‖ ≤
        σ_1 / Real.sqrt ((m : ℝ) * lam_min_pos) := by
      have hm_lam : (m : ℝ) * lam_min_pos = (toEuclideanLin X).singularValues (m - 1) ^ 2 := by
        dsimp [lam_min_pos]; rw [eigenvalues₀_rowGram_eq_singularValues_sq X hm_pos (by omega)]
        field_simp [(Nat.cast_ne_zero.mpr hm_pos.ne' : (m : ℝ) ≠ 0)]
      have hXt_sv : Xᵀ.minSingularValue = Real.sqrt ((m : ℝ) * lam_min_pos) := by
        rw [minSingularValue_def, Fintype.card_fin, hm_lam,
          Real.sqrt_sq ((toEuclideanLin X).singularValues_nonneg _),
          ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
          LinearMap.singularValues_adjoint]
      have hXt_pinv : ‖Xᵀ.pinv‖ ≤ (Real.sqrt ((m : ℝ) * lam_min_pos))⁻¹ :=
        hXt_sv ▸ l2_opNorm_pinv_le_inv_minSingularValue Xᵀ
          (hXt_sv ▸ Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hm_pos) hlam_min))
      rw [Matrix.mul_assoc A, scaledHessian_mul_pinv_eq_pinv_mul_self X hm_pos,
        show X.pinv * X = Xᵀ * (X.pinv)ᵀ by simpa [conjTranspose_eq_transpose_of_trivial,
          transpose_mul] using (isHermitian_pinv_mul X).eq.symm,
        show (X.pinv)ᵀ = Xᵀ.pinv by simpa [conjTranspose_eq_transpose_of_trivial] using
          (pinv_conjTranspose X).symm,
        ← Matrix.mul_assoc A Xᵀ, show A * Xᵀ = (X * Aᵀ)ᵀ by simp [transpose_mul], div_eq_mul_inv]
      exact (l2_opNorm_mul _ _).trans <| by
        rw [l2_opNorm_transpose_eq, l2_opNorm_eq_singularValues_zero]
        exact mul_le_mul_of_nonneg_left hXt_pinv hσ1_pos.le
    refine hprob.trans (measureReal_mono fun U_L hUL ↦ ?_)
    have hE_le : ‖E U_L‖ ≤ σ_k / 2 := hUL.trans hthresh
    let L_0 := ditheredMatrixQuantize σ_1 B_L L_star U_L
    have hL0_sv : σ_k / 2 ≤ L_0.minSingularValue := by
      have hweyl := minSingularValue_add_ge L_star (E U_L)
      rw [← ditheredMatrixQuantize_eq_add_error σ_1 B_L L_star U_L,
        minSingularValue_lplrPrimaryFactor A X hk1 hkm] at hweyl
      exact (by linarith : σ_k / 2 ≤ σ_k - ‖E U_L‖).trans hweyl
    have hL0_pinv : ‖L_0.pinv‖ ≤ 2 / σ_k :=
      (l2_opNorm_pinv_le_inv_minSingularValue L_0 ((half_pos hσ_k).trans_le hL0_sv)).trans
        ((inv_anti₀ (half_pos hσ_k) hL0_sv).trans_eq (by ring))
    have hR_norm : ‖rightFactorUpdate A (scaledHessian X) L_0‖ ≤ R_R := by
      rw [rightFactorUpdate_def, show L_0.pinv * A * scaledHessian X * (scaledHessian X).pinv =
        L_0.pinv * (A * scaledHessian X * (scaledHessian X).pinv) by simp only [Matrix.mul_assoc]]
      exact (l2_opNorm_mul _ _).trans ((mul_le_mul hL0_pinv hAH_le (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp [R_R]; ring))
    exact isMatrixUnsaturated_iff.mpr fun i j ↦ (abs_entry_le_l2_opNorm _ i j).trans hR_norm

/-! ### 4. Expected approximation error upper bound for `LPLRFactorize` -/

private lemma rStar_mul_transpose_orthogonal {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) (hkm : k ≤ m)
    (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X)
    (SY : Matrix.FullSVD m n) (hSY : SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ)))
    (hX_sv : ∀ i : Fin m, (toEuclideanLin X).singularValues i ≠ 0) :
    let SigmaM := SX.sigmaMatrix * firstCols d m
    let R_star := (firstCols m k)ᵀ * SY.Uᵀ * SigmaM⁻¹ * (firstCols d m)ᵀ * SX.Vᵀ
    (R_star * Xᵀ) * (R_star * Xᵀ)ᵀ = 1 := by
  intro SigmaM R_star
  have hSig_diag : SigmaM = diagonal fun i : Fin m ↦ (toEuclideanLin X).singularValues i := by
    change SX.sigmaMatrix * rectDiag d m (fun _ ↦ 1) = _
    rw [isFullSVD_sigmaMatrix_eq hSX, rectDiag_mul_rectDiag_eq, rectDiag_self]
    congr 1; funext i; exact (ite_eq_left (i.2.trans_le hm)).trans (mul_one _)
  have hSig_eq : SX.sigmaMatrix = SigmaM * (firstCols d m)ᵀ := by
    rw [hSig_diag, isFullSVD_sigmaMatrix_eq hSX]; ext i c
    rw [diagonal_mul, rectDiag_apply, transpose_apply, firstCols_apply]
    by_cases h : (c : ℕ) = (i : ℕ)
    exacts [by rw [ite_eq_left h, ite_eq_left h.symm, mul_one],
      by rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]]
  have hSdet : IsUnit SigmaM.det := by
    rw [hSig_diag, det_diagonal]; exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hX_sv i)
  have hSt : SigmaMᵀ = SigmaM := by rw [hSig_diag, diagonal_transpose]
  have hXt : Xᵀ = SX.V * firstCols d m * SigmaM * SX.Uᵀ :=
    (congrArg transpose (isFullSVD_eq_mul hSX)).trans <| by
      rw [hSig_eq]; simp only [transpose_mul, transpose_transpose, hSt, Matrix.mul_assoc]
  have hRXt : R_star * Xᵀ = (firstCols m k)ᵀ * SY.Uᵀ * SX.Uᵀ := by
    have hV : (firstCols d m)ᵀ * (SX.Vᵀ * SX.V) * firstCols d m = 1 := by
      rw [isFullSVD_transpose_mul_V hSX, Matrix.mul_one, transpose_firstCols_mul_firstCols hm]
    calc R_star * Xᵀ = (firstCols m k)ᵀ * SY.Uᵀ * SigmaM⁻¹ *
          ((firstCols d m)ᵀ * (SX.Vᵀ * SX.V) * firstCols d m) * SigmaM * SX.Uᵀ := by
            rw [hXt]; dsimp [R_star]; simp only [Matrix.mul_assoc]
      _ = (firstCols m k)ᵀ * SY.Uᵀ * (SigmaM⁻¹ * SigmaM) * SX.Uᵀ := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (firstCols m k)ᵀ * SY.Uᵀ * SX.Uᵀ := by rw [nonsing_inv_mul _ hSdet, Matrix.mul_one]
  calc (R_star * Xᵀ) * (R_star * Xᵀ)ᵀ
      = (firstCols m k)ᵀ * SY.Uᵀ * (SX.Uᵀ * SX.U) * SY.U * firstCols m k := by
          rw [hRXt]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = 1 := by rw [isFullSVD_transpose_mul_U hSX, Matrix.mul_one,
          Matrix.mul_assoc (firstCols m k)ᵀ SY.Uᵀ, isFullSVD_transpose_mul_U hSY, Matrix.mul_one,
          transpose_firstCols_mul_firstCols hkm]

private lemma exists_rStar_orthogonal_and_lplrPrimaryFactor_residual {n d m k : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) (hkm : k ≤ m)
    (hrankX : X.rank = m) (hX_sv : ∀ i : Fin m, (toEuclideanLin X).singularValues i ≠ 0) :
    ‖lplrPrimaryFactor A X k‖ ≤ (toEuclideanLin (X * Aᵀ)).singularValues 0 ∧
      ∃ R_star : Matrix (Fin k) (Fin d) ℝ,
        (R_star * Xᵀ) * (R_star * Xᵀ)ᵀ = 1 ∧
        Matrix.frobNorm ((lplrPrimaryFactor A X k * R_star - A) * Xᵀ) ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
            (toEuclideanLin (X * Aᵀ)).singularValues i ^ 2 := by
  let SX := Matrix.canonicalFullSVD X
  have hSX : SX.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  let SY := Matrix.canonicalFullSVD (SX.Uᵀ * (X * Aᵀ))
  have hSY : SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ)) := Matrix.isFullSVD_canonicalFullSVD _
  have hL : lplrPrimaryFactor A X k = SY.V * SY.sigmaMatrixᵀ * firstCols m k :=
    lplrPrimaryFactor_def A X k
  refine ⟨hL ▸ (isMatrixUnsaturated_lplr_primary_svd A X SX hSX SY hSY k).1,
    (firstCols m k)ᵀ * SY.Uᵀ * (SX.sigmaMatrix * firstCols d m)⁻¹ * (firstCols d m)ᵀ * SX.Vᵀ,
    rStar_mul_transpose_orthogonal A X hm hkm SX hSX SY hSY hX_sv, ?_⟩
  rw [hL]; exact (rank_constrained_regression_right_le A X hm hrankX SX hSX SY hSY k).2.1

/-- Expected approximation error upper bound for `lplrFactorize` across arbitrary inner refinement
iterations `T_in : ℕ` (`C = 36`). -/
theorem integral_lplrObjective_lplrFactorize_le {n d m k : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (hm : m ≤ d) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam_min : 0 < (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)
    (hσ_k : 0 < (toEuclideanLin (X * Aᵀ)).singularValues (k - 1))
    {ε : ℝ} (hε : 0 < ε) {B_L B_R : ℕ} (T_in : ℕ)
    (hB_L : max (Real.logb 2 (2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 *
        Real.sqrt (((n * k : ℝ) / ε) * ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩ / (posSemidef_rowGram X).isHermitian.eigenvalues₀
          ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) + 1))
      (Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
        ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) * Real.log 2)) * (Real.sqrt n +
        Real.sqrt k + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / ε))))) ≤
      (B_L : ℝ))
    (hB_R : Real.logb 2 (4 * ((toEuclideanLin (X * Aᵀ)).singularValues 0 ^ 2 /
        (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)) * Real.sqrt (((k * d : ℝ) / ε) *
          ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ / (posSemidef_rowGram X).isHermitian.eigenvalues₀
            ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) + 1) ≤ (B_R : ℝ)) :
    let lam_min_pos := (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
    let σ_1 := (toEuclideanLin (X * Aᵀ)).singularValues 0
    let σ_k := (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)
    let R_R := 2 * σ_1 / (σ_k * Real.sqrt ((m : ℝ) * lam_min_pos))
    ∫ ω, (let out := lplrFactorize A X k σ_1 B_L R_R B_R T_in ω.1.1 ω.1.2 ω.2
      lplrObjective A X out.1 out.2) ∂lplrDitherMeasure n d k T_in ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
        (toEuclideanLin (X * Aᵀ)).singularValues i ^ 2) + ε := by
  intro lam_min_pos σ_1 σ_k R_R; have ⟨hm_pos, hd_pos⟩ : 0 < m ∧ 0 < d := ⟨by omega, by omega⟩
  have hn_pos : 0 < n := by
    by_contra hn0; exact hσ_k.ne' ((toEuclideanLin (X * Aᵀ)).singularValues_of_finrank_le
      (by simp [finrank_euclideanSpace, show n = 0 by omega]))
  let f_out : FactorPair n k d × InnerDither n k d T_in → ℝ := fun ω ↦
    let out := lplrFactorize A X k σ_1 B_L R_R B_R T_in ω.1.1 ω.1.2 ω.2
    lplrObjective A X out.1 out.2
  let f_obj : FactorPair n k d → ℝ := fun p ↦
    let out := lplrFactorizeInit A X k σ_1 B_L R_R B_R p.1 p.2; lplrObjective A X out.1 out.2
  have hout_int : Integrable f_out (lplrDitherMeasure n d k T_in) :=
    integrable_comp_of_finite_range (measurable_lplrFactorize A X k σ_1 B_L R_R B_R T_in)
      (lplrFactorize_range_finite A X k σ_1 B_L R_R B_R T_in) fun q ↦ lplrObjective A X q.1 q.2
  have hinit_int : Integrable (fun ω : FactorPair n k d × InnerDither n k d T_in ↦ f_obj ω.1)
      (lplrDitherMeasure n d k T_in) := integrable_comp_of_finite_range
    ((measurable_lplrFactorizeInit A X k σ_1 B_L R_R B_R).comp measurable_fst)
    ((lplrFactorizeInit_range_finite A X k σ_1 B_L R_R B_R).subset
      (Set.range_comp_subset_range Prod.fst _)) fun q ↦ lplrObjective A X q.1 q.2
  have hstep0 : (∫ ω, f_out ω ∂lplrDitherMeasure n d k T_in) ≤
      ∫ p, f_obj p ∂lplrInitMeasure n d k :=
    (integral_mono hout_int hinit_int fun ω ↦
      lplrObjective_lplrFactorize_le_init A X k σ_1 B_L R_R B_R T_in ω.1.1 ω.1.2 ω.2).trans_eq <| by
      rw [lplrDitherMeasure_def] at hinit_int ⊢; rw [integral_prod _ hinit_int]
      simp [integral_const]
  refine hstep0.trans ?_
  have hσk_le_σ1 : σ_k ≤ σ_1 := (toEuclideanLin (X * Aᵀ)).singularValues_antitone (Nat.zero_le _)
  have hσ1_pos : 0 < σ_1 := hσ_k.trans_le hσk_le_σ1; have hlam_ne : lam_min_pos ≠ 0 := hlam_min.ne'
  have hσk_ne : σ_k ≠ 0 := hσ_k.ne'; have hσ1_ne : σ_1 ≠ 0 := hσ1_pos.ne'
  let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
    ⟨0, by rw [Fintype.card_fin]; omega⟩
  have hlam_le : lam_min_pos ≤ lam_max := by
    dsimp [lam_min_pos, lam_max]; rw [eigenvalues₀_rowGram_eq_scaledHessian X hm (by omega)]
    exact (posSemidef_scaledHessian X).isHermitian.eigenvalues₀_antitone (Nat.zero_le _)
  have hlam_max_pos : 0 < lam_max := hlam_min.trans_le hlam_le
  have hκ_ge_one : 1 ≤ lam_max / lam_min_pos := (one_le_div hlam_min).mpr hlam_le
  have hm_lam_max : ‖Xᵀ‖ ^ 2 = (m : ℝ) * lam_max := by
    dsimp [lam_max]; rw [eigenvalues₀_scaledHessian_eq_singularValues_sq X hm_pos hd_pos,
      l2_opNorm_transpose_eq, l2_opNorm_eq_singularValues_zero]
    field_simp [(Nat.cast_ne_zero.mpr hm_pos.ne' : (m : ℝ) ≠ 0)]
  have hX_sv_pos (i : Fin m) : 0 < (toEuclideanLin X).singularValues i := by
    have heq := eigenvalues₀_rowGram_eq_singularValues_sq X hm_pos (by omega : m - 1 < m)
    have hsq_pos : 0 < (toEuclideanLin X).singularValues (m - 1) ^ 2 :=
      pos_of_mul_pos_right (heq ▸ hlam_min) (by positivity)
    exact (lt_of_le_of_ne ((toEuclideanLin X).singularValues_nonneg _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos).trans_le
      ((toEuclideanLin X).singularValues_antitone (by omega))
  have hrankX : X.rank = m := le_antisymm
    (X.rank_le_card_height.trans_eq (Fintype.card_fin m)) <| by
      by_contra hlt; have hle : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) ≤ m - 1 := by
        rw [← rank_eq_finrank_range_toEuclideanLin]; omega
      exact (hX_sv_pos ⟨m - 1, by omega⟩).ne'
        ((X.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range).mpr hle)
  have hRR_pos : 0 < R_R := by dsimp [R_R]; positivity
  obtain ⟨hBL1, _, hn_le_BL⟩ := b2_bit_budget_bounds hk1 hσ_k hσk_le_σ1 (le_of_max_le_right hB_L)
  obtain ⟨_, hB1_sq⟩ := logb_add_one_bit_budget
    (T := 2 * σ_1 * Real.sqrt (((n * k : ℝ) / ε) * (lam_max / lam_min_pos))) (by positivity)
    (le_of_max_le_left hB_L)
  obtain ⟨hBR1, hBR_sq⟩ := logb_add_one_bit_budget
    (T := 4 * (σ_1 ^ 2 / σ_k) * Real.sqrt (((k * d : ℝ) / ε) * (lam_max / lam_min_pos)))
    (by positivity) hB_R
  have hBL_den_pos : 0 < ((2 : ℝ) ^ B_L - 1) ^ 2 :=
    sq_pos_of_pos (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hBL1])
  have hBR_den_pos : 0 < ((2 : ℝ) ^ B_R - 1) ^ 2 :=
    sq_pos_of_pos (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hBR1])
  let L_star := lplrPrimaryFactor A X k; let L_0 := ditheredMatrixQuantize σ_1 B_L L_star
  have hL_unsat : IsMatrixUnsaturated σ_1 L_star := isMatrixUnsaturated_lplr_primary A X k
  obtain ⟨hLstar_op, R_star, hRXt_orth, hAstar_val⟩ :=
    exists_rStar_orthogonal_and_lplrPrimaryFactor_residual A X hm hkm hrankX fun i ↦
      (hX_sv_pos i).ne'
  let μ_L := uniformMatrixMeasure (Fin n) (Fin k); let μ_R := uniformMatrixMeasure (Fin k) (Fin d)
  let G : Set (Matrix (Fin n) (Fin k) ℝ) :=
    {U_L | IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X) (L_0 U_L))}
  have hG_meas : MeasurableSet G := measurableSet_unsaturated_secondary A X σ_1 B_L R_R L_star
  let F := Matrix.frobNorm (X * Aᵀ)
  let c_R := (m : ℝ) * lam_max * (d : ℝ) * (quantizerResolution R_R B_R ^ 2 / 4)
  have hcR_nn : 0 ≤ c_R := by dsimp [c_R]; exact mul_nonneg (by positivity) (by positivity)
  have hf_int : Integrable f_obj (μ_L.prod μ_R) :=
    integrable_comp_of_finite_range (measurable_lplrFactorizeInit A X k σ_1 B_L R_R B_R)
      (lplrFactorizeInit_range_finite A X k σ_1 B_L R_R B_R) fun q ↦ lplrObjective A X q.1 q.2
  rw [lplrInitMeasure_def, integral_prod f_obj hf_int]
  have hinner_le (U_L : Matrix (Fin n) (Fin k) ℝ) : (∫ U_R, f_obj (U_L, U_R) ∂μ_R) ≤
      lplrObjective A X (L_0 U_L) R_star + c_R * Matrix.frobNorm (L_0 U_L) ^ 2 +
        Gᶜ.indicator (fun _ ↦ F ^ 2) U_L := by
    by_cases hUL : U_L ∈ G
    · have hcond : IsMatrixUnsaturated σ_1 L_star ∧
          IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X) (L_0 U_L)) :=
        ⟨hL_unsat, hUL⟩
      rw [show (fun U_R ↦ f_obj (U_L, U_R)) = fun U_R ↦ Matrix.frobNorm ((L_0 U_L *
          ditheredMatrixQuantize R_R B_R (rightFactorUpdate A (scaledHessian X) (L_0 U_L))
            U_R - A) * Xᵀ) ^ 2 by
        funext U_R; dsimp [f_obj, L_0, L_star]; rw [lplrFactorizeInit_def, lplrObjective_def]
        dsimp only; rw [ite_eq_left hcond],
        Set.indicator_of_notMem (show U_L ∉ Gᶜ from fun h ↦ h hUL), add_zero,
        integral_frobeniusNorm_mul_ditheredMatrixQuantize_sub_mul_sq hRR_pos.le hBR1 hUL]
      have hT1 := lplrObjective_def A X (L_0 U_L) R_star ▸
        (rightFactorUpdate_isLeast A X (L_0 U_L) hm_pos).2 R_star
      let R_u := rightFactorUpdate A (scaledHessian X) (L_0 U_L)
      let E_R := ditheredMatrixError R_R B_R R_u
      have hER_int := integrable_comp_ditheredMatrixError (μ := μ_R) R_R B_R R_u fun E ↦
        Matrix.frobNorm (L_0 U_L * E * Xᵀ) ^ 2
      have hLE_int := (integrable_comp_ditheredMatrixError (μ := μ_R) R_R B_R R_u fun E ↦
        Matrix.frobNorm (L_0 U_L * E) ^ 2).const_mul (‖Xᵀ‖ ^ 2)
      have hT2 : (∫ U_R, Matrix.frobNorm (L_0 U_L * E_R U_R * Xᵀ) ^ 2 ∂μ_R) ≤
          c_R * Matrix.frobNorm (L_0 U_L) ^ 2 := by
        calc (∫ U_R, Matrix.frobNorm (L_0 U_L * E_R U_R * Xᵀ) ^ 2 ∂μ_R)
            ≤ ∫ U_R, ‖Xᵀ‖ ^ 2 * Matrix.frobNorm (L_0 U_L * E_R U_R) ^ 2 ∂μ_R :=
              integral_mono hER_int hLE_int fun U_R ↦
                frobeniusNorm_mul_sq_le_opNorm_sq_mul_frobeniusNorm_sq Xᵀ (L_0 U_L * E_R U_R)
          _ = ((m : ℝ) * lam_max) * ∫ U_R, Matrix.frobNorm (L_0 U_L * E_R U_R) ^ 2 ∂μ_R := by
              rw [integral_const_mul, hm_lam_max]
          _ ≤ ((m : ℝ) * lam_max) * ((d : ℝ) * (quantizerResolution R_R B_R ^ 2 / 4) *
                Matrix.frobNorm (L_0 U_L) ^ 2) :=
              mul_le_mul_of_nonneg_left (by simpa [Fintype.card_fin] using
                integral_frobeniusNorm_mul_ditheredMatrixError_sq_le hRR_pos.le hBR1 hUL (L_0 U_L))
                (by positivity)
          _ = c_R * Matrix.frobNorm (L_0 U_L) ^ 2 := by dsimp only [c_R]; ring
      exact add_le_add hT1 hT2
    · have hcond : ¬ (IsMatrixUnsaturated σ_1 L_star ∧
          IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X) (L_0 U_L))) :=
        fun h ↦ hUL h.2
      rw [show (fun U_R ↦ f_obj (U_L, U_R)) = fun _ ↦ F ^ 2 by
        funext U_R; dsimp [f_obj, L_0, L_star]; rw [lplrFactorizeInit_def, ite_eq_right hcond,
          lplrObjective_def, show ((0 : Matrix (Fin n) (Fin k) ℝ) * (0 : Matrix (Fin k) (Fin d) ℝ) -
            A) * Xᵀ = -(X * Aᵀ)ᵀ by rw [Matrix.zero_mul, zero_sub, Matrix.neg_mul, transpose_mul,
              transpose_transpose], frobNorm_neg, Matrix.frobNorm_transpose],
        integral_const, probReal_univ, one_smul, Set.indicator_of_mem (Set.mem_compl hUL)]
      have hnn1 : 0 ≤ lplrObjective A X (L_0 U_L) R_star := by rw [lplrObjective_def]; positivity
      exact le_add_of_nonneg_left (add_nonneg hnn1 (mul_nonneg hcR_nn (sq_nonneg _)))
  have hL0_meas := measurable_ditheredMatrixQuantize σ_1 B_L L_star
  have hL0_fin := range_ditheredMatrixQuantize_finite σ_1 B_L L_star
  have hg_int : Integrable (fun U_L ↦ ∫ U_R, f_obj (U_L, U_R) ∂μ_R) μ_L :=
    hf_int.integral_prod_left
  have h1_int : Integrable (fun U_L ↦ lplrObjective A X (L_0 U_L) R_star) μ_L :=
    integrable_comp_of_finite_range hL0_meas hL0_fin fun M ↦ lplrObjective A X M R_star
  have h2_int : Integrable (fun U_L ↦ c_R * Matrix.frobNorm (L_0 U_L) ^ 2) μ_L :=
    integrable_comp_of_finite_range hL0_meas hL0_fin fun M ↦ c_R * Matrix.frobNorm M ^ 2
  have h12_int : Integrable (fun U_L ↦ lplrObjective A X (L_0 U_L) R_star +
      c_R * Matrix.frobNorm (L_0 U_L) ^ 2) μ_L := h1_int.add h2_int
  have h3_int : Integrable (Gᶜ.indicator fun _ ↦ F ^ 2) μ_L :=
    (integrable_const (F ^ 2)).indicator hG_meas.compl
  have houter : (∫ U_L, ∫ U_R, f_obj (U_L, U_R) ∂μ_R ∂μ_L) ≤
      ∫ U_L, ((lplrObjective A X (L_0 U_L) R_star + c_R * Matrix.frobNorm (L_0 U_L) ^ 2) +
        Gᶜ.indicator (fun _ ↦ F ^ 2) U_L) ∂μ_L :=
    integral_mono hg_int (h12_int.add h3_int) hinner_le
  rw [integral_add h12_int h3_int, integral_add h1_int h2_int, integral_const_mul] at houter
  let E_L := ditheredMatrixError σ_1 B_L L_star
  have hEL_le : (∫ U_L, Matrix.frobNorm (E_L U_L) ^ 2 ∂μ_L) ≤
      (n : ℝ) * (k : ℝ) * (σ_1 ^ 2 / ((2 : ℝ) ^ B_L - 1) ^ 2) := by
    simpa only [E_L, μ_L, Fintype.card_fin, quantizerResolution_sq_div_four] using
      integral_frobeniusNorm_ditheredMatrixError_sq_le hσ1_pos.le hBL1 hL_unsat
  have hP1 : (∫ U_L, lplrObjective A X (L_0 U_L) R_star ∂μ_L) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
        (toEuclideanLin (X * Aᵀ)).singularValues i ^ 2) + ε / 4 := by
    rw [show (fun U_L ↦ lplrObjective A X (L_0 U_L) R_star) =
        fun U_L ↦ Matrix.frobNorm (L_0 U_L * (R_star * Xᵀ) - A * Xᵀ) ^ 2 by
        funext U_L; rw [lplrObjective_def, Matrix.sub_mul, Matrix.mul_assoc],
      integral_frobeniusNorm_ditheredMatrixQuantize_mul_sub_sq hσ1_pos.le hBL1 hL_unsat,
      ← Matrix.mul_assoc L_star, ← Matrix.sub_mul, hAstar_val,
      show (fun U ↦ Matrix.frobNorm (ditheredMatrixError σ_1 B_L L_star U * (R_star * Xᵀ)) ^ 2)
        = fun U ↦ Matrix.frobNorm (E_L U) ^ 2 by
        funext U; dsimp only [E_L]; rw [frobeniusNorm_mul_orthogonal _ hRXt_orth]]
    have hB1_low : 4 * σ_1 ^ 2 * ((n * k : ℝ) / ε) ≤ ((2 : ℝ) ^ B_L - 1) ^ 2 :=
      (le_mul_of_one_le_right (by positivity) hκ_ge_one).trans
        ((show (2 * σ_1 * Real.sqrt (((n * k : ℝ) / ε) * (lam_max / lam_min_pos))) ^ 2 =
          (4 * σ_1 ^ 2 * ((n * k : ℝ) / ε)) * (lam_max / lam_min_pos) by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring) ▸ hB1_sq)
    have hEL_eps : (n : ℝ) * (k : ℝ) * (σ_1 ^ 2 / ((2 : ℝ) ^ B_L - 1) ^ 2) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hBL_den_pos]
      exact (show (ε / 4) * (4 * σ_1 ^ 2 * ((n * k : ℝ) / ε)) = (n : ℝ) * (k : ℝ) * σ_1 ^ 2 by
        field_simp [hε.ne']) ▸ mul_le_mul_of_nonneg_left hB1_low (by positivity)
    exact add_le_add le_rfl (hEL_le.trans hEL_eps)
  have hcR_le : c_R ≤ ε / (4 * (k : ℝ) * σ_1 ^ 2) := by
    have hcR_eq : c_R = (4 * (d : ℝ) * (σ_1 ^ 2 / σ_k ^ 2) * (lam_max / lam_min_pos)) /
        ((2 : ℝ) ^ B_R - 1) ^ 2 := by
      dsimp [c_R, R_R]; rw [quantizerResolution_sq_div_four, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) hlam_min.le)]
      field_simp [(Nat.cast_ne_zero.mpr hm_pos.ne' : (m : ℝ) ≠ 0), hσk_ne, hlam_ne,
        hBR_den_pos.ne']; ring
    rw [hcR_eq, div_le_iff₀ hBR_den_pos]
    have hTR_sq : (4 * (σ_1 ^ 2 / σ_k) *
        Real.sqrt (((k * d : ℝ) / ε) * (lam_max / lam_min_pos))) ^ 2 =
        16 * (σ_1 ^ 4 / σ_k ^ 2) * (((k * d : ℝ) / ε) * (lam_max / lam_min_pos)) := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
    exact (show (ε / (4 * (k : ℝ) * σ_1 ^ 2)) *
        (16 * (σ_1 ^ 4 / σ_k ^ 2) * (((k * d : ℝ) / ε) * (lam_max / lam_min_pos))) =
        4 * (d : ℝ) * (σ_1 ^ 2 / σ_k ^ 2) * (lam_max / lam_min_pos) by
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0), hσ1_ne, hσk_ne,
        hε.ne', hlam_ne]; ring) ▸ mul_le_mul_of_nonneg_left (hTR_sq ▸ hBR_sq) (by positivity)
  have hP2 : c_R * (∫ U_L, Matrix.frobNorm (L_0 U_L) ^ 2 ∂μ_L) ≤ ε / 2 := by
    have hL0_decomp : (∫ U_L, Matrix.frobNorm (L_0 U_L) ^ 2 ∂μ_L) =
        Matrix.frobNorm L_star ^ 2 + ∫ U_L, Matrix.frobNorm (E_L U_L) ^ 2 ∂μ_L := by
      simpa only [Matrix.mul_one, sub_zero] using
        integral_frobeniusNorm_ditheredMatrixQuantize_mul_sub_sq hσ1_pos.le hBL1 hL_unsat
          (1 : Matrix (Fin k) (Fin k) ℝ) 0
    have hone_frob : Matrix.frobNorm (1 : Matrix (Fin k) (Fin k) ℝ) ^ 2 = k := by
      have hrow (i : Fin k) : (∑ j : Fin k, (1 : Matrix (Fin k) (Fin k) ℝ) i j ^ 2) = 1 := by
        rw [Finset.sum_eq_single i]; exacts [by simp, fun j _ h ↦ by simp [Ne.symm h], by simp]
      rw [Matrix.frobNorm_sq_eq_sum_sq]; simp [hrow]
    have hLstar_frob : Matrix.frobNorm L_star ^ 2 ≤ (k : ℝ) * σ_1 ^ 2 := by
      rw [← Matrix.mul_one L_star]; exact (frobeniusNorm_mul_sq_le_opNorm_sq_left L_star 1).trans <|
        by rw [hone_frob, mul_comm]; exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hLstar_op 2) (Nat.cast_nonneg k)
    have h2a : c_R * Matrix.frobNorm L_star ^ 2 ≤ ε / 4 :=
      (mul_le_mul hcR_le hLstar_frob (sq_nonneg _) (by positivity)).trans_eq
        (by field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0), hσ1_ne])
    have h2b : c_R * (∫ U_L, Matrix.frobNorm (E_L U_L) ^ 2 ∂μ_L) ≤ ε / 4 :=
      (mul_le_mul hcR_le hEL_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans
        ((show (ε / (4 * (k : ℝ) * σ_1 ^ 2)) *
            ((n : ℝ) * (k : ℝ) * (σ_1 ^ 2 / ((2 : ℝ) ^ B_L - 1) ^ 2)) =
            (ε / 4) * ((n : ℝ) / ((2 : ℝ) ^ B_L - 1) ^ 2) by
          field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0), hσ1_ne,
            hBL_den_pos.ne']).le.trans
          ((mul_le_mul_of_nonneg_left ((div_le_one hBL_den_pos).mpr hn_le_BL)
            (by positivity)).trans_eq (mul_one _)))
    rw [hL0_decomp, mul_add]; exact (add_le_add h2a h2b).trans_eq (by ring)
  have hP3 : (∫ U_L, Gᶜ.indicator (fun _ ↦ F ^ 2) U_L ∂μ_L) ≤ ε / 4 := by
    have hF_pos : 0 < F := hσ1_pos.trans_le <| by
      dsimp only [σ_1]; rw [← l2_opNorm_eq_singularValues_zero (X * Aᵀ)]
      simpa only [F, Matrix.frobNorm_def, Real.norm_eq_abs, sq_abs] using
        (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul (X * Aᵀ)).1
    have hF2_pos : 0 < F ^ 2 := sq_pos_of_pos hF_pos
    have hcompl_eq : μ_L.real Gᶜ = 1 - μ_L.real G := by
      rw [measureReal_def, prob_compl_eq_one_sub hG_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def]
    have hcompl_le : μ_L.real Gᶜ ≤ 0.25 * ε / F ^ 2 := hcompl_eq ▸ sub_le_comm.mp
      (measureReal_unsaturated_lplr_secondary_ge A X hk1 hkm hlam_min hσ_k hε
        (le_of_max_le_right hB_L))
    rw [integral_indicator_const _ hG_meas.compl, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcompl_le hF2_pos.le).trans_eq
      (by field_simp [hF2_pos.ne']; norm_num)
  exact houter.trans ((add_le_add (add_le_add hP1 hP2) hP3).trans_eq (by ring))

/-- Square-calibration (`m = d`) specialization of `integral_lplrObjective_lplrFactorize_le` stated
directly in terms of `λ_min(scaledHessian X)`. -/
theorem integral_lplrObjective_lplrFactorize_le_posDef {n d k : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hlam_min : 0 < (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨d - 1, by rw [Fintype.card_fin]; omega⟩)
    (hσ_k : 0 < (toEuclideanLin (X * Aᵀ)).singularValues (k - 1))
    {ε : ℝ} (hε : 0 < ε) {B_L B_R : ℕ} (T_in : ℕ)
    (hB_L : max (Real.logb 2 (2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 *
        Real.sqrt (((n * k : ℝ) / ε) * ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩ /
          (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
          ⟨d - 1, by rw [Fintype.card_fin]; omega⟩)) + 1))
      (Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
        ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) * Real.log 2)) * (Real.sqrt n +
        Real.sqrt k + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / ε))))) ≤
      (B_L : ℝ))
    (hB_R : Real.logb 2 (4 * ((toEuclideanLin (X * Aᵀ)).singularValues 0 ^ 2 /
        (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)) * Real.sqrt (((k * d : ℝ) / ε) *
          ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ /
            (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
            ⟨d - 1, by rw [Fintype.card_fin]; omega⟩)) + 1) ≤ (B_R : ℝ)) :
    let lam_min := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨d - 1, by rw [Fintype.card_fin]; omega⟩
    let σ_1 := (toEuclideanLin (X * Aᵀ)).singularValues 0
    let σ_k := (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)
    let R_R := 2 * σ_1 / (σ_k * Real.sqrt ((d : ℝ) * lam_min))
    ∫ ω, (let out := lplrFactorize A X k σ_1 B_L R_R B_R T_in ω.1.1 ω.1.2 ω.2
      lplrObjective A X out.1 out.2) ∂lplrDitherMeasure n d k T_in ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ (i : ℕ)),
        (toEuclideanLin (X * Aᵀ)).singularValues i ^ 2) + ε := by
  have heq := minEigenvalue_rowGram_eq_scaledHessian X (by omega)
  dsimp only; rw [← heq] at hlam_min hB_L hB_R ⊢
  exact integral_lplrObjective_lplrFactorize_le A X le_rfl hk1 hkd hlam_min hσ_k hε T_in hB_L hB_R

/-! ### 5. Counterexample to the literal un-transposed `LPLRFactorize` initialization -/

/-- Literal un-transposed initialization from Algorithm 2 (`main.tex:530-538`). -/
def lplrFactorizeLiteralInit {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (SY : Matrix.FullSVD m d)
    (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (U_L0 : Matrix (Fin d) (Fin k) ℝ) (U_R0 : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin d) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ :=
  let R_0 := ditheredMatrixQuantize R_R B_R ((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ) U_R0
  (ditheredMatrixQuantize R_L B_L (leftFactorUpdate A X R_0) U_L0, R_0)
theorem lplrFactorizeLiteralInit_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (SY : Matrix.FullSVD m d)
    (k : ℕ) (R_L : ℝ) (B_L : ℕ) (R_R : ℝ) (B_R : ℕ)
    (U_L0 : Matrix (Fin d) (Fin k) ℝ) (U_R0 : Matrix (Fin k) (Fin d) ℝ) :
    lplrFactorizeLiteralInit A X SY k R_L B_L R_R B_R U_L0 U_R0 =
      let R_0 := ditheredMatrixQuantize R_R B_R ((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ) U_R0
      (ditheredMatrixQuantize R_L B_L (leftFactorUpdate A X R_0) U_L0, R_0) := by rfl

/-- Concrete `2 × 2` counterexample (`n = d = m = 2, k = 1, X = 1, A = ![![0, 4], ![1, 0]], ε = 1`):
all hypotheses of Lemma C.3 hold (`λ_max = λ_min = 1 / 2`, `σ_1 = 4`, `σ_2 = 1`,
`∑_{i ≥ 1} σ_i² + ε = 2`), yet for all SVDs `SX, SY`, `B_R ≥ 3`, and `B_L, R_L`, both
`lplrFactorizeLiteralInit` and its `(0, 0)` fallback incur expected error `> 15 > 2`. -/
theorem lplrFactorizeLiteral_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 4], ![1, 0]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1 / 2 ∧
      (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨1, by rw [Fintype.card_fin]; omega⟩ = 1 / 2) ∧
    ((toEuclideanLin (X * Aᵀ)).singularValues 0 = 4 ∧
      (toEuclideanLin (X * Aᵀ)).singularValues 1 = 1) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)),
      (toEuclideanLin (X * Aᵀ)).singularValues i ^ 2) + 1 = 2 ∧
    ∀ (SX : Matrix.FullSVD 2 2), SX.IsFullSVD X →
      ∀ (SY : Matrix.FullSVD 2 2), SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ)) →
        ∀ {B_R : ℕ}, 3 ≤ B_R → ∀ (B_L : ℕ) (R_L : ℝ),
          15 < (∫ p, (let out := lplrFactorizeLiteralInit A X SY 1 R_L B_L 4 B_R p.1 p.2
            lplrObjective A X out.1 out.2) ∂lplrInitMeasure 2 2 1) ∧
          15 < (∫ p, (let out := lplrFactorizeLiteralInit A X SY 1 R_L B_L 4 B_R p.1 p.2
            let out' := if IsMatrixUnsaturated R_L (leftFactorUpdate A X out.2) then out else (0, 0)
            lplrObjective A X out'.1 out'.2) ∂lplrInitMeasure 2 2 1) := by
  intro A X; have h0_fin : (0 : ℕ) = ((0 : Fin 2) : ℕ) := by norm_num
  have h1_fin : (1 : ℕ) = ((1 : Fin 2) : ℕ) := by norm_num
  have hσX (i : Fin 2) : (toEuclideanLin X).singularValues i = 1 := by
    rw [show X = diagonal fun _ : Fin 2 ↦ (1 : ℝ) by ext a b; simp [X, diagonal_apply,
      Matrix.one_apply], toEuclideanLin_eq_toLin_orthonormal]
    simpa using Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
      (fun _ : Fin 2 ↦ (1 : ℝ)) (Equiv.refl _) (fun _ _ _ ↦ by simp) i
  have hσX0 := (congrArg (toEuclideanLin X).singularValues h0_fin).trans (hσX 0)
  have hσX1 := (congrArg (toEuclideanLin X).singularValues h1_fin).trans (hσX 1)
  have heig : (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1 / 2 ∧
      (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨1, by rw [Fintype.card_fin]; omega⟩ = 1 / 2 := by
    rw [eigenvalues₀_scaledHessian_eq_singularValues_sq X (by omega) (by omega),
      eigenvalues₀_scaledHessian_eq_singularValues_sq X (by omega) (by omega), hσX0, hσX1]; norm_num
  have hσA (i : Fin 2) : (toEuclideanLin (X * Aᵀ)).singularValues i = ![(4 : ℝ), 1] i := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let D_A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 1]
    have hP_unit : P ∈ unitaryGroup (Fin 2) ℝ := mem_unitaryGroup_iff.mpr <| by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [P, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    have hXA : X * Aᵀ = P * D_A := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [X, A, P, D_A, Matrix.mul_apply, Fin.sum_univ_two]
    have hanti : Antitone fun k : Fin 2 ↦ ‖(![(4 : ℝ), 1] k : ℝ)‖ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    rw [hXA, singularValues_toEuclideanLin_unitary_mul D_A ⟨P, hP_unit⟩,
      toEuclideanLin_eq_toLin_orthonormal, Matrix.singularValues_toLin_diagonal
        (EuclideanSpace.basisFun (Fin 2) ℝ) ![(4 : ℝ), 1] (Equiv.refl _) hanti i]; fin_cases i <;>
      simp
  have hσA0 : (toEuclideanLin (X * Aᵀ)).singularValues 0 = 4 :=
    ((congrArg (toEuclideanLin (X * Aᵀ)).singularValues h0_fin).trans (hσA 0)).trans (by norm_num)
  have hσA1 : (toEuclideanLin (X * Aᵀ)).singularValues 1 = 1 :=
    ((congrArg (toEuclideanLin (X * Aᵀ)).singularValues h1_fin).trans (hσA 1)).trans (by norm_num)
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)),
      (toEuclideanLin (X * Aᵀ)).singularValues i ^ 2) + 1 = 2 := by
    rw [show (Finset.univ : Finset (Fin 2)).filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)) = {1} by
      ext i; fin_cases i <;> simp, Finset.sum_singleton, congrArg (fun x ↦ x ^ 2 + 1)
        ((congrArg (toEuclideanLin (X * Aᵀ)).singularValues h1_fin.symm).trans hσA1)]; norm_num
  refine ⟨heig, ⟨hσA0, hσA1⟩, htail, fun SX hSX SY hSY B_R hBR B_L R_L ↦ ?_⟩
  let Y := SX.Uᵀ * (X * Aᵀ); let μ_R := uniformMatrixMeasure (Fin 1) (Fin 2)
  have hUt_unit : SX.Uᵀ ∈ unitaryGroup (Fin 2) ℝ := mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using isFullSVD_transpose_mul_U hSX)
  have hSYSig : SY.sigmaMatrix = diagonal ![(4 : ℝ), 1] := by
    rw [isFullSVD_sigmaMatrix_eq hSY, rectDiag_self,
      singularValues_toEuclideanLin_unitary_mul (X * Aᵀ) ⟨SX.Uᵀ, hUt_unit⟩]
    exact congrArg _ (funext hσA)
  have hYtY1 : Yᵀ * Y = diagonal ![(16 : ℝ), 1] := by
    have h1 : Yᵀ * Y = A * (SX.U * SX.Uᵀ) * Aᵀ := by
      rw [show Y = SX.Uᵀ * Aᵀ by simp [Y, X]]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h1, isFullSVD_mul_transpose_U hSX, Matrix.mul_one]
    ext a b; fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hSig2 : SY.sigmaMatrixᵀ * SY.sigmaMatrix = diagonal ![(16 : ℝ), 1] := by
    rw [hSYSig, diagonal_transpose, diagonal_mul_diagonal]
    ext a b; fin_cases a <;> fin_cases b <;> simp; norm_num
  have hYtY2 : Yᵀ * Y = SY.V * diagonal ![(16 : ℝ), 1] * SY.Vᵀ := by
    have h2 : Yᵀ * Y = SY.V * (SY.sigmaMatrixᵀ * (SY.Uᵀ * SY.U) * SY.sigmaMatrix) * SY.Vᵀ := by
      conv_lhs => dsimp only [Y]; rw [isFullSVD_eq_mul hSY]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h2, isFullSVD_transpose_mul_U hSY, Matrix.mul_one, hSig2]
  have hcomm : diagonal ![(16 : ℝ), 1] * SY.V = SY.V * diagonal ![(16 : ℝ), 1] :=
    (congrArg (· * SY.V) (hYtY1.symm.trans hYtY2)).trans
      (by rw [Matrix.mul_assoc _ SY.Vᵀ SY.V, isFullSVD_transpose_mul_V hSY, Matrix.mul_one])
  have hV10 : SY.V 1 0 = 0 := by
    have h10 := congrArg (fun M ↦ M 1 0) hcomm
    simp only [diagonal_mul, mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    linarith
  have hV00_sq : SY.V 0 0 ^ 2 = 1 := by
    have h00 := congrArg (fun M ↦ M 0 0) (isFullSVD_transpose_mul_V hSY)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.one_apply_eq, hV10,
      mul_zero, add_zero] at h00; simpa [sq] using h00
  let R_unquant : Matrix (Fin 1) (Fin 2) ℝ := (firstCols 2 1)ᵀ * SY.sigmaMatrix * SY.Vᵀ
  have hR00 : R_unquant 0 0 = 4 * SY.V 0 0 := by
    simp [R_unquant, hSYSig, firstCols_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hR01 : R_unquant 0 1 = 0 := by
    simp [R_unquant, hSYSig, hV10, firstCols_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_unsat : IsMatrixUnsaturated 4 R_unquant :=
    hσA0 ▸ (isMatrixUnsaturated_lplr_literal_primary A X SX hSX SY hSY 1).2
  let R_0 := ditheredMatrixQuantize 4 B_R R_unquant
  let err := fun U_R : Matrix (Fin 1) (Fin 2) ℝ ↦ ditheredMatrixError 4 B_R R_unquant U_R 0 1
  have hR0_00_sq (U_R : Matrix (Fin 1) (Fin 2) ℝ) : R_0 U_R 0 0 ^ 2 = 16 := by
    have hRB : ¬ ((4 : ℝ) ≤ 0 ∨ B_R = 0) := by push Not; exact ⟨by norm_num, by omega⟩
    dsimp [R_0]; rw [ditheredMatrixQuantize_apply, hR00]
    rcases sq_eq_one_iff.mp hV00_sq with h1 | hm1
    · rw [h1, mul_one, ditheredScalarQuantize_def, ite_eq_right hRB,
        ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ -4), ite_eq_left (le_rfl : (4 : ℝ) ≤ 4)]; norm_num
    · rw [hm1, mul_neg_one, ditheredScalarQuantize_def, ite_eq_right hRB,
        ite_eq_left (le_rfl : (-4 : ℝ) ≤ -4)]; norm_num
  have hR0_01 (U_R : Matrix (Fin 1) (Fin 2) ℝ) : R_0 U_R 0 1 = err U_R := by
    dsimp [R_0, err]; rw [ditheredMatrixQuantize_eq_add_error, Matrix.add_apply, hR01, zero_add]
  have hpt_pair (L : Matrix (Fin 2) (Fin 1) ℝ) (U_R : Matrix (Fin 1) (Fin 2) ℝ) :
      16 - err U_R ^ 2 ≤ lplrObjective A X L (R_0 U_R) := by
    rw [lplrObjective_def, show (L * R_0 U_R - A) * Xᵀ = L * R_0 U_R - A by simp [X],
      Matrix.frobNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      show (L * R_0 U_R - A) 0 0 = L 0 0 * R_0 U_R 0 0 by simp [A, Matrix.mul_apply],
      show (L * R_0 U_R - A) 0 1 = L 0 0 * err U_R - 4 by simp [A, Matrix.mul_apply, hR0_01],
      mul_pow, hR0_00_sq U_R]
    nlinarith [sq_nonneg (4 * L 0 0 - err U_R), sq_nonneg (L 0 0 * err U_R),
      sq_nonneg ((L * R_0 U_R - A) 1 0), sq_nonneg ((L * R_0 U_R - A) 1 1)]
  have hpt_zero (U_R : Matrix (Fin 1) (Fin 2) ℝ) :
      16 - err U_R ^ 2 ≤ lplrObjective A X (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 := by
    rw [show lplrObjective A X (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 = 17 by
      rw [lplrObjective_def]; simp [X, A, Matrix.frobNorm_sq_eq_sum_sq, Fin.sum_univ_two]; norm_num]
    nlinarith [sq_nonneg (err U_R)]
  have herr_int : Integrable (fun U_R ↦ err U_R ^ 2) μ_R :=
    integrable_comp_ditheredMatrixError 4 B_R R_unquant fun E ↦ E 0 1 ^ 2
  have hlow_int : Integrable (fun p : FactorPair 2 1 2 ↦ 16 - err p.2 ^ 2)
      (lplrInitMeasure 2 2 1) := by
    simp_rw [show ∀ U_R, err U_R = ditheredMatrixQuantize 4 B_R R_unquant U_R 0 1 - R_unquant 0 1
      from fun _ ↦ by dsimp [err]; rw [ditheredMatrixError_def, Matrix.sub_apply]]
    exact (integrable_const 16).sub (integrable_comp_of_finite_range
      ((measurable_ditheredMatrixQuantize 4 B_R R_unquant).comp measurable_snd)
      ((range_ditheredMatrixQuantize_finite 4 B_R R_unquant).subset
        (Set.range_comp_subset_range Prod.snd _)) fun M ↦ (M 0 1 - R_unquant 0 1) ^ 2)
  have hlow_val : 15 < ∫ p : FactorPair 2 1 2, (16 - err p.2 ^ 2) ∂lplrInitMeasure 2 2 1 := by
    rw [lplrInitMeasure_def] at hlow_int ⊢; rw [integral_prod _ hlow_int]
    rw [show (fun _ : Matrix (Fin 2) (Fin 1) ℝ ↦ ∫ U_R, (16 - err U_R ^ 2) ∂μ_R) =
        fun _ ↦ 16 - ∫ U_R, err U_R ^ 2 ∂μ_R by
      funext _; rw [integral_sub (integrable_const 16) herr_int, integral_const, probReal_univ,
        one_smul], integral_const, probReal_univ, one_smul]
    have h1 := integral_ditheredMatrixError_sq_le (by norm_num : (0 : ℝ) ≤ 4)
      (by omega : 1 ≤ B_R) hR_unsat 0 1; rw [quantizerResolution_sq_div_four] at h1
    have h8 := (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_right₀ (by norm_num) hBR)
    have h49 := (by norm_num : (49 : ℝ) ≤ 7 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith : (7 : ℝ) ≤ (2 : ℝ) ^ B_R - 1) 2)
    have herr_le : (∫ U_R, err U_R ^ 2 ∂μ_R) ≤ 16 / 49 :=
      h1.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    linarith
  have hmeas_lit : Measurable fun p : FactorPair 2 1 2 ↦
      lplrFactorizeLiteralInit A X SY 1 R_L B_L 4 B_R p.1 p.2 := by
    rw [show (fun p : FactorPair 2 1 2 ↦
        lplrFactorizeLiteralInit A X SY 1 R_L B_L 4 B_R p.1 p.2) =
      (fun q : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
        (ditheredMatrixQuantize R_L B_L (leftFactorUpdate A X (R_0 q.1)) q.2, R_0 q.1)) ∘
        fun p : FactorPair 2 1 2 ↦ (p.2, p.1) by
      funext p; dsimp only [Function.comp_apply, R_0, R_unquant]; rw [lplrFactorizeLiteralInit_def]]
    exact (measurable_uncurry_of_finite_range (measurable_ditheredMatrixQuantize 4 B_R R_unquant)
      (range_ditheredMatrixQuantize_finite 4 B_R R_unquant)
      (g := fun R_m U_L ↦ (ditheredMatrixQuantize R_L B_L (leftFactorUpdate A X R_m) U_L, R_m))
      fun R_m ↦ (measurable_ditheredMatrixQuantize R_L B_L _).prodMk measurable_const).comp
      (measurable_snd.prodMk measurable_fst)
  have hfin_lit : (Set.range fun p : FactorPair 2 1 2 ↦
      lplrFactorizeLiteralInit A X SY 1 R_L B_L 4 B_R p.1 p.2).Finite :=
    (finite_extPairSet R_L B_L 4 B_R 2 1 2).subset <| by
      rintro _ ⟨p, rfl⟩; dsimp only; rw [lplrFactorizeLiteralInit_def]
      exact ⟨ditheredMatrixQuantize_mem_extendedCodebookSet R_L B_L _ _,
        ditheredMatrixQuantize_mem_extendedCodebookSet 4 B_R _ _⟩
  have hint1 := integrable_comp_of_finite_range (μ := lplrInitMeasure 2 2 1) hmeas_lit hfin_lit
    fun q ↦ lplrObjective A X q.1 q.2
  have hint2 := integrable_comp_of_finite_range (μ := lplrInitMeasure 2 2 1) hmeas_lit hfin_lit
    fun q ↦ let q' := if IsMatrixUnsaturated R_L (leftFactorUpdate A X q.2) then q else (0, 0)
      lplrObjective A X q'.1 q'.2
  refine ⟨hlow_val.trans_le (integral_mono hlow_int hint1 fun p ↦ ?_),
    hlow_val.trans_le (integral_mono hlow_int hint2 fun p ↦ ?_)⟩
  · dsimp only; rw [lplrFactorizeLiteralInit_def]; exact hpt_pair _ p.2
  · dsimp only; rw [lplrFactorizeLiteralInit_def]; dsimp only; split_ifs
    exacts [hpt_pair _ p.2, hpt_zero p.2]

end Papers.arxiv_2405_18886
end
