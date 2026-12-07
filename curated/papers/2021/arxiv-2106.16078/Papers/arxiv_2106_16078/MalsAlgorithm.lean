module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2106_16078.EquivalenceClassUniqueness
public import Papers.arxiv_2106_16078.MatrixPerturbation

import Mathlib.Probability.Independence.Integration

/-!
# Multiple-Trajectory Averaging Least-Squares (MALS) Algorithm and Operator Bounds

Formalization of Algorithm 1 (`alg:A`), Section 3.2 design matrices and Moore–Penrose estimators
(`defLSMatrices`, `LSEstimator1`, `LSEstimator2`, `def:yhat_zhat`, `def:chat_dhat`), Appendix G
Lemma 7 elimination/duplication and reduced Kronecker operator-norm perturbation bounds, and
Sections 4.1–4.2 benchmark matrices, additive-noise augmentation (`eq_additive_noise`), and RLS
martingale-difference residuals from Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik
Johansson, and Tyler Summers, *Identification of Linear Systems with Multiplicative Noise from
Multiple Trajectory Data* (`arXiv:2106.16078v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_16078

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Kronecker Matrix.Norms.L2Operator

private theorem firstMomentStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) :
    firstMomentStep A B μ ν = A *ᵥ μ + B *ᵥ ν := rfl

private theorem reducedSecondMomentStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX : LowerTriIdx n → ℝ)
    (tildeU : LowerTriIdx m → ℝ) (W : Fin m × Fin n → ℝ) (W' : Fin n × Fin m → ℝ) :
    reducedSecondMomentStep A B tildeSA tildeSB tildeX tildeU W W' =
      (tildeA A + tildeSA) *ᵥ tildeX + (tildeB B + tildeSB) *ᵥ tildeU +
        K_BA A B *ᵥ W + K_AB A B *ᵥ W' := rfl

private theorem systemStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    systemStep A B Abar Bbar x u = (A + Abar) *ᵥ x + (B + Bbar) *ᵥ u := rfl

/-! ### 1. Design Matrices, Empirical Averages, MALS Estimators, Optimality, and Recovery -/

section DesignAndEstimators

section DeterministicDesign

variable {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (μ : ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (tildeX : ℕ → LowerTriIdx n → ℝ)
  (tildeU : ℕ → LowerTriIdx m → ℝ) (W : ℕ → Fin m × Fin n → ℝ) (W' : ℕ → Fin n × Fin m → ℝ)

/-- Stage-1 target matrix `Y = [μ_ℓ, …, μ_1]` (`defLSMatrices`, line 523), column `j ↦ j.rev + 1`.
-/
def designY : Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i j ↦ μ (j.rev.1 + 1) i
@[simp, grind =] theorem designY_apply (i : Fin n) (j : Fin ℓ) :
    designY μ i j = μ (j.rev.1 + 1) i := by rfl

/-- Stage-1 regressor matrix `Z = [μ_{ℓ-1} … μ_0; ν_{ℓ-1} … ν_0]` (`defLSMatrices`, line 527). -/
def designZ : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ :=
  Matrix.fromRows (Matrix.of fun i j ↦ μ j.rev.1 i) (Matrix.of fun i j ↦ ν j.rev.1 i)
theorem designZ_def : designZ (ℓ := ℓ) μ ν = Matrix.fromRows
    (Matrix.of fun i (j : Fin ℓ) ↦ μ j.rev.1 i) (Matrix.of fun i (j : Fin ℓ) ↦ ν j.rev.1 i) := by
  rfl
@[simp, grind =] theorem designZ_inl_apply (i : Fin n) (j : Fin ℓ) :
    designZ μ ν (Sum.inl i) j = μ j.rev.1 i := by rfl
@[simp, grind =] theorem designZ_inr_apply (i : Fin m) (j : Fin ℓ) :
    designZ μ ν (Sum.inr i) j = ν j.rev.1 i := by rfl

/-- Stage-2 target column `C_{t+1}` (`defLSMatrices`, line 543). -/
def designC_col (t : ℕ) : LowerTriIdx n → ℝ :=
  tildeX (t + 1) - (tildeA A *ᵥ tildeX t + K_BA A B *ᵥ W t + K_AB A B *ᵥ W' t +
    tildeB B *ᵥ tildeU t)
theorem designC_col_def (t : ℕ) : designC_col A B tildeX tildeU W W' t = tildeX (t + 1) -
    (tildeA A *ᵥ tildeX t + K_BA A B *ᵥ W t + K_AB A B *ᵥ W' t + tildeB B *ᵥ tildeU t) := by rfl

/-- Stage-2 target matrix `C = [C_ℓ, …, C_1]` (`defLSMatrices`, line 532). -/
def designC : Matrix (LowerTriIdx n) (Fin ℓ) ℝ :=
  Matrix.of fun p j ↦ designC_col A B tildeX tildeU W W' j.rev.1 p
@[simp, grind =] theorem designC_apply (p : LowerTriIdx n) (j : Fin ℓ) :
    designC A B tildeX tildeU W W' p j = designC_col A B tildeX tildeU W W' j.rev.1 p := by rfl

/-- Stage-2 regressor matrix `D = [tildeX_{ℓ-1} … tildeX_0; tildeU_{ℓ-1} … tildeU_0]` (line 536).
-/
def designD : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ :=
  Matrix.fromRows (Matrix.of fun p j ↦ tildeX j.rev.1 p) (Matrix.of fun q j ↦ tildeU j.rev.1 q)
theorem designD_def : designD (ℓ := ℓ) tildeX tildeU =
    Matrix.fromRows (Matrix.of fun p (j : Fin ℓ) ↦ tildeX j.rev.1 p)
      (Matrix.of fun q (j : Fin ℓ) ↦ tildeU j.rev.1 q) := by rfl
@[simp, grind =] theorem designD_inl_apply (p : LowerTriIdx n) (j : Fin ℓ) :
    designD tildeX tildeU (Sum.inl p) j = tildeX j.rev.1 p := by rfl
@[simp, grind =] theorem designD_inr_apply (q : LowerTriIdx m) (j : Fin ℓ) :
    designD tildeX tildeU (Sum.inr q) j = tildeU j.rev.1 q := by rfl

/-- Matrix-level decomposition of `designC` matching Appendix G (`eq:form_of_hatC`, line 3150). -/
theorem designC_eq_matrix_sub :
    designC (ℓ := ℓ) A B tildeX tildeU W W' =
      (Matrix.of fun p (j : Fin ℓ) ↦ tildeX (j.rev.1 + 1) p) -
        tildeA A * (Matrix.of fun p (j : Fin ℓ) ↦ tildeX j.rev.1 p) -
        K_BA A B * (Matrix.of fun q (j : Fin ℓ) ↦ W j.rev.1 q) -
        K_AB A B * (Matrix.of fun q (j : Fin ℓ) ↦ W' j.rev.1 q) -
        tildeB B * (Matrix.of fun q (j : Fin ℓ) ↦ tildeU j.rev.1 q) := by
  ext p j; simp only [designC_apply, designC_col_def, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_apply, Pi.sub_apply, Pi.add_apply, mulVec, dotProduct]; ring

/-- Exact Stage-1 linear relation `Y = [A B] Z` along any first-moment trajectory. -/
theorem designY_eq_fromCols_mul_designZ
    (hstep : ∀ t < ℓ, μ (t + 1) = firstMomentStep A B (μ t) (ν t)) :
    designY (ℓ := ℓ) μ = Matrix.fromCols A B * designZ (ℓ := ℓ) μ ν := by
  ext i j; rw [designY_apply, hstep j.rev.1 j.rev.isLt, firstMomentStep_eq, Matrix.mul_apply,
    Fintype.sum_sum_type]; simp [mulVec, dotProduct]

/-- Exact Stage-2 linear relation `C = [tildeSA tildeSB] D` along any reduced second-moment
trajectory. -/
theorem designC_eq_fromCols_mul_designD (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (hstep : ∀ t < ℓ, tildeX (t + 1) =
      reducedSecondMomentStep A B tildeSA tildeSB (tildeX t) (tildeU t) (W t) (W' t)) :
    designC (ℓ := ℓ) A B tildeX tildeU W W' =
      Matrix.fromCols tildeSA tildeSB * designD (ℓ := ℓ) tildeX tildeU := by
  ext p j; rw [designC_apply, designC_col_def, Pi.sub_apply, hstep j.rev.1 j.rev.isLt,
    reducedSecondMomentStep_eq, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [add_mulVec, Pi.add_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    designD_inl_apply, designD_inr_apply, mulVec, dotProduct]; ring

end DeterministicDesign

section EmpiricalDesign

variable {nr n m ℓ : ℕ} (x : Fin nr → ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ)
  (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ)

/-- Empirical state mean `\hat{μ}_t = (1/n_r) ∑_k x_t^{(k)}` (Algorithm 1, line 496). -/
noncomputable def empMean (t : ℕ) : Fin n → ℝ := (nr : ℝ)⁻¹ • ∑ k : Fin nr, x k t
theorem empMean_def (t : ℕ) : empMean x t = (nr : ℝ)⁻¹ • ∑ k : Fin nr, x k t := by rfl
@[simp, grind =] theorem empMean_apply (t : ℕ) (i : Fin n) :
    empMean x t i = (nr : ℝ)⁻¹ * ∑ k : Fin nr, x k t i := by simp [empMean_def, Finset.sum_apply]

/-- Empirical reduced second moment `\hat{\tilde{X}}_t` (Algorithm 1, line 497). -/
noncomputable def empReducedSecondMoment (t : ℕ) : LowerTriIdx n → ℝ :=
  (nr : ℝ)⁻¹ • (P1 n *ᵥ vect (∑ k : Fin nr, outerMat (x k t) (x k t)))
theorem empReducedSecondMoment_def (t : ℕ) : empReducedSecondMoment x t =
    (nr : ℝ)⁻¹ • (P1 n *ᵥ vect (∑ k : Fin nr, outerMat (x k t) (x k t))) := by rfl
theorem empReducedSecondMoment_eq_avg (t : ℕ) : empReducedSecondMoment x t =
    (nr : ℝ)⁻¹ • ∑ k : Fin nr, P1 n *ᵥ vect (outerMat (x k t) (x k t)) := by
  ext p; simp [empReducedSecondMoment_def, Matrix.sum_apply, Finset.sum_apply]

/-- Empirical cross-moment vector `\hat{W}_t` (Algorithm 1, line 498). -/
noncomputable def empCrossW (t : ℕ) : Fin m × Fin n → ℝ :=
  (nr : ℝ)⁻¹ • vect (∑ k : Fin nr, outerMat (x k t) (ν t))
theorem empCrossW_def (t : ℕ) :
    empCrossW x ν t = (nr : ℝ)⁻¹ • vect (∑ k : Fin nr, outerMat (x k t) (ν t)) := by rfl
theorem empCrossW_eq_vect_outerMat (t : ℕ) :
    empCrossW x ν t = vect (outerMat (empMean x t) (ν t)) := funext fun ⟨_, _⟩ ↦ by
  simp only [empCrossW_def, Pi.smul_apply, smul_eq_mul, Matrix.vec, Matrix.sum_apply,
    outerMat_apply, empMean_apply, Finset.sum_mul, mul_assoc]

/-- Empirical transposed cross-moment vector `\hat{W}_t'` (Algorithm 1, line 499). -/
noncomputable def empCrossW' (t : ℕ) : Fin n × Fin m → ℝ :=
  (nr : ℝ)⁻¹ • vect (∑ k : Fin nr, outerMat (ν t) (x k t))
theorem empCrossW'_def (t : ℕ) :
    empCrossW' x ν t = (nr : ℝ)⁻¹ • vect (∑ k : Fin nr, outerMat (ν t) (x k t)) := by rfl
theorem empCrossW'_eq_vect_outerMat (t : ℕ) :
    empCrossW' x ν t = vect (outerMat (ν t) (empMean x t)) := funext fun ⟨_, _⟩ ↦ by
  simp only [empCrossW'_def, Pi.smul_apply, smul_eq_mul, Matrix.vec, Matrix.sum_apply,
    outerMat_apply, empMean_apply, ← Finset.mul_sum]; ring

/-- Known reduced input second-moment vector `\tilde{U}_t` (Algorithm 1, line 500). -/
def inputReducedSecondMoment (t : ℕ) : LowerTriIdx m → ℝ :=
  P2 m *ᵥ vect (Ubar t + outerMat (ν t) (ν t))
theorem inputReducedSecondMoment_def (t : ℕ) :
    inputReducedSecondMoment ν Ubar t = P2 m *ᵥ vect (Ubar t + outerMat (ν t) (ν t)) := by rfl

/-- Empirical Stage-1 target matrix `\hat{Y}` (`def:yhat_zhat`, line 595). -/
noncomputable def empDesignY : Matrix (Fin n) (Fin ℓ) ℝ := designY (empMean x)
theorem empDesignY_def : empDesignY (ℓ := ℓ) x = designY (empMean x) := by rfl

/-- Empirical Stage-1 regressor matrix `\hat{Z}` (`def:yhat_zhat`, line 599). -/
noncomputable def empDesignZ : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ := designZ (empMean x) ν
theorem empDesignZ_def : empDesignZ (ℓ := ℓ) x ν = designZ (empMean x) ν := by rfl

/-- Empirical Stage-2 regressor matrix `\hat{D}` (`def:chat_dhat`, line 608). -/
noncomputable def empDesignD : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ :=
  designD (empReducedSecondMoment x) (inputReducedSecondMoment ν Ubar)
theorem empDesignD_def : empDesignD (ℓ := ℓ) x ν Ubar =
    designD (empReducedSecondMoment x) (inputReducedSecondMoment ν Ubar) := by rfl

end EmpiricalDesign

/-- Empirical Stage-2 target matrix `\hat{C}` (`def:chat_dhat`, line 604). -/
noncomputable def empDesignC {nr n m ℓ : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (x : Fin nr → ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ)
    (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) : Matrix (LowerTriIdx n) (Fin ℓ) ℝ :=
  designC Ahat Bhat (empReducedSecondMoment x) (inputReducedSecondMoment ν Ubar)
    (empCrossW x ν) (empCrossW' x ν)
theorem empDesignC_def {nr n m ℓ : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (x : Fin nr → ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ)
    (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    empDesignC (ℓ := ℓ) Ahat Bhat x ν Ubar = designC Ahat Bhat (empReducedSecondMoment x)
      (inputReducedSecondMoment ν Ubar) (empCrossW x ν) (empCrossW' x ν) := by rfl

variable {n m ℓ : ℕ} (Yhat : Matrix (Fin n) (Fin ℓ) ℝ) (Zhat : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
  (Chat : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
  (Dhat : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)

/-- Closed-form Stage-1 MALS estimator `[\hat{A} \hat{B}] = \hat{Y} \hat{Z}ᵀ (\hat{Z} \hat{Z}ᵀ)†`
(`LSEstimator1`, line 590). -/
noncomputable def malsEstAB : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ := Yhat * Zhatᵀ * (Zhat * Zhatᵀ).pinv
theorem malsEstAB_def : malsEstAB Yhat Zhat = Yhat * Zhatᵀ * (Zhat * Zhatᵀ).pinv := by rfl

/-- Left `n × n` block `\hat{A}` of `malsEstAB` (`LSEstimator1`, line 590). -/
noncomputable def malsEstA : Matrix (Fin n) (Fin n) ℝ := (malsEstAB Yhat Zhat).submatrix id Sum.inl
theorem malsEstA_def : malsEstA Yhat Zhat = (malsEstAB Yhat Zhat).submatrix id Sum.inl := by rfl

/-- Right `n × m` block `\hat{B}` of `malsEstAB` (`LSEstimator1`, line 590). -/
noncomputable def malsEstB : Matrix (Fin n) (Fin m) ℝ := (malsEstAB Yhat Zhat).submatrix id Sum.inr
theorem malsEstB_def : malsEstB Yhat Zhat = (malsEstAB Yhat Zhat).submatrix id Sum.inr := by rfl

@[simp, grind =] theorem fromCols_malsEstA_malsEstB :
    Matrix.fromCols (malsEstA Yhat Zhat) (malsEstB Yhat Zhat) = malsEstAB Yhat Zhat := by
  ext i (j | j) <;> rfl

/-- Closed-form Stage-2 MALS estimator `\hat{C} \hat{D}ᵀ (\hat{D} \hat{D}ᵀ)†` (`LSEstimator2`,
line 591). -/
noncomputable def malsEstSigma : Matrix (LowerTriIdx n) (LowerTriIdx n ⊕ LowerTriIdx m) ℝ :=
  Chat * Dhatᵀ * (Dhat * Dhatᵀ).pinv
theorem malsEstSigma_def : malsEstSigma Chat Dhat = Chat * Dhatᵀ * (Dhat * Dhatᵀ).pinv := by rfl

/-- Left block `\hat{\tilde{Σ}}_A'` of `malsEstSigma` (`LSEstimator2`, line 591). -/
noncomputable def malsEstSigmaA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ :=
  (malsEstSigma Chat Dhat).submatrix id Sum.inl
theorem malsEstSigmaA_def :
    malsEstSigmaA Chat Dhat = (malsEstSigma Chat Dhat).submatrix id Sum.inl := by rfl

/-- Right block `\hat{\tilde{Σ}}_B'` of `malsEstSigma` (`LSEstimator2`, line 591). -/
noncomputable def malsEstSigmaB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ :=
  (malsEstSigma Chat Dhat).submatrix id Sum.inr
theorem malsEstSigmaB_def :
    malsEstSigmaB Chat Dhat = (malsEstSigma Chat Dhat).submatrix id Sum.inr := by rfl
@[simp, grind =] theorem fromCols_malsEstSigmaA_malsEstSigmaB :
    Matrix.fromCols (malsEstSigmaA Chat Dhat) (malsEstSigmaB Chat Dhat) =
      malsEstSigma Chat Dhat := by ext p (q | q) <;> rfl

end DesignAndEstimators

/-- Unconditional Moore–Penrose identity `Zᵀ * (Z * Zᵀ).pinv * (Z * Zᵀ) = Zᵀ`. -/
theorem transpose_mul_pinv_mul_self_mul_transpose {d T : Type*} [Fintype d] [Fintype T]
    (Z : Matrix d T ℝ) : Zᵀ * (Z * Zᵀ).pinv * (Z * Zᵀ) = Zᵀ := by
  classical
  set M : Matrix d d ℝ := Z * Zᵀ
  have hMT : Mᵀ = M := by simp only [M, transpose_mul, transpose_transpose]
  let F : Matrix d T ℝ := Z - M * M.pinv * Z
  have hFF : Fᴴᴴ * Fᴴ = 0 := by
    have hHerm : (M * M.pinv)ᵀ = M * M.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv M).eq
    have h1 : F * Fᵀ = (1 - M * M.pinv) * M * (1 - M * M.pinv)ᵀ := by
      rw [show F = (1 - M * M.pinv) * Z by simp only [F, Matrix.sub_mul, Matrix.one_mul],
        transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Z, ← Matrix.mul_assoc]
    rw [conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial, h1, transpose_sub,
      transpose_one, hHerm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self M, sub_self,
      Matrix.zero_mul]
  have hF0 : F = 0 := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose (Matrix.conjTranspose_mul_self_eq_zero.mp hFF)
  have hpinvT : M.pinvᵀ = M.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hMT] using (Matrix.pinv_conjTranspose M).symm
  simpa only [transpose_mul, hpinvT, hMT, Matrix.mul_assoc] using
    congrArg Matrix.transpose (sub_eq_zero.mp hF0).symm

/-- Unconditional normal equation `(Y * Zᵀ * (Z * Zᵀ).pinv) * (Z * Zᵀ) = Y * Zᵀ`. -/
theorem pinv_normal_equation {p d T : Type*} [Fintype d] [Fintype T]
    (Y : Matrix p T ℝ) (Z : Matrix d T ℝ) : Y * Zᵀ * (Z * Zᵀ).pinv * (Z * Zᵀ) = Y * Zᵀ := by
  rw [Matrix.mul_assoc Y, Matrix.mul_assoc Y, transpose_mul_pinv_mul_self_mul_transpose]

/-- Pythagorean decomposition of the matrix least-squares objective around
`Θ₀ = Y * Zᵀ * (Z * Zᵀ).pinv`. -/
theorem leastSquares_pythagorean {p d T : Type*} [Fintype p] [Fintype d] [Fintype T]
    (Y : Matrix p T ℝ) (Z : Matrix d T ℝ) (Θ : Matrix p d ℝ) :
    ∑ j : T, ‖toLp 2 (fun i ↦ (Y - Θ * Z) i j)‖ ^ 2 =
      ∑ j : T, ‖toLp 2 (fun i ↦ (Y - Y * Zᵀ * (Z * Zᵀ).pinv * Z) i j)‖ ^ 2 +
        ∑ j : T, ‖toLp 2 (fun i ↦ ((Y * Zᵀ * (Z * Zᵀ).pinv - Θ) * Z) i j)‖ ^ 2 := by
  let Θ₀ : Matrix p d ℝ := Y * Zᵀ * (Z * Zᵀ).pinv
  let R : Matrix p T ℝ := Y - Θ₀ * Z; let Δ : Matrix p T ℝ := (Θ₀ - Θ) * Z
  have hRZ : R * Zᵀ = 0 := by
    dsimp only [R, Θ₀]; rw [Matrix.sub_mul, Matrix.mul_assoc, pinv_normal_equation, sub_self]
  have hcross : ∑ j : T, ∑ i : p, R i j * Δ i j = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    calc ∑ j : T, R i j * Δ i j = ∑ j : T, ∑ k : d, (Θ₀ - Θ) i k * (R i j * Z k j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [Δ, Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : d, (Θ₀ - Θ) i k * (R * Zᵀ) i k := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
              simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      _ = 0 := by simp [hRZ]
  have hsq : ∀ M : Matrix p T ℝ,
      ∑ j : T, ‖toLp 2 (fun i ↦ M i j)‖ ^ 2 = ∑ j : T, ∑ i : p, (M i j) ^ 2 := fun M ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [show Y - Θ * Z = R + Δ by simp only [R, Δ, Matrix.sub_mul]; abel, hsq, hsq, hsq]
  have hinner : ∀ j : T, ∑ i : p, ((R + Δ) i j) ^ 2 =
      (∑ i : p, (R i j) ^ 2) + (∑ i : p, (Δ i j) ^ 2) + 2 * ∑ i : p, R i j * Δ i j := fun j ↦ by
    simp_rw [show ∀ i : p, ((R + Δ) i j) ^ 2 = (R i j) ^ 2 + (Δ i j) ^ 2 + 2 * (R i j * Δ i j)
      from fun i ↦ by rw [Matrix.add_apply]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hcross, mul_zero, add_zero]

/-- **Generic matrix least-squares optimality**: `Y * Zᵀ * (Z * Zᵀ).pinv` minimizes
`∑ j, ‖Y_{·,j} - Θ Z_{·,j}‖₂²` over all `Θ`. -/
theorem leastSquares_pinv_minimizes {p d T : Type*} [Fintype p] [Fintype d] [Fintype T]
    (Y : Matrix p T ℝ) (Z : Matrix d T ℝ) (Θ : Matrix p d ℝ) :
    ∑ j : T, ‖toLp 2 (fun i ↦ (Y - Y * Zᵀ * (Z * Zᵀ).pinv * Z) i j)‖ ^ 2 ≤
      ∑ j : T, ‖toLp 2 (fun i ↦ (Y - Θ * Z) i j)‖ ^ 2 := by
  rw [leastSquares_pythagorean Y Z Θ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Uniqueness of the matrix least-squares minimizer under nonsingular Gram matrix**. -/
theorem leastSquares_pinv_unique_of_isUnit {p d T : Type*} [Fintype p] [Fintype d] [Fintype T]
    [DecidableEq d] {Y : Matrix p T ℝ} {Z : Matrix d T ℝ} (hZZ : IsUnit (Z * Zᵀ))
    {Θ : Matrix p d ℝ}
    (hmin : ∑ j : T, ‖toLp 2 (fun i ↦ (Y - Θ * Z) i j)‖ ^ 2 ≤
      ∑ j : T, ‖toLp 2 (fun i ↦ (Y - Y * Zᵀ * (Z * Zᵀ).pinv * Z) i j)‖ ^ 2) :
    Θ = Y * Zᵀ * (Z * Zᵀ).pinv := by
  let Θ₀ : Matrix p d ℝ := Y * Zᵀ * (Z * Zᵀ).pinv
  have hpyth := leastSquares_pythagorean Y Z Θ
  have hsum0 : ∑ j : T, ‖toLp 2 (fun i ↦ ((Θ₀ - Θ) * Z) i j)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hZ0 : (Θ₀ - Θ) * Z = 0 := by
    ext i j
    have hj : ‖toLp 2 (fun r ↦ ((Θ₀ - Θ) * Z) r j)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
    exact congrArg (fun v : EuclideanSpace ℝ p ↦ v.ofLp i) (norm_eq_zero.mp (sq_eq_zero_iff.mp hj))
  have hdiff : Θ₀ - Θ = 0 := by
    calc Θ₀ - Θ = (Θ₀ - Θ) * ((Z * Zᵀ) * (Z * Zᵀ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZZ), Matrix.mul_one]
      _ = ((Θ₀ - Θ) * Z) * Zᵀ * (Z * Zᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZ0, Matrix.zero_mul, Matrix.zero_mul]
  exact (sub_eq_zero.mp hdiff).symm

/-- **Stage-1 MALS least-squares optimality (Algorithm 1, line 14)**. -/
theorem malsEstAB_minimizes_sum_sq {n m ℓ : ℕ} (μ : ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    let Ahat := malsEstA (designY (ℓ := ℓ) μ) (designZ (ℓ := ℓ) μ ν)
    let Bhat := malsEstB (designY (ℓ := ℓ) μ) (designZ (ℓ := ℓ) μ ν)
    ∑ t : Fin ℓ, ‖toLp 2 (μ (t.1 + 1) - (Ahat *ᵥ μ t.1 + Bhat *ᵥ ν t.1))‖ ^ 2 ≤
      ∑ t : Fin ℓ, ‖toLp 2 (μ (t.1 + 1) - (A *ᵥ μ t.1 + B *ᵥ ν t.1))‖ ^ 2 := by
  dsimp only
  have hobj : ∀ (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ),
      ∑ t : Fin ℓ, ‖toLp 2 (μ (t.1 + 1) - (A' *ᵥ μ t.1 + B' *ᵥ ν t.1))‖ ^ 2 =
        ∑ j : Fin ℓ, ‖toLp 2 (fun i ↦
          (designY (ℓ := ℓ) μ - Matrix.fromCols A' B' * designZ (ℓ := ℓ) μ ν) i j)‖ ^ 2 := by
    intro A' B'; rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ext i
    simp only [Fin.revPerm_apply, Matrix.sub_apply, designY_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      designZ_inl_apply, designZ_inr_apply, Pi.sub_apply, Pi.add_apply, mulVec, dotProduct]
  rw [hobj, hobj, fromCols_malsEstA_malsEstB, malsEstAB_def]
  exact leastSquares_pinv_minimizes (designY (ℓ := ℓ) μ) (designZ (ℓ := ℓ) μ ν)
    (Matrix.fromCols A B)

/-- **Stage-2 MALS least-squares optimality (Algorithm 1, line 16)**. -/
theorem malsEstSigma_minimizes_sum_sq {n m ℓ : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (tildeX : ℕ → LowerTriIdx n → ℝ)
    (tildeU : ℕ → LowerTriIdx m → ℝ) (W : ℕ → Fin m × Fin n → ℝ) (W' : ℕ → Fin n × Fin m → ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) :
    let C := designC (ℓ := ℓ) Ahat Bhat tildeX tildeU W W'
    let D := designD (ℓ := ℓ) tildeX tildeU
    let SAhat := malsEstSigmaA C D; let SBhat := malsEstSigmaB C D
    ∑ t : Fin ℓ, ‖toLp 2 (tildeX (t.1 + 1) -
        (tildeA Ahat *ᵥ tildeX t.1 + K_BA Ahat Bhat *ᵥ W t.1 + K_AB Ahat Bhat *ᵥ W' t.1 +
          tildeB Bhat *ᵥ tildeU t.1 + SAhat *ᵥ tildeX t.1 + SBhat *ᵥ tildeU t.1))‖ ^ 2 ≤
      ∑ t : Fin ℓ, ‖toLp 2 (tildeX (t.1 + 1) -
        (tildeA Ahat *ᵥ tildeX t.1 + K_BA Ahat Bhat *ᵥ W t.1 + K_AB Ahat Bhat *ᵥ W' t.1 +
          tildeB Bhat *ᵥ tildeU t.1 + tildeSA *ᵥ tildeX t.1 + tildeSB *ᵥ tildeU t.1))‖ ^ 2 := by
  dsimp only
  set C := designC (ℓ := ℓ) Ahat Bhat tildeX tildeU W W'; set D := designD (ℓ := ℓ) tildeX tildeU
  have hobj : ∀ (SA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
      (SB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ),
      ∑ t : Fin ℓ, ‖toLp 2 (tildeX (t.1 + 1) -
          (tildeA Ahat *ᵥ tildeX t.1 + K_BA Ahat Bhat *ᵥ W t.1 + K_AB Ahat Bhat *ᵥ W' t.1 +
            tildeB Bhat *ᵥ tildeU t.1 + SA *ᵥ tildeX t.1 + SB *ᵥ tildeU t.1))‖ ^ 2 =
        ∑ j : Fin ℓ, ‖toLp 2 (fun p ↦ (C - Matrix.fromCols SA SB * D) p j)‖ ^ 2 := by
    intro SA SB; rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ext p
    simp only [Fin.revPerm_apply, C, D, Matrix.sub_apply, designC_apply, designC_col_def,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, designD_inl_apply, designD_inr_apply,
      Pi.sub_apply, Pi.add_apply, mulVec, dotProduct]; ring
  rw [hobj, hobj, fromCols_malsEstSigmaA_malsEstSigmaB, malsEstSigma_def]
  exact leastSquares_pinv_minimizes C D (Matrix.fromCols tildeSA tildeSB)

private lemma mul_pinv_exact_recovery {p d T : Type*} [Fintype d] [Fintype T] [DecidableEq d]
    {Θ : Matrix p d ℝ} {Y : Matrix p T ℝ} {Z : Matrix d T ℝ}
    (hY : Y = Θ * Z) (hZ : IsUnit (Z * Zᵀ)) : Y * Zᵀ * (Z * Zᵀ).pinv = Θ := by
  rw [Matrix.IsUnit.pinv_eq_inv hZ, hY, Matrix.mul_assoc Θ Z Zᵀ, Matrix.mul_assoc Θ (Z * Zᵀ),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ), Matrix.mul_one]

/-- **Exact Stage-1 noiseless recovery (Section 3.2.1, line 548)**. -/
theorem malsEstAB_exact_recovery {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ : ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ)
    (hstep : ∀ t < ℓ, μ (t + 1) = firstMomentStep A B (μ t) (ν t))
    (hZ : IsUnit (designZ (ℓ := ℓ) μ ν * (designZ (ℓ := ℓ) μ ν)ᵀ)) :
    malsEstAB (designY (ℓ := ℓ) μ) (designZ (ℓ := ℓ) μ ν) = Matrix.fromCols A B ∧
      malsEstA (designY (ℓ := ℓ) μ) (designZ (ℓ := ℓ) μ ν) = A ∧
      malsEstB (designY (ℓ := ℓ) μ) (designZ (ℓ := ℓ) μ ν) = B := by
  have hAB : malsEstAB (designY (ℓ := ℓ) μ) (designZ (ℓ := ℓ) μ ν) = Matrix.fromCols A B := by
    rw [malsEstAB_def]
    exact mul_pinv_exact_recovery (designY_eq_fromCols_mul_designZ A B μ ν hstep) hZ
  exact ⟨hAB, by rw [malsEstA_def, hAB]; ext i j; rfl, by rw [malsEstB_def, hAB]; ext i j; rfl⟩

/-- **Exact Stage-2 noiseless recovery (Section 3.2.1, line 548)**. -/
theorem malsEstSigma_exact_recovery {n m ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX : ℕ → LowerTriIdx n → ℝ)
    (tildeU : ℕ → LowerTriIdx m → ℝ) (W : ℕ → Fin m × Fin n → ℝ) (W' : ℕ → Fin n × Fin m → ℝ)
    (hstep : ∀ t < ℓ, tildeX (t + 1) =
      reducedSecondMomentStep A B tildeSA tildeSB (tildeX t) (tildeU t) (W t) (W' t))
    (hD : IsUnit (designD (ℓ := ℓ) tildeX tildeU * (designD (ℓ := ℓ) tildeX tildeU)ᵀ)) :
    malsEstSigma (designC (ℓ := ℓ) A B tildeX tildeU W W') (designD (ℓ := ℓ) tildeX tildeU) =
        Matrix.fromCols tildeSA tildeSB ∧
      malsEstSigmaA (designC (ℓ := ℓ) A B tildeX tildeU W W') (designD (ℓ := ℓ) tildeX tildeU) =
        tildeSA ∧
      malsEstSigmaB (designC (ℓ := ℓ) A B tildeX tildeU W W') (designD (ℓ := ℓ) tildeX tildeU) =
        tildeSB := by
  have hS :
      malsEstSigma (designC (ℓ := ℓ) A B tildeX tildeU W W') (designD (ℓ := ℓ) tildeX tildeU) =
        Matrix.fromCols tildeSA tildeSB := by
    rw [malsEstSigma_def]
    exact mul_pinv_exact_recovery
      (designC_eq_fromCols_mul_designD A B tildeX tildeU W W' tildeSA tildeSB hstep) hD
  exact ⟨hS, by rw [malsEstSigmaA_def, hS]; ext p q; rfl,
    by rw [malsEstSigmaB_def, hS]; ext p q; rfl⟩

/-! ### 2. Operator-Norm and Perturbation Bounds for `P1`, `Q1`, `tildeA`, `tildeB`, `K_BA`, `K_AB`
-/

/-- Row-orthonormality of the elimination matrix: `P1 n * (P1 n)ᵀ = 1`. -/
@[simp, grind =] theorem P1_mul_P1_transpose (n : ℕ) : P1 n * (P1 n)ᵀ = 1 := by
  ext p p'; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single p.1]
  · simp [P1_apply, Subtype.ext_iff, eq_comm]
  · intro q _ hq; simp [P1_apply, Ne.symm hq]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Spectral norm upper bound `‖P1 n‖ ≤ 1` for all `n : ℕ`. -/
theorem l2_opNorm_P1_le_one (n : ℕ) : ‖P1 n‖ ≤ 1 := by
  have hsq : ‖P1 n‖ ^ 2 ≤ 1 ^ 2 := by
    rw [← l2_opNorm_mul_transpose_self (P1 n), P1_mul_P1_transpose, one_pow, Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Matrix.toEuclideanLin]
  nlinarith [norm_nonneg (P1 n)]

/-- Exact spectral norm `‖P1 n‖ = 1` for `0 < n` (Appendix G, line 3099). -/
theorem l2_opNorm_P1_eq_one {n : ℕ} (hn : 0 < n) : ‖P1 n‖ = 1 := by
  have : Nonempty (LowerTriIdx n) := ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩⟩
  have hsq : ‖P1 n‖ ^ 2 = 1 := by
    rw [← l2_opNorm_mul_transpose_self (P1 n), P1_mul_P1_transpose, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]; exact norm_one
  nlinarith [norm_nonneg (P1 n)]

/-- Sharp spectral norm bound `‖Q1 n‖ ≤ √2` for the duplication matrix `Q1 n`. -/
theorem l2_opNorm_Q1_le_sqrt_two (n : ℕ) : ‖Q1 n‖ ≤ Real.sqrt 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hnorm_lhs :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n × Fin n) (n := LowerTriIdx n)).trans
        LinearMap.toContinuousLinearMap (Q1 n)) x‖ ^ 2 =
        ∑ q : Fin n × Fin n, (x.ofLp (symmPair q)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    change ‖(Q1 n *ᵥ x.ofLp) q‖ ^ 2 = (x.ofLp (symmPair q)) ^ 2
    rw [Q1_mulVec_apply, Real.norm_eq_abs, sq_abs]
  have hsplit : ∑ q : Fin n × Fin n, (x.ofLp (symmPair q)) ^ 2 =
      (∑ p : LowerTriIdx n, (x.ofLp p) ^ 2) +
        ∑ p : StrictPairIdx n, (x.ofLp ⟨p.1, p.2.le⟩) ^ 2 := by
    rw [← Fintype.sum_equiv (lowerTriSumStrictEquivProd n) _
      (fun q ↦ (x.ofLp (symmPair q)) ^ 2) (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun p _ ↦ by
        change (x.ofLp (symmPair p.1)) ^ 2 = _; rw [symmPair_coe]
    · exact Finset.sum_congr rfl fun p _ ↦ by
        change (x.ofLp (symmPair p.1.swap)) ^ 2 = _; rw [symmPair_swap, symmPair_of_le p.2.le]
  have hstrict_le : ∑ p : StrictPairIdx n, (x.ofLp ⟨p.1, p.2.le⟩) ^ 2 ≤
      ∑ p : LowerTriIdx n, (x.ofLp p) ^ 2 := by
    rw [← Fintype.sum_equiv (strictSumDiagEquivLowerTri n) _ (fun p ↦ (x.ofLp p) ^ 2)
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hxsq : ‖x‖ ^ 2 = ∑ p : LowerTriIdx n, (x.ofLp p) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_lhs, hsplit, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hxsq]; linarith

/-- Spectral norm bound `‖Q1 n‖ ≤ 2` used in Appendix G (line 3099). -/
theorem l2_opNorm_Q1_le_two (n : ℕ) : ‖Q1 n‖ ≤ 2 :=
  (l2_opNorm_Q1_le_sqrt_two n).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

private lemma l2_opNorm_P1_mul_le {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Fin n × Fin n) α ℝ) : ‖P1 n * M‖ ≤ ‖M‖ :=
  (l2_opNorm_mul_le _ _).trans <|
    (mul_le_mul_of_nonneg_right (l2_opNorm_P1_le_one n) (norm_nonneg _)).trans_eq (one_mul _)

private lemma l2_opNorm_P1_mul_mul_Q1_le {n m : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ) : ‖P1 n * M * Q1 m‖ ≤ Real.sqrt 2 * ‖M‖ :=
  (l2_opNorm_mul_le _ _).trans <|
    (mul_le_mul (l2_opNorm_P1_mul_le M) (l2_opNorm_Q1_le_sqrt_two m) (norm_nonneg _)
      (norm_nonneg _)).trans_eq (mul_comm _ _)

private lemma le_two_of_sqrt_two {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ Real.sqrt 2 * c) : x ≤ 2 * c :=
  h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hc)

/-- Sharp and coarse operator-norm bounds for `tildeA`, `tildeB`, `K_BA`, and `K_AB`. -/
theorem l2_opNorm_tildeA_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖tildeA A‖ ≤ Real.sqrt 2 * ‖A‖ ^ 2 := by
  rw [tildeA_def]; simpa only [l2_opNorm_kronecker, sq] using l2_opNorm_P1_mul_mul_Q1_le (A ⊗ₖ A)
theorem l2_opNorm_tildeA_le_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖tildeA A‖ ≤ 2 * ‖A‖ ^ 2 := le_two_of_sqrt_two (sq_nonneg _) (l2_opNorm_tildeA_le A)
theorem l2_opNorm_tildeB_le {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    ‖tildeB B‖ ≤ Real.sqrt 2 * ‖B‖ ^ 2 := by
  rw [tildeB_def, Q2_def]
  simpa only [l2_opNorm_kronecker, sq] using l2_opNorm_P1_mul_mul_Q1_le (B ⊗ₖ B)
theorem l2_opNorm_tildeB_le_two {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    ‖tildeB B‖ ≤ 2 * ‖B‖ ^ 2 := le_two_of_sqrt_two (sq_nonneg _) (l2_opNorm_tildeB_le B)
theorem l2_opNorm_K_BA_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ‖K_BA A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [K_BA_def]
  exact (l2_opNorm_P1_mul_le (B ⊗ₖ A)).trans_eq (by rw [l2_opNorm_kronecker, mul_comm])
theorem l2_opNorm_K_AB_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ‖K_AB A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [K_AB_def]; exact (l2_opNorm_P1_mul_le (A ⊗ₖ B)).trans_eq (l2_opNorm_kronecker A B)

/-- Bilinear expansion and perturbation bound for Kronecker products (Appendix G, lines 3101–3128).
-/
theorem kronecker_sub_kronecker {m n p q : Type*} (Ahat A : Matrix m n ℝ)
    (Bhat B : Matrix p q ℝ) :
    Ahat ⊗ₖ Bhat - A ⊗ₖ B = (Ahat - A) ⊗ₖ (Bhat - B) + (Ahat - A) ⊗ₖ B + A ⊗ₖ (Bhat - B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]; ring
theorem l2_opNorm_kronecker_sub_le {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq n] [DecidableEq q] (Ahat A : Matrix m n ℝ) (Bhat B : Matrix p q ℝ) :
    ‖Ahat ⊗ₖ Bhat - A ⊗ₖ B‖ ≤ ‖Ahat - A‖ * ‖Bhat - B‖ + ‖A‖ * ‖Bhat - B‖ + ‖B‖ * ‖Ahat - A‖ := by
  rw [kronecker_sub_kronecker]
  exact (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans_eq <| by
    simp only [l2_opNorm_kronecker]; ring

/-- Perturbation bounds for `tildeA`, `tildeB`, `K_BA`, and `K_AB` (Appendix G, lines 3101–3128).
-/
theorem l2_opNorm_tildeA_sub_le {n : ℕ} (Ahat A : Matrix (Fin n) (Fin n) ℝ) :
    ‖tildeA Ahat - tildeA A‖ ≤ Real.sqrt 2 * (‖Ahat - A‖ ^ 2 + 2 * ‖A‖ * ‖Ahat - A‖) := by
  rw [show tildeA Ahat - tildeA A = P1 n * (Ahat ⊗ₖ Ahat - A ⊗ₖ A) * Q1 n by
    simp only [tildeA_def, Matrix.mul_sub, Matrix.sub_mul]]
  exact (l2_opNorm_P1_mul_mul_Q1_le _).trans <| (mul_le_mul_of_nonneg_left
    (l2_opNorm_kronecker_sub_le Ahat A Ahat A) (Real.sqrt_nonneg 2)).trans_eq (by ring)
theorem l2_opNorm_tildeA_sub_le_two {n : ℕ} (Ahat A : Matrix (Fin n) (Fin n) ℝ) :
    ‖tildeA Ahat - tildeA A‖ ≤ 2 * (‖Ahat - A‖ ^ 2 + 2 * ‖A‖ * ‖Ahat - A‖) :=
  le_two_of_sqrt_two (by positivity) (l2_opNorm_tildeA_sub_le Ahat A)
theorem l2_opNorm_tildeB_sub_le {n m : ℕ} (Bhat B : Matrix (Fin n) (Fin m) ℝ) :
    ‖tildeB Bhat - tildeB B‖ ≤ Real.sqrt 2 * (‖Bhat - B‖ ^ 2 + 2 * ‖B‖ * ‖Bhat - B‖) := by
  rw [show tildeB Bhat - tildeB B = P1 n * (Bhat ⊗ₖ Bhat - B ⊗ₖ B) * Q1 m by
    simp only [tildeB_def, Q2_def, Matrix.mul_sub, Matrix.sub_mul]]
  exact (l2_opNorm_P1_mul_mul_Q1_le _).trans <| (mul_le_mul_of_nonneg_left
    (l2_opNorm_kronecker_sub_le Bhat B Bhat B) (Real.sqrt_nonneg 2)).trans_eq (by ring)
theorem l2_opNorm_tildeB_sub_le_two {n m : ℕ} (Bhat B : Matrix (Fin n) (Fin m) ℝ) :
    ‖tildeB Bhat - tildeB B‖ ≤ 2 * (‖Bhat - B‖ ^ 2 + 2 * ‖B‖ * ‖Bhat - B‖) :=
  le_two_of_sqrt_two (by positivity) (l2_opNorm_tildeB_sub_le Bhat B)
theorem l2_opNorm_K_BA_sub_le {n m : ℕ} (Ahat A : Matrix (Fin n) (Fin n) ℝ)
    (Bhat B : Matrix (Fin n) (Fin m) ℝ) :
    ‖K_BA Ahat Bhat - K_BA A B‖ ≤
      ‖Ahat - A‖ * ‖Bhat - B‖ + ‖A‖ * ‖Bhat - B‖ + ‖B‖ * ‖Ahat - A‖ := by
  rw [show K_BA Ahat Bhat - K_BA A B = P1 n * (Bhat ⊗ₖ Ahat - B ⊗ₖ A) by
    simp only [K_BA_def, Matrix.mul_sub]]
  exact (l2_opNorm_P1_mul_le _).trans <|
    (l2_opNorm_kronecker_sub_le Bhat B Ahat A).trans_eq (by ring)
theorem l2_opNorm_K_AB_sub_le {n m : ℕ} (Ahat A : Matrix (Fin n) (Fin n) ℝ)
    (Bhat B : Matrix (Fin n) (Fin m) ℝ) :
    ‖K_AB Ahat Bhat - K_AB A B‖ ≤
      ‖Ahat - A‖ * ‖Bhat - B‖ + ‖A‖ * ‖Bhat - B‖ + ‖B‖ * ‖Ahat - A‖ := by
  rw [show K_AB Ahat Bhat - K_AB A B = P1 n * (Ahat ⊗ₖ Bhat - A ⊗ₖ B) by
    simp only [K_AB_def, Matrix.mul_sub]]
  exact (l2_opNorm_P1_mul_le _).trans (l2_opNorm_kronecker_sub_le Ahat A Bhat B)

section BlockColNorms

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]

/-- Block-column spectral norm projection bounds (`lines 3089–3090`). -/
theorem l2_opNorm_left_le_fromCols (A : Matrix p q ℝ) (B : Matrix p r ℝ) :
    ‖A‖ ≤ ‖Matrix.fromCols A B‖ := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : EuclideanSpace ℝ (q ⊕ r) := toLp 2 (Sum.elim x.ofLp 0)
  have hy : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp (by
    simp [y, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  change ‖(EuclideanSpace.equiv p ℝ).symm (A *ᵥ x.ofLp)‖ ≤ ‖Matrix.fromCols A B‖ * ‖x‖
  simpa only [show Matrix.fromCols A B *ᵥ y.ofLp = A *ᵥ x.ofLp by simp [y], hy] using
    (Matrix.fromCols A B).l2_opNorm_mulVec y
theorem l2_opNorm_right_le_fromCols (A : Matrix p q ℝ) (B : Matrix p r ℝ) :
    ‖B‖ ≤ ‖Matrix.fromCols A B‖ := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : EuclideanSpace ℝ (q ⊕ r) := toLp 2 (Sum.elim 0 x.ofLp)
  have hy : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp (by
    simp [y, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  change ‖(EuclideanSpace.equiv p ℝ).symm (B *ᵥ x.ofLp)‖ ≤ ‖Matrix.fromCols A B‖ * ‖x‖
  simpa only [show Matrix.fromCols A B *ᵥ y.ofLp = B *ᵥ x.ofLp by simp [y], hy] using
    (Matrix.fromCols A B).l2_opNorm_mulVec y
theorem l2_opNorm_sub_left_le_fromCols (Ahat A : Matrix p q ℝ) (Bhat B : Matrix p r ℝ) :
    ‖Ahat - A‖ ≤ ‖Matrix.fromCols Ahat Bhat - Matrix.fromCols A B‖ := by
  rw [show Matrix.fromCols Ahat Bhat - Matrix.fromCols A B =
    Matrix.fromCols (Ahat - A) (Bhat - B) by ext i (j | j) <;> rfl]
  exact l2_opNorm_left_le_fromCols (Ahat - A) (Bhat - B)
theorem l2_opNorm_sub_right_le_fromCols (Ahat A : Matrix p q ℝ) (Bhat B : Matrix p r ℝ) :
    ‖Bhat - B‖ ≤ ‖Matrix.fromCols Ahat Bhat - Matrix.fromCols A B‖ := by
  rw [show Matrix.fromCols Ahat Bhat - Matrix.fromCols A B =
    Matrix.fromCols (Ahat - A) (Bhat - B) by ext i (j | j) <;> rfl]
  exact l2_opNorm_right_le_fromCols (Ahat - A) (Bhat - B)

end BlockColNorms

/-! ### 3. Sections 4.1–4.2 Benchmark, Additive-Noise Augmentation, and RLS Residuals -/

/-- Nominal state matrix `A` of Section 4.1 (`arxiv.tex`, line 876). -/
noncomputable def simA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 / 5 | 1, 0 => 0 | 1, 1 => 1
theorem simA_apply (i j : Fin 2) :
    simA i j = match i, j with | 0, 0 => 1 | 0, 1 => 1 / 5 | 1, 0 => 0 | 1, 1 => 1 := by rfl

/-- Nominal input matrix `B` of Section 4.1 (`arxiv.tex`, line 880). -/
noncomputable def simB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | 0 => 4 / 5 | 1 => 1
theorem simB_apply (i : Fin 2) (j : Fin 1) :
    simB i j = match i with | 0 => 4 / 5 | 1 => 1 := by rfl

/-- One-parameter family `Σ_A(α)` of state-noise covariance matrices in Section 4.1
(`arxiv.tex`, lines 912–925). -/
noncomputable def simSigmaA_of_param (α : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 / 40 : ℝ) • Matrix.of fun (u v : Fin 2 × Fin 2) ↦ match u, v with
    | (0, 0), (0, 0) | (1, 1), (1, 1) => (8 : ℝ) | (0, 0), (0, 1) | (0, 1), (0, 0) => (-2 : ℝ)
    | (0, 1), (0, 1) => (16 : ℝ) | (1, 0), (1, 0) => (2 : ℝ)
    | (0, 0), (1, 1) | (1, 1), (0, 0) => 1 + α | (0, 1), (1, 0) | (1, 0), (0, 1) => 1 - α
    | _, _ => (0 : ℝ)
theorem simSigmaA_of_param_apply (α : ℝ) (u v : Fin 2 × Fin 2) :
    simSigmaA_of_param α u v = (1 / 40 : ℝ) * match u, v with
      | (0, 0), (0, 0) | (1, 1), (1, 1) => (8 : ℝ) | (0, 0), (0, 1) | (0, 1), (0, 0) => (-2 : ℝ)
      | (0, 1), (0, 1) => (16 : ℝ) | (1, 0), (1, 0) => (2 : ℝ)
      | (0, 0), (1, 1) | (1, 1), (0, 0) => 1 + α | (0, 1), (1, 0) | (1, 0), (0, 1) => 1 - α
      | _, _ => (0 : ℝ) := by rfl

/-- Benchmark state-noise covariance `Σ_A = Σ_A(-1)` of Section 4.1 (`arxiv.tex`, line 883). -/
noncomputable def simSigmaA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := simSigmaA_of_param (-1)
theorem simSigmaA_def : simSigmaA = simSigmaA_of_param (-1) := by rfl
theorem simSigmaA_of_param_neg_one : simSigmaA_of_param (-1) = simSigmaA := by rfl

/-- Benchmark input-noise covariance `Σ_B` of Section 4.1 (`arxiv.tex`, line 890). -/
noncomputable def simSigmaB : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  (1 / 40 : ℝ) • Matrix.of fun (u v : Fin 1 × Fin 2) ↦ match u.2, v.2 with
    | 0, 0 => (5 : ℝ) | 0, 1 | 1, 0 => (-2 : ℝ) | 1, 1 => (20 : ℝ)
theorem simSigmaB_apply (u v : Fin 1 × Fin 2) :
    simSigmaB u v = (1 / 40 : ℝ) * match u.2, v.2 with
      | 0, 0 => (5 : ℝ) | 0, 1 | 1, 0 => (-2 : ℝ) | 1, 1 => (20 : ℝ) := by rfl

/-- Reduced target matrix `\tilde{Σ}_A'` of Section 4.1 (`eq_simulation_example1_tildeSAB`,
line 898). -/
noncomputable def simTildeSigmaA' : Matrix (LowerTriIdx 2) (LowerTriIdx 2) ℝ :=
  (1 / 40 : ℝ) • Matrix.of fun (p q : LowerTriIdx 2) ↦ match p.1, q.1 with
    | (0, 0), (0, 0) | (1, 1), (1, 1) => (8 : ℝ) | (0, 0), (1, 1) | (0, 1), (0, 1) => (2 : ℝ)
    | (0, 1), (0, 0) => (-2 : ℝ) | (1, 1), (0, 0) => (16 : ℝ) | _, _ => (0 : ℝ)
theorem simTildeSigmaA'_apply (p q : LowerTriIdx 2) :
    simTildeSigmaA' p q = (1 / 40 : ℝ) * match p.1, q.1 with
      | (0, 0), (0, 0) | (1, 1), (1, 1) => (8 : ℝ) | (0, 0), (1, 1) | (0, 1), (0, 1) => (2 : ℝ)
      | (0, 1), (0, 0) => (-2 : ℝ) | (1, 1), (0, 0) => (16 : ℝ) | _, _ => (0 : ℝ) := by rfl

/-- Reduced target matrix `\tilde{Σ}_B'` of Section 4.1 (`eq_simulation_example1_tildeSAB`,
line 904). -/
noncomputable def simTildeSigmaB' : Matrix (LowerTriIdx 2) (LowerTriIdx 1) ℝ :=
  (1 / 40 : ℝ) • Matrix.of fun (p : LowerTriIdx 2) (_ : LowerTriIdx 1) ↦
    match p.1 with | (0, 0) => (5 : ℝ) | (0, 1) => (-2 : ℝ) | (1, 1) => (20 : ℝ) | _ => (0 : ℝ)
theorem simTildeSigmaB'_apply (p : LowerTriIdx 2) (q : LowerTriIdx 1) :
    simTildeSigmaB' p q = (1 / 40 : ℝ) * match p.1 with
      | (0, 0) => (5 : ℝ) | (0, 1) => (-2 : ℝ) | (1, 1) => (20 : ℝ) | _ => (0 : ℝ) := by rfl

private lemma pos_of_four_sq {a b c d w x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hzero : w = 0 → x = 0 → y = 0 → z = 0 → False) :
    0 < (1 / 40 : ℝ) * (a * w ^ 2 + b * x ^ 2 + c * y ^ 2 + d * z ^ 2) := by
  by_contra hle; have hle' := not_lt.mp hle
  have h0 : ∀ {k u : ℝ}, 0 < k → k * u ^ 2 ≤ 0 → u = 0 := fun hk hu ↦ by
    by_contra hne; linarith [mul_pos hk (sq_pos_of_ne_zero hne)]
  have ha' := mul_nonneg ha.le (sq_nonneg w); have hb' := mul_nonneg hb.le (sq_nonneg x)
  have hc' := mul_nonneg hc.le (sq_nonneg y); have hd' := mul_nonneg hd.le (sq_nonneg z)
  exact hzero (h0 ha (by linarith)) (h0 hb (by linarith))
    (h0 hc (by linarith)) (h0 hd (by linarith))

private lemma simSigmaA_of_param_isHermitian (α : ℝ) : (simSigmaA_of_param α).IsHermitian :=
  IsHermitian.ext fun ⟨i, j⟩ ⟨k, l⟩ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [simSigmaA_of_param_apply]

/-- `simSigmaA` and `simSigmaB` are strictly positive definite (hence positive semidefinite). -/
theorem simSigmaA_posDef : simSigmaA.PosDef := by
  rw [simSigmaA_def, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨simSigmaA_of_param_isHermitian (-1), fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ simSigmaA_of_param (-1) *ᵥ x = (1 / 40 : ℝ) *
      (8 * (x (0, 0) - x (0, 1) / 4) ^ 2 + 2 * (x (1, 0) + x (0, 1)) ^ 2 +
        27 / 2 * (x (0, 1)) ^ 2 + 8 * (x (1, 1)) ^ 2) by
    simp [simSigmaA_of_param_apply, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring]
  refine pos_of_four_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun h1 h2 h3 h4 ↦
    hx (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
      Pi.zero_apply] <;> linarith)
theorem simSigmaA_posSemidef : simSigmaA.PosSemidef := simSigmaA_posDef.posSemidef
theorem simSigmaB_posDef : simSigmaB.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.ext fun ⟨i, j⟩ ⟨k, l⟩ ↦ by
    fin_cases i; fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [simSigmaB_apply],
    fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ simSigmaB *ᵥ x =
      (1 / 40 : ℝ) * (5 * (x (0, 0) - 2 / 5 * x (0, 1)) ^ 2 + 96 / 5 * (x (0, 1)) ^ 2) by
    simp [simSigmaB_apply, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; ring]
  by_contra hle; have hle' := not_lt.mp hle
  have h01 : x (0, 1) = 0 := by
    nlinarith [sq_nonneg (x (0, 0) - 2 / 5 * x (0, 1)), sq_nonneg (x (0, 1))]
  have h00 : x (0, 0) = 0 := by
    nlinarith [sq_nonneg (x (0, 0) - 2 / 5 * x (0, 1)), sq_nonneg (x (0, 1))]
  exact hx (by ext ⟨i, j⟩; fin_cases i; fin_cases j <;> assumption)
theorem simSigmaB_posSemidef : simSigmaB.PosSemidef := simSigmaB_posDef.posSemidef

/-- Exact verification of `eq_simulation_example1_tildeSAB` (`lines 898–907`). -/
theorem tildeSigmaA'_simSigmaA : tildeSigmaA' (blockReshapeG simSigmaA) = simTildeSigmaA' := by
  ext ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hkl).elim
    | simp [simSigmaA_def, tildeSigmaA'_def, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, P1_apply, Q1_apply, blockReshapeG_apply, simSigmaA_of_param_apply,
        simTildeSigmaA'_apply, one_add_one_eq_two]
theorem tildeSigmaB'_simSigmaB : tildeSigmaB' (blockReshapeG simSigmaB) = simTildeSigmaB' := by
  ext ⟨⟨i, j⟩, hij⟩ ⟨⟨p, q⟩, hpq⟩
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    first
    | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    | (simp only [tildeSigmaB'_def, Q2_def, mul_Q1_diag, P1_mul_apply, blockReshapeG_apply,
        simSigmaB_apply, simTildeSigmaB'_apply]; norm_num)

/-- `simSigmaA_of_param α` coincides with `SigmaA_of_alpha` at parameter `α / 40`. -/
theorem simSigmaA_of_param_eq_SigmaA_of_alpha (α : ℝ) :
    simSigmaA_of_param α =
      SigmaA_of_alpha (tildeSigmaA' (blockReshapeG simSigmaA)) (fun _ _ ↦ α / 40) := by
  have hSymm : simSigmaA.IsSymm := simSigmaA_posDef.isHermitian.isSymm
  have hαStar : alphaStar simSigmaA = fun _ _ ↦ (-1 / 40 : ℝ) := by
    ext ij kl; rw [strictPairIdx_two_eq ij, strictPairIdx_two_eq kl, alphaStar_apply]
    change (simSigmaA (0, 0) (1, 1) - simSigmaA (1, 0) (0, 1)) / 2 = -1 / 40
    simp [simSigmaA_def, simSigmaA_of_param_apply]; norm_num
  have hdecomp :
      SigmaA_of_alpha (tildeSigmaA' (blockReshapeG simSigmaA)) (fun _ _ ↦ α / 40) =
        simSigmaA + blockReshapeF (E_alpha (fun _ _ ↦ (α + 1) / 40)) := by
    rw [show (fun _ _ : StrictPairIdx 2 ↦ α / 40) = alphaStar simSigmaA + fun _ _ ↦ (α + 1) / 40 by
        rw [hαStar]; ext _ _; simp only [Pi.add_apply]; ring,
      SigmaA_of_alpha_def, E_alpha_add, ← add_assoc, blockReshapeF_add, ← SigmaA_of_alpha_def,
      SigmaA_of_alpha_alphaStar hSymm]
  have h01 : (0 : Fin 2) < 1 := by decide
  have hE01 : E_alpha (fun _ _ : StrictPairIdx 2 ↦ (α + 1) / 40) (0, 1) (0, 1) = (α + 1) / 40 :=
    E_alpha_of_lt_of_lt _ h01 h01
  have hE10_01 : E_alpha (fun _ _ : StrictPairIdx 2 ↦ (α + 1) / 40) (1, 0) (0, 1) =
      -((α + 1) / 40) := by change E_alpha _ (0, 1).swap (0, 1) = _; rw [E_alpha_swap_left, hE01]
  have hE01_10 : E_alpha (fun _ _ : StrictPairIdx 2 ↦ (α + 1) / 40) (0, 1) (1, 0) =
      -((α + 1) / 40) := by change E_alpha _ (0, 1) (0, 1).swap = _; rw [E_alpha_swap_right, hE01]
  have hE10_10 : E_alpha (fun _ _ : StrictPairIdx 2 ↦ (α + 1) / 40) (1, 0) (1, 0) =
      (α + 1) / 40 := by change E_alpha _ (0, 1).swap (0, 1).swap = _; rw [E_alpha_swap_both, hE01]
  rw [hdecomp, simSigmaA_def]; ext ⟨j, i⟩ ⟨l, k⟩
  fin_cases j <;> fin_cases i <;> fin_cases l <;> fin_cases k <;>
    simp [simSigmaA_of_param_apply, blockReshapeF_apply, hE01, hE10_01, hE01_10, hE10_10] <;> ring

/-- At `α = 1`, `simSigmaA_of_param 1` is strictly positive definite and in `equivClassA`. -/
theorem simSigmaA_of_param_one_posDef : (simSigmaA_of_param 1).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨simSigmaA_of_param_isHermitian 1, fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ simSigmaA_of_param 1 *ᵥ x = (1 / 40 : ℝ) *
      (8 * (x (1, 1) + x (0, 0) / 4) ^ 2 + 16 * (x (0, 1) - x (0, 0) / 8) ^ 2 +
        29 / 4 * (x (0, 0)) ^ 2 + 2 * (x (1, 0)) ^ 2) by
    simp [simSigmaA_of_param_apply, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring]
  refine pos_of_four_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun h1 h2 h3 h4 ↦
    hx (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
      Pi.zero_apply] <;> linarith)
theorem simSigmaA_of_param_one_mem_equivClassA :
    simSigmaA_of_param 1 ∈ equivClassA (tildeSigmaA' (blockReshapeG simSigmaA)) :=
  ⟨fun _ _ ↦ 1 / 40, simSigmaA_of_param_eq_SigmaA_of_alpha 1,
    simSigmaA_of_param_one_posDef.posSemidef⟩

section AdditiveNoiseAndRLS

section Residual1

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (Abar : Matrix (Fin n) (Fin n) ℝ) (Bbar : Matrix (Fin n) (Fin m) ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ)

/-- **Additive-noise block augmentation (`eq_additive_noise`, lines 950–957)**. -/
theorem additiveNoise_block_eq (w : Fin n → ℝ) :
    systemStep A B Abar Bbar x u + w = (A + Abar) *ᵥ x +
      (Matrix.fromCols B (0 : Matrix (Fin n) (Fin 1) ℝ) +
        Matrix.fromCols Bbar (Matrix.of fun i (_ : Fin 1) ↦ w i)) *ᵥ
        Sum.elim u (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  ext i; rw [Pi.add_apply, systemStep_eq, Pi.add_apply, Pi.add_apply, add_assoc]; congr 1
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.zero_apply,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_add, mul_one]
theorem systemStep_add_additiveNoise (w : Fin n → ℝ) :
    systemStep A B Abar Bbar x u + w =
      systemStep A
        ((Matrix.fromCols B (0 : Matrix (Fin n) (Fin 1) ℝ)).submatrix id finSumFinEquiv.symm) Abar
        ((Matrix.fromCols Bbar (Matrix.of fun i (_ : Fin 1) ↦ w i)).submatrix id
          finSumFinEquiv.symm)
        x (Sum.elim u (fun _ : Fin 1 ↦ (1 : ℝ)) ∘ finSumFinEquiv.symm) := by
  rw [additiveNoise_block_eq, systemStep_eq]
  ext i; simp only [Pi.add_apply, mulVec, dotProduct]; congr 1
  rw [← Fintype.sum_equiv finSumFinEquiv.symm]; intro k; simp [Matrix.submatrix_apply]

/-- Stage-1 RLS residual `w^{(1)}_t = Abar_t x_t + Bbar_t u_t` and step identity (line 968). -/
def rlsResidual1 : Fin n → ℝ := Abar *ᵥ x + Bbar *ᵥ u
theorem rlsResidual1_def : rlsResidual1 Abar Bbar x u = Abar *ᵥ x + Bbar *ᵥ u := by rfl
theorem systemStep_eq_add_rlsResidual1 :
    systemStep A B Abar Bbar x u = A *ᵥ x + B *ᵥ u + rlsResidual1 Abar Bbar x u := by
  ext i; simp only [systemStep_eq, rlsResidual1_def, add_mulVec, Pi.add_apply]; ring

end Residual1

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (E_AA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
  (E_BB : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
  (Abar : Matrix (Fin n) (Fin n) ℝ) (Bbar : Matrix (Fin n) (Fin m) ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ)

/-- Stage-2 RLS residual `w^{(2)}_t` and step identity (Section 4.2, lines 972–986). -/
def rlsResidual2 : LowerTriIdx n → ℝ :=
  (P1 n * ((A + Abar) ⊗ₖ (A + Abar) - E_AA) * Q1 n) *ᵥ (P1 n *ᵥ vect (outerMat x x)) +
    (P1 n * ((B + Bbar) ⊗ₖ (B + Bbar) - E_BB) * Q2 m) *ᵥ (P2 m *ᵥ vect (outerMat u u)) +
    (P1 n * (B ⊗ₖ Abar + Bbar ⊗ₖ A + Bbar ⊗ₖ Abar)) *ᵥ vect (outerMat x u) +
    (P1 n * (A ⊗ₖ Bbar + Abar ⊗ₖ B + Abar ⊗ₖ Bbar)) *ᵥ vect (outerMat u x)
theorem rlsResidual2_def : rlsResidual2 A B E_AA E_BB Abar Bbar x u =
    (P1 n * ((A + Abar) ⊗ₖ (A + Abar) - E_AA) * Q1 n) *ᵥ (P1 n *ᵥ vect (outerMat x x)) +
      (P1 n * ((B + Bbar) ⊗ₖ (B + Bbar) - E_BB) * Q2 m) *ᵥ (P2 m *ᵥ vect (outerMat u u)) +
      (P1 n * (B ⊗ₖ Abar + Bbar ⊗ₖ A + Bbar ⊗ₖ Abar)) *ᵥ vect (outerMat x u) +
      (P1 n * (A ⊗ₖ Bbar + Abar ⊗ₖ B + Abar ⊗ₖ Bbar)) *ᵥ vect (outerMat u x) := by rfl
theorem P1_mulVec_vec_outerMat_systemStep_eq_add_rlsResidual2 :
    P1 n *ᵥ vect (outerMat (systemStep A B Abar Bbar x u) (systemStep A B Abar Bbar x u)) =
      (P1 n * E_AA * Q1 n) *ᵥ (P1 n *ᵥ vect (outerMat x x)) +
        (P1 n * E_BB * Q2 m) *ᵥ (P2 m *ᵥ vect (outerMat u u)) +
        K_BA A B *ᵥ vect (outerMat x u) + K_AB A B *ᵥ vect (outerMat u x) +
        rlsResidual2 A B E_AA E_BB Abar Bbar x u := by
  have hQPx : Q1 n *ᵥ (P1 n *ᵥ Matrix.vec (outerMat x x)) = Matrix.vec (outerMat x x) := by
    rw [mulVec_mulVec, ← T1_def, T1_mulVec_vec (isSymm_outerMat_self x)]
  have hQPu : Q2 m *ᵥ (P2 m *ᵥ Matrix.vec (outerMat u u)) = Matrix.vec (outerMat u u) := by
    rw [Q2_def, P2_def, mulVec_mulVec, ← T1_def, T1_mulVec_vec (isSymm_outerMat_self u)]
  have htermA : (P1 n * E_AA * Q1 n) *ᵥ (P1 n *ᵥ vect (outerMat x x)) +
      (P1 n * ((A + Abar) ⊗ₖ (A + Abar) - E_AA) * Q1 n) *ᵥ (P1 n *ᵥ vect (outerMat x x)) =
      P1 n *ᵥ (((A + Abar) ⊗ₖ (A + Abar)) *ᵥ vect (outerMat x x)) := by
    rw [← add_mulVec, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, ← mulVec_mulVec,
      ← mulVec_mulVec, hQPx]
  have htermB : (P1 n * E_BB * Q2 m) *ᵥ (P2 m *ᵥ vect (outerMat u u)) +
      (P1 n * ((B + Bbar) ⊗ₖ (B + Bbar) - E_BB) * Q2 m) *ᵥ (P2 m *ᵥ vect (outerMat u u)) =
      P1 n *ᵥ (((B + Bbar) ⊗ₖ (B + Bbar)) *ᵥ vect (outerMat u u)) := by
    rw [← add_mulVec, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, ← mulVec_mulVec,
      ← mulVec_mulVec, hQPu]
  have htermBA : K_BA A B *ᵥ vect (outerMat x u) +
      (P1 n * (B ⊗ₖ Abar + Bbar ⊗ₖ A + Bbar ⊗ₖ Abar)) *ᵥ vect (outerMat x u) =
      P1 n *ᵥ (((B + Bbar) ⊗ₖ (A + Abar)) *ᵥ vect (outerMat x u)) := by
    rw [K_BA_def, ← add_mulVec, ← Matrix.mul_add, show B ⊗ₖ A + (B ⊗ₖ Abar + Bbar ⊗ₖ A +
      Bbar ⊗ₖ Abar) = (B + Bbar) ⊗ₖ (A + Abar) by ext ⟨_, _⟩ ⟨_, _⟩; simp; ring, mulVec_mulVec]
  have htermAB : K_AB A B *ᵥ vect (outerMat u x) +
      (P1 n * (A ⊗ₖ Bbar + Abar ⊗ₖ B + Abar ⊗ₖ Bbar)) *ᵥ vect (outerMat u x) =
      P1 n *ᵥ (((A + Abar) ⊗ₖ (B + Bbar)) *ᵥ vect (outerMat u x)) := by
    rw [K_AB_def, ← add_mulVec, ← Matrix.mul_add, show A ⊗ₖ B + (A ⊗ₖ Bbar + Abar ⊗ₖ B +
      Abar ⊗ₖ Bbar) = (A + Abar) ⊗ₖ (B + Bbar) by ext ⟨_, _⟩ ⟨_, _⟩; simp; ring, mulVec_mulVec]
  change P1 n *ᵥ Matrix.vec (outerMat (systemStep A B Abar Bbar x u)
    (systemStep A B Abar Bbar x u)) = _
  rw [vec_outerMat_systemStep, mulVec_add, mulVec_add, mulVec_add, ← htermA, ← htermB,
    ← htermBA, ← htermAB, rlsResidual2_def]; abel

end AdditiveNoiseAndRLS

private lemma integrable_and_integral_mulVec_eq_zero_of_indep {Ω p q : Type*} [MeasurableSpace Ω]
    [Fintype p] [Fintype q] {μ : Measure Ω} {M : Ω → Matrix p q ℝ} {v : Ω → q → ℝ}
    (hind : M ⟂ᵢ[μ] v) (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ)
    (hv_int : ∀ j, Integrable (fun ω ↦ v ω j) μ) (hM_zero : ∀ i j, (∫ ω, M ω i j ∂μ) = 0) :
    Integrable (fun ω ↦ M ω *ᵥ v ω) μ ∧ (∫ ω, M ω *ᵥ v ω ∂μ) = 0 := by
  have hind' : ∀ i j, (fun ω ↦ M ω i j) ⟂ᵢ[μ] (fun ω ↦ v ω j) := fun i j ↦
    hind.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)) (measurable_pi_apply j)
  have hint' : ∀ i j, Integrable (fun ω ↦ M ω i j * v ω j) μ := fun i j ↦
    (hind' i j).integrable_mul (hM_int i j) (hv_int j)
  have hpi : ∀ i, Integrable (fun ω ↦ (M ω *ᵥ v ω) i) μ := fun i ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint' i j
  refine ⟨MeasureTheory.integrable_pi_iff.mpr hpi, ?_⟩
  ext i; rw [MeasureTheory.eval_integral hpi, Pi.zero_apply]
  simp only [mulVec, dotProduct]; rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint' i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(hind' i j).integral_fun_mul_eq_mul_integral (hM_int i j).aestronglyMeasurable
    (hv_int j).aestronglyMeasurable, hM_zero i j, zero_mul]

/-- Zero expectation of `rlsResidual1` under zero-mean independent noise (line 970). -/
theorem integral_rlsResidual1_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ}
    (Abar : Ω → Matrix (Fin n) (Fin n) ℝ) (Bbar : Ω → Matrix (Fin n) (Fin m) ℝ)
    (x : Ω → Fin n → ℝ) (u : Ω → Fin m → ℝ) (hAx : Abar ⟂ᵢ[μ] x) (hBu : Bbar ⟂ᵢ[μ] u)
    (hAbar_int : ∀ i j, Integrable (fun ω ↦ Abar ω i j) μ)
    (hBbar_int : ∀ i j, Integrable (fun ω ↦ Bbar ω i j) μ)
    (hx_int : ∀ i, Integrable (fun ω ↦ x ω i) μ) (hu_int : ∀ j, Integrable (fun ω ↦ u ω j) μ)
    (hAbar_zero : ∀ i j, (∫ ω, Abar ω i j ∂μ) = 0)
    (hBbar_zero : ∀ i j, (∫ ω, Bbar ω i j ∂μ) = 0) :
    (∫ ω, rlsResidual1 (Abar ω) (Bbar ω) (x ω) (u ω) ∂μ) = 0 := by
  obtain ⟨h1_int, h1_eq⟩ :=
    integrable_and_integral_mulVec_eq_zero_of_indep hAx hAbar_int hx_int hAbar_zero
  obtain ⟨h2_int, h2_eq⟩ :=
    integrable_and_integral_mulVec_eq_zero_of_indep hBu hBbar_int hu_int hBbar_zero
  simp only [rlsResidual1_def]
  rw [MeasureTheory.integral_add h1_int h2_int, h1_eq, h2_eq, add_zero]

private lemma integrable_and_integral_left_right_const_mul {Ω p q r s : Type*} [MeasurableSpace Ω]
    [Fintype q] [Fintype r] {μ : Measure Ω} (L : Matrix p q ℝ) (M : Ω → Matrix q r ℝ)
    (R : Matrix r s ℝ) (hM_int : ∀ a b, Integrable (fun ω ↦ M ω a b) μ)
    (hM_zero : ∀ a b, (∫ ω, M ω a b ∂μ) = 0) :
    (∀ i j, Integrable (fun ω ↦ (L * M ω * R) i j) μ) ∧
      (∀ i j, (∫ ω, (L * M ω * R) i j ∂μ) = 0) := by
  have hint : ∀ i j, Integrable (fun ω ↦ (L * M ω * R) i j) μ := fun i j ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact MeasureTheory.integrable_finsetSum _ fun b _ ↦ MeasureTheory.integrable_finsetSum _
      fun a _ ↦ ((hM_int a b).const_mul (L i a)).mul_const (R b j)
  refine ⟨hint, fun i j ↦ ?_⟩; simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ MeasureTheory.integrable_finsetSum _
    fun a _ ↦ ((hM_int a b).const_mul (L i a)).mul_const (R b j)]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun a _ ↦ ((hM_int a b).const_mul (L i a)).mul_const _]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, hM_zero a b,
      mul_zero, zero_mul]

private lemma measurable_kronecker_fun {α r₁ c₁ r₂ c₂ : Type*} [MeasurableSpace α]
    {f : α → Matrix r₁ c₁ ℝ} {g : α → Matrix r₂ c₂ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a ⊗ₖ g a :=
  measurable_pi_iff.mpr fun ⟨i, k⟩ ↦ measurable_pi_iff.mpr fun ⟨j, l⟩ ↦ by
    simp only [Matrix.kronecker_apply]
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp hg))

private lemma measurable_left_right_mul {α p q r s : Type*} [MeasurableSpace α]
    [Fintype q] [Fintype r] (L : Matrix p q ℝ) {f : α → Matrix q r ℝ} (hf : Measurable f)
    (R : Matrix r s ℝ) : Measurable fun a ↦ L * f a * R :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.measurable_sum _ fun b _ ↦ Finset.measurable_sum _ fun a _ ↦
      (measurable_const.mul ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hf))).mul
        measurable_const

private lemma integral_rls2_quad_term {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n k : ℕ} (C : Matrix (Fin n) (Fin k) ℝ)
    (E : Matrix (Fin n × Fin n) (Fin k × Fin k) ℝ) (N : Ω → Matrix (Fin n) (Fin k) ℝ)
    (v : Ω → Fin k → ℝ) (hind : N ⟂ᵢ[μ] v)
    (hCC_int : ∀ q₁ q₂, Integrable (fun ω ↦ ((C + N ω) ⊗ₖ (C + N ω)) q₁ q₂) μ)
    (hv_int : ∀ p, Integrable (fun ω ↦ (P1 k *ᵥ vect (outerMat (v ω) (v ω))) p) μ)
    (hE : ∀ q₁ q₂, (∫ ω, ((C + N ω) ⊗ₖ (C + N ω)) q₁ q₂ ∂μ) = E q₁ q₂) :
    Integrable (fun ω ↦ (P1 n * ((C + N ω) ⊗ₖ (C + N ω) - E) * Q1 k) *ᵥ
        (P1 k *ᵥ vect (outerMat (v ω) (v ω)))) μ ∧
      (∫ ω, (P1 n * ((C + N ω) ⊗ₖ (C + N ω) - E) * Q1 k) *ᵥ
        (P1 k *ᵥ vect (outerMat (v ω) (v ω))) ∂μ) = 0 := by
  have hM : Measurable (fun M : Matrix (Fin n) (Fin k) ℝ ↦
      P1 n * ((C + M) ⊗ₖ (C + M) - E) * Q1 k) :=
    measurable_left_right_mul (P1 n) ((measurable_kronecker_fun (measurable_const.add measurable_id)
      (measurable_const.add measurable_id)).sub measurable_const) (Q1 k)
  have hv : Measurable (fun w : Fin k → ℝ ↦ P1 k *ᵥ vect (outerMat w w)) :=
    measurable_pi_iff.mpr fun _ ↦ by
      simp only [P1_mulVec_apply, Matrix.vec, outerMat_apply]; fun_prop
  obtain ⟨hM_int, hM_zero⟩ := integrable_and_integral_left_right_const_mul (P1 n)
    (fun ω ↦ (C + N ω) ⊗ₖ (C + N ω) - E) (Q1 k)
    (fun q₁ q₂ ↦ (hCC_int q₁ q₂).sub (integrable_const _)) fun q₁ q₂ ↦ by
      simp only [Matrix.sub_apply]
      rw [MeasureTheory.integral_sub (hCC_int q₁ q₂) (integrable_const _), hE,
        MeasureTheory.integral_const, probReal_univ, one_smul, sub_self]
  exact integrable_and_integral_mulVec_eq_zero_of_indep (hind.comp hM hv) hM_int hv_int hM_zero

private lemma integral_rls2_cross_term {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k₁ k₂ : ℕ} (C₁ : Matrix (Fin n) (Fin k₁) ℝ) (C₂ : Matrix (Fin n) (Fin k₂) ℝ)
    (N₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ) (N₂ : Ω → Matrix (Fin n) (Fin k₂) ℝ)
    (v₁ : Ω → Fin k₂ → ℝ) (v₂ : Ω → Fin k₁ → ℝ) (hN : N₁ ⟂ᵢ[μ] N₂)
    (hind : (fun ω ↦ (N₁ ω, N₂ ω)) ⟂ᵢ[μ] (fun ω ↦ (v₁ ω, v₂ ω)))
    (h1_int : ∀ i j, Integrable (fun ω ↦ N₁ ω i j) μ)
    (h2_int : ∀ i j, Integrable (fun ω ↦ N₂ ω i j) μ)
    (hW_int : ∀ q, Integrable (fun ω ↦ vect (outerMat (v₁ ω) (v₂ ω)) q) μ)
    (h1_zero : ∀ i j, (∫ ω, N₁ ω i j ∂μ) = 0) (h2_zero : ∀ i j, (∫ ω, N₂ ω i j ∂μ) = 0) :
    Integrable (fun ω ↦ (P1 n * (C₁ ⊗ₖ N₂ ω + N₁ ω ⊗ₖ C₂ + N₁ ω ⊗ₖ N₂ ω)) *ᵥ
        vect (outerMat (v₁ ω) (v₂ ω))) μ ∧
      (∫ ω, (P1 n * (C₁ ⊗ₖ N₂ ω + N₁ ω ⊗ₖ C₂ + N₁ ω ⊗ₖ N₂ ω)) *ᵥ
        vect (outerMat (v₁ ω) (v₂ ω)) ∂μ) = 0 := by
  have hM : Measurable (fun p : Matrix (Fin n) (Fin k₁) ℝ × Matrix (Fin n) (Fin k₂) ℝ ↦
      P1 n * (C₁ ⊗ₖ p.2 + p.1 ⊗ₖ C₂ + p.1 ⊗ₖ p.2)) := by
    have hsum : Measurable (fun p : Matrix (Fin n) (Fin k₁) ℝ × Matrix (Fin n) (Fin k₂) ℝ ↦
        C₁ ⊗ₖ p.2 + p.1 ⊗ₖ C₂ + p.1 ⊗ₖ p.2) :=
      measurable_pi_iff.mpr fun ⟨i₁, i₂⟩ ↦ measurable_pi_iff.mpr fun ⟨j₁, j₂⟩ ↦ by
        simp only [Matrix.add_apply, Matrix.kronecker_apply]
        have hp1 : Measurable
            (fun p : Matrix (Fin n) (Fin k₁) ℝ × Matrix (Fin n) (Fin k₂) ℝ ↦ p.1 i₁ j₁) :=
          (measurable_pi_apply j₁).comp ((measurable_pi_apply i₁).comp measurable_fst)
        have hp2 : Measurable
            (fun p : Matrix (Fin n) (Fin k₁) ℝ × Matrix (Fin n) (Fin k₂) ℝ ↦ p.2 i₂ j₂) :=
          (measurable_pi_apply j₂).comp ((measurable_pi_apply i₂).comp measurable_snd)
        exact ((measurable_const.mul hp2).add (hp1.mul measurable_const)).add (hp1.mul hp2)
    simpa only [Matrix.mul_one] using measurable_left_right_mul (P1 n) hsum
      (1 : Matrix (Fin k₁ × Fin k₂) (Fin k₁ × Fin k₂) ℝ)
  have hv : Measurable (fun p : (Fin k₂ → ℝ) × (Fin k₁ → ℝ) ↦ vect (outerMat p.1 p.2)) :=
    measurable_pi_iff.mpr fun _ ↦ by simp only [Matrix.vec, outerMat_apply]; fun_prop
  have hN' : ∀ i₁ j₁ i₂ j₂, (fun ω ↦ N₁ ω i₁ j₁) ⟂ᵢ[μ] (fun ω ↦ N₂ ω i₂ j₂) :=
    fun i₁ j₁ i₂ j₂ ↦ hN.comp ((measurable_pi_apply j₁).comp (measurable_pi_apply i₁))
      ((measurable_pi_apply j₂).comp (measurable_pi_apply i₂))
  have hK_int : ∀ q₁ q₂, Integrable
      (fun ω ↦ (C₁ ⊗ₖ N₂ ω + N₁ ω ⊗ₖ C₂ + N₁ ω ⊗ₖ N₂ ω) q₁ q₂) μ := fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦
    (((h2_int i₂ j₂).const_mul (C₁ i₁ j₁)).add ((h1_int i₁ j₁).mul_const (C₂ i₂ j₂))).add
      ((hN' i₁ j₁ i₂ j₂).integrable_mul (h1_int i₁ j₁) (h2_int i₂ j₂))
  have hK_zero : ∀ q₁ q₂,
      (∫ ω, (C₁ ⊗ₖ N₂ ω + N₁ ω ⊗ₖ C₂ + N₁ ω ⊗ₖ N₂ ω) q₁ q₂ ∂μ) = 0 := fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ by
    have h1 : Integrable (fun ω ↦ C₁ i₁ j₁ * N₂ ω i₂ j₂) μ := (h2_int i₂ j₂).const_mul (C₁ i₁ j₁)
    have h2 : Integrable (fun ω ↦ N₁ ω i₁ j₁ * C₂ i₂ j₂) μ := (h1_int i₁ j₁).mul_const (C₂ i₂ j₂)
    have h12 : Integrable (fun ω ↦ C₁ i₁ j₁ * N₂ ω i₂ j₂ + N₁ ω i₁ j₁ * C₂ i₂ j₂) μ := h1.add h2
    have h3 : Integrable (fun ω ↦ N₁ ω i₁ j₁ * N₂ ω i₂ j₂) μ :=
      (hN' i₁ j₁ i₂ j₂).integrable_mul (h1_int i₁ j₁) (h2_int i₂ j₂)
    simp only [Matrix.add_apply, Matrix.kronecker_apply]
    rw [MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
      (hN' i₁ j₁ i₂ j₂).integral_fun_mul_eq_mul_integral (h1_int i₁ j₁).aestronglyMeasurable
        (h2_int i₂ j₂).aestronglyMeasurable, h1_zero i₁ j₁, h2_zero i₂ j₂]; ring
  obtain ⟨hM_int, hM_zero⟩ := integrable_and_integral_left_right_const_mul (P1 n)
    (fun ω ↦ C₁ ⊗ₖ N₂ ω + N₁ ω ⊗ₖ C₂ + N₁ ω ⊗ₖ N₂ ω)
    (1 : Matrix (Fin k₁ × Fin k₂) (Fin k₁ × Fin k₂) ℝ) hK_int hK_zero
  simp only [Matrix.mul_one] at hM_int hM_zero
  exact integrable_and_integral_mulVec_eq_zero_of_indep (hind.comp hM hv) hM_int hW_int hM_zero

/-- Zero expectation of `rlsResidual2` under zero-mean mutually independent noise independent of
the state and input (Section 4.2, line 987). -/
theorem integral_rlsResidual2_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (E_AA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (E_BB : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (Abar : Ω → Matrix (Fin n) (Fin n) ℝ) (Bbar : Ω → Matrix (Fin n) (Fin m) ℝ)
    (x : Ω → Fin n → ℝ) (u : Ω → Fin m → ℝ)
    (hAB_ind : Abar ⟂ᵢ[μ] Bbar)
    (hNoise_xu : (fun ω ↦ (Abar ω, Bbar ω)) ⟂ᵢ[μ] (fun ω ↦ (x ω, u ω)))
    (hAbar_int : ∀ i j, Integrable (fun ω ↦ Abar ω i j) μ)
    (hBbar_int : ∀ i j, Integrable (fun ω ↦ Bbar ω i j) μ)
    (hAA_int : ∀ q₁ q₂, Integrable (fun ω ↦ ((A + Abar ω) ⊗ₖ (A + Abar ω)) q₁ q₂) μ)
    (hBB_int : ∀ q₁ q₂, Integrable (fun ω ↦ ((B + Bbar ω) ⊗ₖ (B + Bbar ω)) q₁ q₂) μ)
    (hX_int : ∀ p, Integrable (fun ω ↦ (P1 n *ᵥ vect (outerMat (x ω) (x ω))) p) μ)
    (hU_int : ∀ p, Integrable (fun ω ↦ (P2 m *ᵥ vect (outerMat (u ω) (u ω))) p) μ)
    (hW_int : ∀ q, Integrable (fun ω ↦ vect (outerMat (x ω) (u ω)) q) μ)
    (hW'_int : ∀ q, Integrable (fun ω ↦ vect (outerMat (u ω) (x ω)) q) μ)
    (hAbar_zero : ∀ i j, (∫ ω, Abar ω i j ∂μ) = 0)
    (hBbar_zero : ∀ i j, (∫ ω, Bbar ω i j ∂μ) = 0)
    (hE_AA : ∀ q₁ q₂, (∫ ω, ((A + Abar ω) ⊗ₖ (A + Abar ω)) q₁ q₂ ∂μ) = E_AA q₁ q₂)
    (hE_BB : ∀ q₁ q₂, (∫ ω, ((B + Bbar ω) ⊗ₖ (B + Bbar ω)) q₁ q₂ ∂μ) = E_BB q₁ q₂) :
    (∫ ω, rlsResidual2 A B E_AA E_BB (Abar ω) (Bbar ω) (x ω) (u ω) ∂μ) = 0 := by
  obtain ⟨ht1_int, ht1_eq⟩ := integral_rls2_quad_term A E_AA Abar x
    (hNoise_xu.comp measurable_fst measurable_fst) hAA_int hX_int hE_AA
  obtain ⟨ht2_int, ht2_eq⟩ := integral_rls2_quad_term B E_BB Bbar u
    (hNoise_xu.comp measurable_snd measurable_snd) hBB_int hU_int hE_BB
  obtain ⟨ht3_int, ht3_eq⟩ := integral_rls2_cross_term B A Bbar Abar x u hAB_ind.symm
    (hNoise_xu.comp measurable_swap measurable_id) hBbar_int hAbar_int hW_int hBbar_zero hAbar_zero
  obtain ⟨ht4_int, ht4_eq⟩ := integral_rls2_cross_term A B Abar Bbar u x hAB_ind
    (hNoise_xu.comp measurable_id measurable_swap) hAbar_int hBbar_int hW'_int hAbar_zero hBbar_zero
  rw [← Q2_def, ← P2_def] at ht2_int ht2_eq
  let t1 : Ω → LowerTriIdx n → ℝ := fun ω ↦
    (P1 n * ((A + Abar ω) ⊗ₖ (A + Abar ω) - E_AA) * Q1 n) *ᵥ (P1 n *ᵥ vect (outerMat (x ω) (x ω)))
  let t2 : Ω → LowerTriIdx n → ℝ := fun ω ↦
    (P1 n * ((B + Bbar ω) ⊗ₖ (B + Bbar ω) - E_BB) * Q2 m) *ᵥ (P2 m *ᵥ vect (outerMat (u ω) (u ω)))
  let t3 : Ω → LowerTriIdx n → ℝ := fun ω ↦
    (P1 n * (B ⊗ₖ Abar ω + Bbar ω ⊗ₖ A + Bbar ω ⊗ₖ Abar ω)) *ᵥ vect (outerMat (x ω) (u ω))
  let t4 : Ω → LowerTriIdx n → ℝ := fun ω ↦
    (P1 n * (A ⊗ₖ Bbar ω + Abar ω ⊗ₖ B + Abar ω ⊗ₖ Bbar ω)) *ᵥ vect (outerMat (u ω) (x ω))
  have h12 : Integrable (fun ω ↦ t1 ω + t2 ω) μ := ht1_int.add ht2_int
  have h123 : Integrable (fun ω ↦ (t1 ω + t2 ω) + t3 ω) μ := h12.add ht3_int
  simp only [rlsResidual2_def]
  change (∫ ω, ((t1 ω + t2 ω) + t3 ω) + t4 ω ∂μ) = 0
  rw [MeasureTheory.integral_add h123 ht4_int, MeasureTheory.integral_add h12 ht3_int,
    MeasureTheory.integral_add ht1_int ht2_int, ht1_eq, ht2_eq, ht3_eq, ht4_eq]; simp

end Papers.arxiv_2106_16078
