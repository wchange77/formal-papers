module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wu, Sicheng He, "DKFNet:
   Differentiable Kalman Filter for Field Inversion and Machine Learning", arXiv:2509.07474,
   https://arxiv.org/abs/2509.07474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Closure Model Surrogates, Frobenius Training Loss, and Diffusivity Reconstruction

This module formalizes the neural-network closure model of Section 3.2
(`\label{subsec:Closure model}`, `main.tex` lines 549–600) and the neural-closure and Frobenius
error components of Section 4.2 (`main.tex` lines 880–899, 954–957, 1001–1013) of Yuan Wu and
Sicheng He, *DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning*
(`arXiv:2509.07474v1`, `main.tex`), proved under standard Lean
axioms over `NeuralNetwork.ANN`, `Matrix.vecLinearEquiv`, `Matrix.Norms.Frobenius`, and
`NeuralNetwork.dataLoss`:

1. **Multilayer perceptron closure evaluations**: `Papers.«arxiv-2509.07474».closureEval`
   realizing a `NeuralNetwork.ANN` with an arbitrary scalar activation `a : ℝ → ℝ`, together
   with `ContDiff ℝ r`, `Differentiable ℝ`, and `Continuous` regularity lifted from `a`.
2. **Matrix-valued transition operator surrogates**: `Papers.«arxiv-2509.07474».matrixClosureEval`
   reshaping an `ANN` with `Φ.outDim = nx * nx` into `Matrix (Fin nx) (Fin nx) ℝ` via
   `finProdFinEquiv` and `(Matrix.vecLinearEquiv ℝ (Fin nx) (Fin nx)).symm`, proving
   `ContDiff ℝ r`, `Differentiable ℝ`, and `Continuous` under `Matrix.Norms.Frobenius`.
3. **Frobenius-norm closure training loss**: `Papers.«arxiv-2509.07474».closureFrobeniusLoss`
   matching `(1 / n_t) * ∑ k, ‖F_theta k - F_hat k‖_F`, with nonnegativity, reflexivity, symmetry,
   triangle inequality, exact-zero characterization for `[NeZero n_t]`, and global optimality
   (`IsMinOn`) of exact operator recovery.
4. **Relative Frobenius norm error**: `Papers.«arxiv-2509.07474».relFrobeniusError` matching
   `‖F_hat - F_true‖_F / ‖F_true‖_F`, with nonnegativity, reflexivity, definiteness for
   `F_true ≠ 0`, and error-transfer bounds.
5. **Scalar diffusivity closure surrogate and positivity**:
   `Papers.«arxiv-2509.07474».diffusivityClosureEval` (`Φ.inDim = 1`, `Φ.outDim = 1`), MSE
   training loss `Papers.«arxiv-2509.07474».diffusivityMSELoss` via `NeuralNetwork.dataLoss`,
   regularity lifted from `a`, nonnegativity, exact-zero characterization, and positivity
   conditions (`0 < d_θ(v)`) for bounded/nonnegative/positive activations under output-layer
   weight and bias constraints.
6. **Intended-domain witnesses**: explicit 2-layer `Real.sigmoid`-activated `ANN` instances of
   the general closure operators for `2 × 2` transition operators and positive scalar diffusivity,
   verifying `ContDiff ℝ ω`, zero loss/error at exact recovery, and strictly positive loss/error
   under perturbation.

## Main declarations

- **MLP closure**: `Papers.«arxiv-2509.07474».closureEval`,
  `Papers.«arxiv-2509.07474».closureEval_def`,
  `Papers.«arxiv-2509.07474».closureEval_apply`,
  `Papers.«arxiv-2509.07474».contDiff_closureEval`,
  `Papers.«arxiv-2509.07474».differentiable_closureEval`,
  `Papers.«arxiv-2509.07474».continuous_closureEval`.
- **Matrix transition surrogate**: `Papers.«arxiv-2509.07474».matrixClosureEval`,
  `Papers.«arxiv-2509.07474».matrixClosureEval_def`,
  `Papers.«arxiv-2509.07474».matrixClosureEval_apply`,
  `Papers.«arxiv-2509.07474».vecLinearEquiv_matrixClosureEval`,
  `Papers.«arxiv-2509.07474».contDiff_matrixClosureEval`,
  `Papers.«arxiv-2509.07474».differentiable_matrixClosureEval`,
  `Papers.«arxiv-2509.07474».continuous_matrixClosureEval`.
- **Frobenius closure training loss**: `Papers.«arxiv-2509.07474».closureFrobeniusLoss`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_def`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_nonneg`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_self`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_comm`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_triangle`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_zero_steps`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_eq_zero_iff`,
  `Papers.«arxiv-2509.07474».closureFrobeniusLoss_pos_iff`,
  `Papers.«arxiv-2509.07474».isMinOn_closureFrobeniusLoss_of_exact`,
  `Papers.«arxiv-2509.07474».isMinOn_closureFrobeniusLoss_matrixClosureEval_of_exact`.
- **Relative Frobenius error**: `Papers.«arxiv-2509.07474».relFrobeniusError`,
  `Papers.«arxiv-2509.07474».relFrobeniusError_def`,
  `Papers.«arxiv-2509.07474».relFrobeniusError_nonneg`,
  `Papers.«arxiv-2509.07474».relFrobeniusError_self`,
  `Papers.«arxiv-2509.07474».relFrobeniusError_zero_right`,
  `Papers.«arxiv-2509.07474».relFrobeniusError_eq_zero_iff`,
  `Papers.«arxiv-2509.07474».relFrobeniusError_pos_iff`,
  `Papers.«arxiv-2509.07474».norm_sub_eq_mul_relFrobeniusError`,
  `Papers.«arxiv-2509.07474».abs_entry_sub_le_norm_mul_relFrobeniusError`,
  `Papers.«arxiv-2509.07474».mean_relFrobeniusError_le_of_closureFrobeniusLoss`.
- **Scalar diffusivity surrogate & MSE loss**: `Papers.«arxiv-2509.07474».diffusivityClosureEval`,
  `Papers.«arxiv-2509.07474».diffusivityClosureEval_def`,
  `Papers.«arxiv-2509.07474».diffusivityClosureEval_apply`,
  `Papers.«arxiv-2509.07474».contDiff_diffusivityClosureEval`,
  `Papers.«arxiv-2509.07474».differentiable_diffusivityClosureEval`,
  `Papers.«arxiv-2509.07474».continuous_diffusivityClosureEval`,
  `Papers.«arxiv-2509.07474».diffusivityMSELoss`,
  `Papers.«arxiv-2509.07474».diffusivityMSELoss_def`,
  `Papers.«arxiv-2509.07474».diffusivityMSELoss_eq_mean_sq`,
  `Papers.«arxiv-2509.07474».diffusivityMSELoss_nonneg`,
  `Papers.«arxiv-2509.07474».diffusivityMSELoss_eq_zero_of_isEmpty`,
  `Papers.«arxiv-2509.07474».diffusivityMSELoss_eq_zero_iff`,
  `Papers.«arxiv-2509.07474».diffusivityMSELoss_eq_zero_of_exact`,
  `Papers.«arxiv-2509.07474».isMinOn_diffusivityMSELoss_of_exact`,
  `Papers.«arxiv-2509.07474».diffusivityClosureEval_pos_of_bias_margin`,
  `Papers.«arxiv-2509.07474».diffusivityClosureEval_pos_of_nonneg_weights_pos_bias`,
  `Papers.«arxiv-2509.07474».diffusivityClosureEval_pos_of_nonneg_weights_exists_pos`.
- **Witnesses**: `Papers.«arxiv-2509.07474».witnessMatrixChain`,
  `Papers.«arxiv-2509.07474».witnessMatrixANN`,
  `Papers.«arxiv-2509.07474».witnessRocketTarget`,
  `Papers.«arxiv-2509.07474».exists_matrixClosure_recovery_and_perturbation`,
  `Papers.«arxiv-2509.07474».witnessDiffusivityANN`,
  `Papers.«arxiv-2509.07474».exists_diffusivityClosure_witness`.

## Source correspondence

From `main.tex`:

- Section 3.2 (`\label{subsec:Closure model}`, lines 549–600): `closureEval`,
  `matrixClosureEval`, `closureFrobeniusLoss`, `isMinOn_closureFrobeniusLoss_of_exact`.
- Section 4.2 (`\label{subsec:Allen--Cahn}`, lines 880–899, 954–957, 1001–1013):
  `diffusivityClosureEval`, `diffusivityMSELoss`, `diffusivityClosureEval_pos_of_bias_margin`,
  `diffusivityClosureEval_pos_of_nonneg_weights_pos_bias`, `relFrobeniusError`.
-/

@[expose] public section

namespace Papers.arxiv_2509_07474

open scoped ContDiff

/-! ### 1. Multilayer Perceptron Closure Networks -/

section MLPClosure

/-- Multilayer perceptron closure network evaluation `Φ.realize a` with scalar activation
`a : ℝ → ℝ`, mapping input vectors in `Fin Φ.inDim → ℝ` to `Fin Φ.outDim → ℝ`. -/
noncomputable def closureEval (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Fin Φ.outDim → ℝ :=
  Φ.realize a x

/-- Definitional equation for `Papers.«arxiv-2509.07474».closureEval`. -/
lemma closureEval_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) :
    closureEval Φ a = Φ.realize a := rfl

/-- Evaluation equation for `Papers.«arxiv-2509.07474».closureEval`. -/
@[simp, grind =]
lemma closureEval_apply (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    closureEval Φ a x = Φ.realize a x := rfl

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ r`, then the closure network realization
`closureEval Φ a` is `ContDiff ℝ r`. -/
theorem contDiff_closureEval (Φ : NeuralNetwork.ANN) {r : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ r a) :
    ContDiff ℝ r (closureEval Φ a) :=
  Φ.contDiff_realize ha

private lemma differentiable_annChain_realize :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) {a : ℝ → ℝ},
      Differentiable ℝ a → Differentiable ℝ (c.realize a)
  | _, _, NeuralNetwork.ANNChain.single L, _, _ =>
    (L.contDiff_eval (k := 1)).differentiable (by decide)
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, a, ha => by
    have hhead : Differentiable ℝ head.eval :=
      (head.contDiff_eval (k := 1)).differentiable (by decide)
    have hact : Differentiable ℝ (NeuralNetwork.multidimAct a (d := k)) :=
      differentiable_pi.mpr fun i ↦ ha.comp (differentiable_apply i)
    have hfn : (NeuralNetwork.ANNChain.cons head tail).realize a =
        tail.realize a ∘ NeuralNetwork.multidimAct a ∘ head.eval := rfl
    rw [hfn]
    exact (differentiable_annChain_realize tail ha).comp (hact.comp hhead)

/-- If the activation `a : ℝ → ℝ` is differentiable, then the closure network realization
`closureEval Φ a` is differentiable on `Fin Φ.inDim → ℝ`. -/
theorem differentiable_closureEval (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) :
    Differentiable ℝ (closureEval Φ a) :=
  differentiable_annChain_realize Φ.chain ha

/-- If the activation `a : ℝ → ℝ` is continuous, then the closure network realization
`closureEval Φ a` is continuous on `Fin Φ.inDim → ℝ`. -/
theorem continuous_closureEval (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (closureEval Φ a) :=
  Φ.continuous_realize ha

end MLPClosure

/-! ### 2. Matrix-Valued Transition Operator Surrogate -/

section MatrixClosure

/-- Matrix-valued transition operator surrogate reshaping the `nx * nx` coordinate outputs of a
compatible `ANN` (`hout : Φ.outDim = nx * nx`) with activation `a : ℝ → ℝ` into
`Matrix (Fin nx) (Fin nx) ℝ` via `finProdFinEquiv` and
`(Matrix.vecLinearEquiv ℝ (Fin nx) (Fin nx)).symm`. -/
noncomputable def matrixClosureEval (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {nx : ℕ}
    (hout : Φ.outDim = nx * nx) (x : Fin Φ.inDim → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  (Matrix.vecLinearEquiv ℝ (Fin nx) (Fin nx)).symm
    (fun p : Fin nx × Fin nx ↦
      NeuralNetwork.castVec hout.symm (closureEval Φ a x) (finProdFinEquiv p))

/-- Definitional expansion of `Papers.«arxiv-2509.07474».matrixClosureEval`. -/
lemma matrixClosureEval_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {nx : ℕ}
    (hout : Φ.outDim = nx * nx) (x : Fin Φ.inDim → ℝ) :
    matrixClosureEval Φ a hout x =
      (Matrix.vecLinearEquiv ℝ (Fin nx) (Fin nx)).symm
        (fun p : Fin nx × Fin nx ↦
          NeuralNetwork.castVec hout.symm (closureEval Φ a x) (finProdFinEquiv p)) := rfl

/-- Entrywise evaluation formula for `Papers.«arxiv-2509.07474».matrixClosureEval`. -/
@[simp, grind =]
lemma matrixClosureEval_apply (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {nx : ℕ}
    (hout : Φ.outDim = nx * nx) (x : Fin Φ.inDim → ℝ) (i j : Fin nx) :
    matrixClosureEval Φ a hout x i j =
      closureEval Φ a x ((finProdFinEquiv (j, i)).cast hout.symm) := by
  rw [matrixClosureEval_def, Matrix.vecLinearEquiv_symm_apply, NeuralNetwork.castVec_apply]

/-- Column-stacking vectorization of `matrixClosureEval Φ a hout x` recovers the `finProdFinEquiv`
reindexing of the cast network output. -/
@[simp, grind =]
lemma vecLinearEquiv_matrixClosureEval (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {nx : ℕ}
    (hout : Φ.outDim = nx * nx) (x : Fin Φ.inDim → ℝ) :
    Matrix.vecLinearEquiv ℝ (Fin nx) (Fin nx) (matrixClosureEval Φ a hout x) =
      fun p : Fin nx × Fin nx ↦
        NeuralNetwork.castVec hout.symm (closureEval Φ a x) (finProdFinEquiv p) := by
  rw [matrixClosureEval_def, LinearEquiv.apply_symm_apply]

section MatrixNormed

open scoped Matrix.Norms.Frobenius

private noncomputable def unvecFinCLM (nx : ℕ) :
    (Fin (nx * nx) → ℝ) →L[ℝ] Matrix (Fin nx) (Fin nx) ℝ :=
  let toLin : (Fin (nx * nx) → ℝ) →ₗ[ℝ] Matrix (Fin nx) (Fin nx) ℝ :=
    { toFun := fun v ↦
        (Matrix.vecLinearEquiv ℝ (Fin nx) (Fin nx)).symm (fun p ↦ v (finProdFinEquiv p))
      map_add' := fun u v ↦ by
        ext i j
        simp only [Matrix.vecLinearEquiv_symm_apply, Pi.add_apply, Matrix.add_apply]
      map_smul' := fun c v ↦ by
        ext i j
        simp only [Matrix.vecLinearEquiv_symm_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.smul_apply, RingHom.id_apply] }
  { toLinearMap := toLin
    cont := toLin.continuous_of_finiteDimensional }

/-- Under the Frobenius norm on `Matrix (Fin nx) (Fin nx) ℝ`, if `a` is `ContDiff ℝ r`, then the
matrix-valued closure surrogate `matrixClosureEval Φ a hout` is `ContDiff ℝ r`. -/
theorem contDiff_matrixClosureEval (Φ : NeuralNetwork.ANN) {r : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ r a) {nx : ℕ} (hout : Φ.outDim = nx * nx) :
    ContDiff ℝ r (matrixClosureEval Φ a hout) := by
  have hfun : matrixClosureEval Φ a hout =
      fun x ↦ unvecFinCLM nx (NeuralNetwork.castVec hout.symm (closureEval Φ a x)) := by
    ext x i j
    rfl
  rw [hfun]
  exact (unvecFinCLM nx).contDiff.comp
    ((NeuralNetwork.contDiff_castVec hout.symm).comp (contDiff_closureEval Φ ha))

/-- Under the Frobenius norm, if `a` is differentiable, then `matrixClosureEval Φ a hout` is
differentiable on `Fin Φ.inDim → ℝ`. -/
theorem differentiable_matrixClosureEval (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) {nx : ℕ} (hout : Φ.outDim = nx * nx) :
    Differentiable ℝ (matrixClosureEval Φ a hout) := by
  have hfun : matrixClosureEval Φ a hout =
      fun x ↦ unvecFinCLM nx (NeuralNetwork.castVec hout.symm (closureEval Φ a x)) := by
    ext x i j
    rfl
  rw [hfun]
  have hcast : Differentiable ℝ (NeuralNetwork.castVec hout.symm) :=
    (NeuralNetwork.contDiff_castVec hout.symm (k := 1)).differentiable (by decide)
  exact (unvecFinCLM nx).differentiable.comp (hcast.comp (differentiable_closureEval Φ ha))

/-- Under the Frobenius norm, if `a` is continuous, then `matrixClosureEval Φ a hout` is
continuous on `Fin Φ.inDim → ℝ`. -/
theorem continuous_matrixClosureEval (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    {nx : ℕ} (hout : Φ.outDim = nx * nx) :
    Continuous (matrixClosureEval Φ a hout) := by
  have hfun : matrixClosureEval Φ a hout =
      fun x ↦ unvecFinCLM nx (NeuralNetwork.castVec hout.symm (closureEval Φ a x)) := by
    ext x i j
    rfl
  rw [hfun]
  exact (unvecFinCLM nx).continuous.comp
    ((NeuralNetwork.continuous_castVec hout.symm).comp (continuous_closureEval Φ ha))

end MatrixNormed

end MatrixClosure

/-! ### 3. Frobenius-Norm Closure Training Loss -/

section FrobeniusLoss

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Frobenius-norm closure training loss
`(1 / (n_t : ℝ)) * ∑ k : Fin n_t, ‖F_theta k - F_hat k‖_F` measuring the mean Frobenius
discrepancy between predicted closure transition matrices `F_theta` and field-inverted target
matrices `F_hat` across `n_t` time steps. For `n_t = 0`, real division totalizes this loss to
`0`; definiteness requires `[NeZero n_t]`. -/
noncomputable def closureFrobeniusLoss {n_t : ℕ}
    (F_theta F_hat : Fin n_t → Matrix m n ℝ) : ℝ :=
  (1 / (n_t : ℝ)) * ∑ k : Fin n_t, ‖F_theta k - F_hat k‖

/-- Definitional expansion of `Papers.«arxiv-2509.07474».closureFrobeniusLoss`. -/
lemma closureFrobeniusLoss_def {n_t : ℕ} (F_theta F_hat : Fin n_t → Matrix m n ℝ) :
    closureFrobeniusLoss F_theta F_hat =
      (1 / (n_t : ℝ)) * ∑ k : Fin n_t, ‖F_theta k - F_hat k‖ := rfl

/-- `closureFrobeniusLoss` is always nonnegative. -/
theorem closureFrobeniusLoss_nonneg {n_t : ℕ} (F_theta F_hat : Fin n_t → Matrix m n ℝ) :
    0 ≤ closureFrobeniusLoss F_theta F_hat :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Reflexivity: `closureFrobeniusLoss F F = 0`. -/
@[simp, grind =]
theorem closureFrobeniusLoss_self {n_t : ℕ} (F : Fin n_t → Matrix m n ℝ) :
    closureFrobeniusLoss F F = 0 := by
  simp [closureFrobeniusLoss_def]

/-- Symmetry of `closureFrobeniusLoss`. -/
theorem closureFrobeniusLoss_comm {n_t : ℕ} (F_theta F_hat : Fin n_t → Matrix m n ℝ) :
    closureFrobeniusLoss F_theta F_hat = closureFrobeniusLoss F_hat F_theta := by
  rw [closureFrobeniusLoss_def, closureFrobeniusLoss_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ norm_sub_rev (F_theta k) (F_hat k)

/-- Triangle inequality for `closureFrobeniusLoss`. -/
theorem closureFrobeniusLoss_triangle {n_t : ℕ} (F₁ F₂ F₃ : Fin n_t → Matrix m n ℝ) :
    closureFrobeniusLoss F₁ F₃ ≤
      closureFrobeniusLoss F₁ F₂ + closureFrobeniusLoss F₂ F₃ := by
  have htri : ∀ k : Fin n_t, ‖F₁ k - F₃ k‖ ≤ ‖F₁ k - F₂ k‖ + ‖F₂ k - F₃ k‖ := fun k ↦ by
    have hsplit : F₁ k - F₃ k = (F₁ k - F₂ k) + (F₂ k - F₃ k) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  rw [closureFrobeniusLoss_def, closureFrobeniusLoss_def, closureFrobeniusLoss_def,
    ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ htri k)
    (one_div_nonneg.mpr (Nat.cast_nonneg _))

/-- Degenerate totalized-division behavior: when `n_t = 0`, `closureFrobeniusLoss` vanishes
identically. -/
theorem closureFrobeniusLoss_zero_steps (F_theta F_hat : Fin 0 → Matrix m n ℝ) :
    closureFrobeniusLoss F_theta F_hat = 0 := by
  simp [closureFrobeniusLoss_def]

/-- Exact recovery yields zero `closureFrobeniusLoss` regardless of `n_t`. -/
theorem closureFrobeniusLoss_eq_zero_of_exact {n_t : ℕ}
    {F_theta F_hat : Fin n_t → Matrix m n ℝ} (h : ∀ k, F_theta k = F_hat k) :
    closureFrobeniusLoss F_theta F_hat = 0 := by
  have hfun : F_theta = F_hat := funext h
  rw [hfun, closureFrobeniusLoss_self]

/-- On a positive time horizon `[NeZero n_t]`, `closureFrobeniusLoss F_theta F_hat = 0` if and
only if `F_theta = F_hat`. -/
theorem closureFrobeniusLoss_eq_zero_iff {n_t : ℕ} [NeZero n_t]
    (F_theta F_hat : Fin n_t → Matrix m n ℝ) :
    closureFrobeniusLoss F_theta F_hat = 0 ↔ F_theta = F_hat := by
  have hnt : (n_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n_t)
  have hinv : (1 / (n_t : ℝ)) ≠ 0 := one_div_ne_zero hnt
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, closureFrobeniusLoss_self]⟩
  rw [closureFrobeniusLoss_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _] at h
  ext k i j
  have hk : ‖F_theta k - F_hat k‖ = 0 := h k (Finset.mem_univ k)
  have hsub : F_theta k - F_hat k = 0 := (norm_eq_zero (E := Matrix m n ℝ)).mp hk
  exact congr_fun (congr_fun (sub_eq_zero.mp hsub) i) j

/-- On a positive time horizon `[NeZero n_t]`, `closureFrobeniusLoss F_theta F_hat` is strictly
positive if and only if `F_theta ≠ F_hat`. -/
theorem closureFrobeniusLoss_pos_iff {n_t : ℕ} [NeZero n_t]
    (F_theta F_hat : Fin n_t → Matrix m n ℝ) :
    0 < closureFrobeniusLoss F_theta F_hat ↔ F_theta ≠ F_hat := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ heq ↦ hne ((closureFrobeniusLoss_eq_zero_iff F_theta F_hat).mpr heq).symm,
    fun hne ↦ ⟨closureFrobeniusLoss_nonneg F_theta F_hat, fun h0 ↦
      hne ((closureFrobeniusLoss_eq_zero_iff F_theta F_hat).mp h0.symm)⟩⟩

/-- Global optimality of exact recovery for `closureFrobeniusLoss`: if `F_theta k = F_hat k` for
all `k`, then `F_theta` minimizes `G ↦ closureFrobeniusLoss G F_hat` over `Set.univ`. -/
theorem isMinOn_closureFrobeniusLoss_of_exact {n_t : ℕ}
    (F_hat : Fin n_t → Matrix m n ℝ) {F_theta : Fin n_t → Matrix m n ℝ}
    (h : ∀ k, F_theta k = F_hat k) :
    IsMinOn (fun G : Fin n_t → Matrix m n ℝ ↦ closureFrobeniusLoss G F_hat) Set.univ F_theta := by
  intro G _
  change closureFrobeniusLoss F_theta F_hat ≤ closureFrobeniusLoss G F_hat
  rw [closureFrobeniusLoss_eq_zero_of_exact h]
  exact closureFrobeniusLoss_nonneg G F_hat

/-- Global optimality of an exact `matrixClosureEval` network surrogate with respect to
`closureFrobeniusLoss`: any compatible network `Φ` matching `F_hat k` at each input `inputs k`
minimizes the closure training loss among all networks with `outDim = nx * nx`. -/
theorem isMinOn_closureFrobeniusLoss_matrixClosureEval_of_exact {nx n_t : ℕ}
    (a : ℝ → ℝ) (F_hat : Fin n_t → Matrix (Fin nx) (Fin nx) ℝ)
    (Φ : {Ψ : NeuralNetwork.ANN // Ψ.outDim = nx * nx})
    (inputs : Fin n_t → Fin Φ.1.inDim → ℝ)
    (h : ∀ k, matrixClosureEval Φ.1 a Φ.2 (inputs k) = F_hat k) :
    IsMinOn
      (fun G : Fin n_t → Matrix (Fin nx) (Fin nx) ℝ ↦ closureFrobeniusLoss G F_hat)
      Set.univ (fun k ↦ matrixClosureEval Φ.1 a Φ.2 (inputs k)) :=
  isMinOn_closureFrobeniusLoss_of_exact F_hat h

end FrobeniusLoss

/-! ### 4. Relative Frobenius Norm Error -/

section RelativeFrobeniusError

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Relative Frobenius norm error `‖F_hat - F_true‖_F / ‖F_true‖_F` comparing a learned
transition operator `F_hat` against a reference operator `F_true`. On `F_true = 0`, real
division totalizes this quantity to `0`; definiteness requires `F_true ≠ 0`. -/
noncomputable def relFrobeniusError (F_hat F_true : Matrix m n ℝ) : ℝ :=
  ‖F_hat - F_true‖ / ‖F_true‖

/-- Definitional expansion of `Papers.«arxiv-2509.07474».relFrobeniusError`. -/
lemma relFrobeniusError_def (F_hat F_true : Matrix m n ℝ) :
    relFrobeniusError F_hat F_true = ‖F_hat - F_true‖ / ‖F_true‖ := rfl

/-- `relFrobeniusError` is always nonnegative. -/
theorem relFrobeniusError_nonneg (F_hat F_true : Matrix m n ℝ) :
    0 ≤ relFrobeniusError F_hat F_true :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Reflexivity: `relFrobeniusError F F = 0`. -/
@[simp, grind =]
theorem relFrobeniusError_self (F : Matrix m n ℝ) :
    relFrobeniusError F F = 0 := by
  simp [relFrobeniusError_def]

/-- Degenerate totalized-division behavior: when `F_true = 0`, `relFrobeniusError F_hat 0 = 0`
regardless of `F_hat`. -/
theorem relFrobeniusError_zero_right (F_hat : Matrix m n ℝ) :
    relFrobeniusError F_hat (0 : Matrix m n ℝ) = 0 := by
  simp [relFrobeniusError_def]

/-- For a nonzero reference operator `F_true ≠ 0`, `relFrobeniusError F_hat F_true = 0` if and
only if `F_hat = F_true`. -/
theorem relFrobeniusError_eq_zero_iff {F_true : Matrix m n ℝ} (hF : F_true ≠ 0)
    (F_hat : Matrix m n ℝ) :
    relFrobeniusError F_hat F_true = 0 ↔ F_hat = F_true := by
  have hnorm : ‖F_true‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  rw [relFrobeniusError_def, div_eq_zero_iff, or_iff_left hnorm, norm_eq_zero, sub_eq_zero]

/-- For a nonzero reference operator `F_true ≠ 0`, `relFrobeniusError F_hat F_true` is strictly
positive if and only if `F_hat ≠ F_true`. -/
theorem relFrobeniusError_pos_iff {F_true : Matrix m n ℝ} (hF : F_true ≠ 0)
    (F_hat : Matrix m n ℝ) :
    0 < relFrobeniusError F_hat F_true ↔ F_hat ≠ F_true := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ heq ↦ hne ((relFrobeniusError_eq_zero_iff hF F_hat).mpr heq).symm,
    fun hne ↦ ⟨relFrobeniusError_nonneg F_hat F_true, fun h0 ↦
      hne ((relFrobeniusError_eq_zero_iff hF F_hat).mp h0.symm)⟩⟩

/-- Exact Frobenius discrepancy recovery `‖F_hat - F_true‖ = ‖F_true‖ * relFrobeniusError F_hat
F_true` whenever `F_true ≠ 0`. -/
theorem norm_sub_eq_mul_relFrobeniusError {F_true : Matrix m n ℝ} (hF : F_true ≠ 0)
    (F_hat : Matrix m n ℝ) :
    ‖F_hat - F_true‖ = ‖F_true‖ * relFrobeniusError F_hat F_true := by
  rw [relFrobeniusError_def, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hF)]

/-- Entrywise absolute error control in terms of the relative Frobenius norm error when
`F_true ≠ 0`. -/
theorem abs_entry_sub_le_norm_mul_relFrobeniusError {F_true : Matrix m n ℝ} (hF : F_true ≠ 0)
    (F_hat : Matrix m n ℝ) (i : m) (j : n) :
    |F_hat i j - F_true i j| ≤ ‖F_true‖ * relFrobeniusError F_hat F_true := by
  rw [← norm_sub_eq_mul_relFrobeniusError hF F_hat, ← Real.norm_eq_abs]
  exact Matrix.norm_apply_le_frobenius_norm (F_hat - F_true) i j

/-- Mean relative Frobenius error bound across `n_t` time steps in terms of the closure training
loss and the field-inversion approximation error when `‖F_true k‖ ≥ c > 0` for every step `k`. -/
theorem mean_relFrobeniusError_le_of_closureFrobeniusLoss {n_t : ℕ} {c : ℝ} (hc : 0 < c)
    (F_theta F_hat F_true : Fin n_t → Matrix m n ℝ)
    (hnorm : ∀ k, c ≤ ‖F_true k‖) :
    (1 / (n_t : ℝ)) * ∑ k : Fin n_t, relFrobeniusError (F_theta k) (F_true k) ≤
      (closureFrobeniusLoss F_theta F_hat + closureFrobeniusLoss F_hat F_true) / c := by
  have hterm : ∀ k : Fin n_t,
      relFrobeniusError (F_theta k) (F_true k) ≤
        (‖F_theta k - F_hat k‖ + ‖F_hat k - F_true k‖) / c := by
    intro k
    have hsplit : F_theta k - F_true k = (F_theta k - F_hat k) + (F_hat k - F_true k) := by abel
    rw [relFrobeniusError_def, hsplit]
    exact div_le_div₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_add_le _ _) hc (hnorm k)
  calc
    (1 / (n_t : ℝ)) * ∑ k : Fin n_t, relFrobeniusError (F_theta k) (F_true k)
        ≤ (1 / (n_t : ℝ)) * ∑ k : Fin n_t,
            (‖F_theta k - F_hat k‖ + ‖F_hat k - F_true k‖) / c :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
            (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ = (closureFrobeniusLoss F_theta F_hat + closureFrobeniusLoss F_hat F_true) / c := by
          rw [closureFrobeniusLoss_def, closureFrobeniusLoss_def, ← mul_add,
            ← Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc]

end RelativeFrobeniusError

/-! ### 5. Scalar Diffusivity Closure Surrogate, MSE Loss, and Positivity -/

section DiffusivityClosure

/-- Scalar diffusivity closure surrogate `d_θ : ℝ → ℝ` realized by an `ANN` with scalar
activation `a : ℝ → ℝ`, `hin : Φ.inDim = 1`, and `hout : Φ.outDim = 1`. -/
noncomputable def diffusivityClosureEval (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (v : ℝ) : ℝ :=
  Φ.realizeAt a hin hout (fun _ ↦ v) 0

/-- Definitional expansion of `Papers.«arxiv-2509.07474».diffusivityClosureEval`. -/
lemma diffusivityClosureEval_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (v : ℝ) :
    diffusivityClosureEval Φ a hin hout v = Φ.realizeAt a hin hout (fun _ ↦ v) 0 := rfl

/-- Evaluation of `Papers.«arxiv-2509.07474».diffusivityClosureEval` in terms of
`closureEval`. -/
@[simp, grind =]
lemma diffusivityClosureEval_apply (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (v : ℝ) :
    diffusivityClosureEval Φ a hin hout v =
      closureEval Φ a (NeuralNetwork.castVec hin (fun _ ↦ v))
        ((0 : Fin 1).cast hout.symm) := by
  rw [diffusivityClosureEval_def, NeuralNetwork.ANN.realizeAt_apply, closureEval_apply]

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ r`, then the scalar diffusivity closure
surrogate `diffusivityClosureEval Φ a hin hout` is `ContDiff ℝ r`. -/
theorem contDiff_diffusivityClosureEval (Φ : NeuralNetwork.ANN) {r : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ r a) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ContDiff ℝ r (diffusivityClosureEval Φ a hin hout) := by
  have hconst : ContDiff ℝ r (fun v : ℝ ↦ fun _ : Fin 1 ↦ v) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp hconst)

/-- If the activation `a : ℝ → ℝ` is differentiable, then `diffusivityClosureEval Φ a hin hout` is
differentiable on `ℝ`. -/
theorem differentiable_diffusivityClosureEval (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    Differentiable ℝ (diffusivityClosureEval Φ a hin hout) := by
  have hconst : Differentiable ℝ (fun v : ℝ ↦ fun _ : Fin 1 ↦ v) :=
    differentiable_pi.mpr fun _ ↦ differentiable_id
  have hcast : Differentiable ℝ (NeuralNetwork.castVec hin) :=
    (NeuralNetwork.contDiff_castVec hin (k := 1)).differentiable (by decide)
  have hfun : diffusivityClosureEval Φ a hin hout =
      (fun y : Fin Φ.outDim → ℝ ↦ y ((0 : Fin 1).cast hout.symm)) ∘
        (closureEval Φ a ∘ (NeuralNetwork.castVec hin ∘ (fun v : ℝ ↦ fun _ : Fin 1 ↦ v))) := by
    ext v
    exact diffusivityClosureEval_apply Φ a hin hout v
  rw [hfun]
  exact (differentiable_apply ((0 : Fin 1).cast hout.symm)).comp
    ((differentiable_closureEval Φ ha).comp (hcast.comp hconst))

/-- If the activation `a : ℝ → ℝ` is continuous, then `diffusivityClosureEval Φ a hin hout` is
continuous on `ℝ`. -/
theorem continuous_diffusivityClosureEval (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    Continuous (diffusivityClosureEval Φ a hin hout) := by
  have hconst : Continuous (fun v : ℝ ↦ fun _ : Fin 1 ↦ v) :=
    continuous_pi fun _ ↦ continuous_id
  exact (continuous_apply (0 : Fin 1)).comp ((Φ.continuous_realizeAt ha hin hout).comp hconst)

section DiffusivityMSELoss

variable {ι : Type*} [Fintype ι]

/-- Mean-squared-error training loss for the scalar diffusivity surrogate over reference table
points `(vGrid, dRef)`, instantiated via `NeuralNetwork.dataLoss`. -/
noncomputable def diffusivityMSELoss (vGrid : ι → ℝ) (dRef : ι → ℝ) (dHat : ℝ → ℝ) : ℝ :=
  NeuralNetwork.dataLoss vGrid dRef dHat

/-- Definitional expansion of `Papers.«arxiv-2509.07474».diffusivityMSELoss`. -/
lemma diffusivityMSELoss_def (vGrid : ι → ℝ) (dRef : ι → ℝ) (dHat : ℝ → ℝ) :
    diffusivityMSELoss vGrid dRef dHat = NeuralNetwork.dataLoss vGrid dRef dHat := rfl

/-- Explicit squared-difference sum formula for `Papers.«arxiv-2509.07474».diffusivityMSELoss`. -/
theorem diffusivityMSELoss_eq_mean_sq (vGrid : ι → ℝ) (dRef : ι → ℝ) (dHat : ℝ → ℝ) :
    diffusivityMSELoss vGrid dRef dHat =
      (∑ j : ι, (dHat (vGrid j) - dRef j) ^ 2) / (Fintype.card ι : ℝ) := by
  rw [diffusivityMSELoss_def, NeuralNetwork.dataLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- `diffusivityMSELoss` is always nonnegative. -/
theorem diffusivityMSELoss_nonneg (vGrid : ι → ℝ) (dRef : ι → ℝ) (dHat : ℝ → ℝ) :
    0 ≤ diffusivityMSELoss vGrid dRef dHat :=
  NeuralNetwork.dataLoss_nonneg vGrid dRef dHat

/-- Degenerate empty-grid behavior: on an empty reference grid (`IsEmpty ι`),
`diffusivityMSELoss` vanishes identically. -/
theorem diffusivityMSELoss_eq_zero_of_isEmpty [IsEmpty ι]
    (vGrid : ι → ℝ) (dRef : ι → ℝ) (dHat : ℝ → ℝ) :
    diffusivityMSELoss vGrid dRef dHat = 0 :=
  NeuralNetwork.dataLoss_eq_zero_of_isEmpty vGrid dRef dHat

/-- On a nonempty finite reference grid `[Nonempty ι]`, `diffusivityMSELoss vGrid dRef dHat = 0`
if and only if `dHat (vGrid j) = dRef j` at every grid point `j`. -/
theorem diffusivityMSELoss_eq_zero_iff [Nonempty ι]
    (vGrid : ι → ℝ) (dRef : ι → ℝ) (dHat : ℝ → ℝ) :
    diffusivityMSELoss vGrid dRef dHat = 0 ↔ ∀ j, dHat (vGrid j) = dRef j :=
  NeuralNetwork.dataLoss_eq_zero_iff vGrid dRef dHat

/-- Any surrogate matching all reference diffusivity table entries has zero `diffusivityMSELoss`. -/
theorem diffusivityMSELoss_eq_zero_of_exact (vGrid : ι → ℝ) (dRef : ι → ℝ) {dHat : ℝ → ℝ}
    (h : ∀ j, dHat (vGrid j) = dRef j) :
    diffusivityMSELoss vGrid dRef dHat = 0 :=
  NeuralNetwork.dataLoss_eq_zero_of_exact vGrid dRef h

/-- Global optimality of exact diffusivity table recovery for `diffusivityMSELoss`. -/
theorem isMinOn_diffusivityMSELoss_of_exact (vGrid : ι → ℝ) (dRef : ι → ℝ) {dHat : ℝ → ℝ}
    (h : ∀ j, dHat (vGrid j) = dRef j) :
    IsMinOn (diffusivityMSELoss vGrid dRef) Set.univ dHat := by
  intro g _
  rw [diffusivityMSELoss_eq_zero_of_exact vGrid dRef h]
  exact diffusivityMSELoss_nonneg vGrid dRef g

end DiffusivityMSELoss

/-! #### Output-Layer Positivity Conditions (`0 < d_θ(v)`) -/

private lemma exists_lastLayer_realize_aux :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (k : ℕ), c.length = k + 2 →
      ∀ (a : ℝ → ℝ) (x : Fin m → ℝ),
        ∃ z : Fin (c.dimAt (k + 1)) → ℝ,
          ∀ (i : Fin n) (j : Fin (c.dimAt (k + 2))),
            (i : ℕ) = (j : ℕ) →
              c.realize a x i =
                (c.layerAt (k + 1)).eval (NeuralNetwork.multidimAct a z) j
  | _, _, NeuralNetwork.ANNChain.single _, k, hk, _, _ => by
      simp only [NeuralNetwork.ANNChain.length_single] at hk
      omega
  | _, _, NeuralNetwork.ANNChain.cons head tail, k, hk, a, x => by
      cases tail with
      | single L =>
        have hk0 : k = 0 := by
          simp only [NeuralNetwork.ANNChain.length_cons,
            NeuralNetwork.ANNChain.length_single] at hk
          omega
        subst hk0
        refine ⟨head.eval x, fun i j hij ↦ ?_⟩
        have hij' : i = j := Fin.ext hij
        subst hij'
        rfl
      | cons head' tail' =>
        cases k with
        | zero =>
          have hlen := tail'.one_le_length
          simp only [NeuralNetwork.ANNChain.length_cons] at hk
          omega
        | succ k' =>
          have hk' : (NeuralNetwork.ANNChain.cons head' tail').length = k' + 2 := by
            simp only [NeuralNetwork.ANNChain.length_cons] at hk ⊢
            omega
          obtain ⟨z, hz⟩ := exists_lastLayer_realize_aux
            (NeuralNetwork.ANNChain.cons head' tail') k' hk' a
            (NeuralNetwork.multidimAct a (head.eval x))
          refine ⟨z, fun i j hij ↦ ?_⟩
          rw [NeuralNetwork.ANNChain.realize_cons]
          exact hz i j hij

private lemma layerAt_eval_congr {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : ℝ → ℝ) (z : Fin (c.dimAt k₁) → ℝ)
    (j : Fin (c.dimAt (k₂ + 1))) :
    (c.layerAt k₁).eval (NeuralNetwork.multidimAct a z)
      (j.cast (congrArg c.dimAt (congrArg (· + 1) hk.symm))) =
    (c.layerAt k₂).eval
      (NeuralNetwork.multidimAct a fun r ↦ z (r.cast (congrArg c.dimAt hk.symm))) j := by
  subst hk
  rfl

private lemma exists_lastLayer_realize_of_two_le_length {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (hc : 2 ≤ c.length) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    ∃ z : Fin (c.dimAt (c.length - 1)) → ℝ,
      ∀ (i : Fin n) (j : Fin (c.dimAt (c.length - 1 + 1))),
        (i : ℕ) = (j : ℕ) →
          c.realize a x i =
            (c.layerAt (c.length - 1)).eval (NeuralNetwork.multidimAct a z) j := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c.length = k + 2 := ⟨c.length - 2, by omega⟩
  have hk_sub : k + 1 = c.length - 1 := by omega
  obtain ⟨z, hz⟩ := exists_lastLayer_realize_aux c k hk a x
  refine ⟨fun r ↦ z (r.cast (congrArg c.dimAt hk_sub.symm)), fun i j hij ↦ ?_⟩
  rw [hz i (j.cast (congrArg c.dimAt (congrArg (· + 1) hk_sub.symm))) hij]
  exact layerAt_eval_congr c hk_sub a z j

private lemma diffusivityClosureEval_eq_finalLayer (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (hL : 2 ≤ Φ.length) (v : ℝ) :
    ∃ (z : Fin (Φ.dimAt (Φ.length - 1)) → ℝ) (i₀ : Fin (Φ.dimAt (Φ.length - 1 + 1))),
      diffusivityClosureEval Φ a hin hout v =
        (∑ j : Fin (Φ.dimAt (Φ.length - 1)),
          (Φ.layerAt (Φ.length - 1)).weight i₀ j * a (z j)) +
          (Φ.layerAt (Φ.length - 1)).bias i₀ := by
  rcases Φ with ⟨m, n, c⟩
  simp only [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANN.dimAt_mk,
    NeuralNetwork.ANN.layerAt_mk] at hL ⊢
  obtain ⟨z, hz⟩ := exists_lastLayer_realize_of_two_le_length c hL a
    (NeuralNetwork.castVec hin (fun _ ↦ v))
  have hdim : c.dimAt (c.length - 1 + 1) = n := by
    have h1 : 1 ≤ c.length := c.one_le_length
    rw [Nat.sub_add_cancel h1, c.dimAt_length]
  let iOut : Fin n := (0 : Fin 1).cast hout.symm
  let i₀ : Fin (c.dimAt (c.length - 1 + 1)) := iOut.cast hdim.symm
  have hij : (iOut : ℕ) = (i₀ : ℕ) := rfl
  refine ⟨z, i₀, ?_⟩
  rw [diffusivityClosureEval_apply, closureEval_apply, NeuralNetwork.ANN.realize_mk]
  have hz0 := hz iOut i₀ hij
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    NeuralNetwork.multidimAct_apply] at hz0
  exact hz0

/-- Physical positivity guarantee for a multilayer (`2 ≤ Φ.length`) diffusivity surrogate with
activation `a` taking values in `[0, 1]`: whenever the output bias dominates the negative part
of the output weights in the sense that
`0 < (∑ j, min ((Φ.layerAt (Φ.length - 1)).weight i j) 0) + (Φ.layerAt (Φ.length - 1)).bias i`
for the unique output row `i`, the surrogate satisfies `0 < diffusivityClosureEval Φ a hin hout v`
for all `v : ℝ`. -/
theorem diffusivityClosureEval_pos_of_bias_margin (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : ∀ z : ℝ, 0 ≤ a z ∧ a z ≤ 1)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (hL : 2 ≤ Φ.length)
    (hmargin : ∀ i : Fin (Φ.dimAt (Φ.length - 1 + 1)),
      0 < (∑ j : Fin (Φ.dimAt (Φ.length - 1)), min ((Φ.layerAt (Φ.length - 1)).weight i j) 0) +
        (Φ.layerAt (Φ.length - 1)).bias i)
    (v : ℝ) :
    0 < diffusivityClosureEval Φ a hin hout v := by
  obtain ⟨z, i₀, hv⟩ := diffusivityClosureEval_eq_finalLayer Φ a hin hout hL v
  have hterm : ∀ j : Fin (Φ.dimAt (Φ.length - 1)),
      min ((Φ.layerAt (Φ.length - 1)).weight i₀ j) 0 ≤
        (Φ.layerAt (Φ.length - 1)).weight i₀ j * a (z j) := by
    intro j
    rcases le_or_gt 0 ((Φ.layerAt (Φ.length - 1)).weight i₀ j) with hw | hw
    · rw [min_eq_right hw]
      exact mul_nonneg hw (ha (z j)).1
    · rw [min_eq_left hw.le]
      have hs : a (z j) ≤ 1 := (ha (z j)).2
      nlinarith
  have hsum :
      (∑ j : Fin (Φ.dimAt (Φ.length - 1)), min ((Φ.layerAt (Φ.length - 1)).weight i₀ j) 0) ≤
        ∑ j : Fin (Φ.dimAt (Φ.length - 1)),
          (Φ.layerAt (Φ.length - 1)).weight i₀ j * a (z j) :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  linarith [hmargin i₀]

/-- Physical positivity guarantee for any nonnegative activation (`∀ z, 0 ≤ a z`), nonnegative
output weights, and strictly positive output bias: if `2 ≤ Φ.length`, then
`0 < diffusivityClosureEval Φ a hin hout v` for all `v : ℝ`. -/
theorem diffusivityClosureEval_pos_of_nonneg_weights_pos_bias (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : ∀ z : ℝ, 0 ≤ a z)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (hL : 2 ≤ Φ.length)
    (hw : ∀ (i : Fin (Φ.dimAt (Φ.length - 1 + 1))) (j : Fin (Φ.dimAt (Φ.length - 1))),
      0 ≤ (Φ.layerAt (Φ.length - 1)).weight i j)
    (hb : ∀ i : Fin (Φ.dimAt (Φ.length - 1 + 1)),
      0 < (Φ.layerAt (Φ.length - 1)).bias i)
    (v : ℝ) :
    0 < diffusivityClosureEval Φ a hin hout v := by
  obtain ⟨z, i₀, hv⟩ := diffusivityClosureEval_eq_finalLayer Φ a hin hout hL v
  have hsum_nonneg :
      0 ≤ ∑ j : Fin (Φ.dimAt (Φ.length - 1)),
        (Φ.layerAt (Φ.length - 1)).weight i₀ j * a (z j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw i₀ j) (ha (z j))
  linarith [hb i₀]

/-- Physical positivity guarantee for a strictly positive activation (`∀ z, 0 < a z`), nonnegative
output weights, nonnegative output bias, and at least one strictly positive output weight:
`0 < diffusivityClosureEval Φ a hin hout v` for all `v : ℝ` (including zero-bias output
layers). -/
theorem diffusivityClosureEval_pos_of_nonneg_weights_exists_pos (Φ : NeuralNetwork.ANN)
    {a : ℝ → ℝ} (ha : ∀ z : ℝ, 0 < a z)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (hL : 2 ≤ Φ.length)
    (hw : ∀ (i : Fin (Φ.dimAt (Φ.length - 1 + 1))) (j : Fin (Φ.dimAt (Φ.length - 1))),
      0 ≤ (Φ.layerAt (Φ.length - 1)).weight i j)
    (hb : ∀ i : Fin (Φ.dimAt (Φ.length - 1 + 1)),
      0 ≤ (Φ.layerAt (Φ.length - 1)).bias i)
    (hwpos : ∀ i : Fin (Φ.dimAt (Φ.length - 1 + 1)),
      ∃ j : Fin (Φ.dimAt (Φ.length - 1)), 0 < (Φ.layerAt (Φ.length - 1)).weight i j)
    (v : ℝ) :
    0 < diffusivityClosureEval Φ a hin hout v := by
  obtain ⟨z, i₀, hv⟩ := diffusivityClosureEval_eq_finalLayer Φ a hin hout hL v
  obtain ⟨j₀, hj₀⟩ := hwpos i₀
  have hpos_j₀ : 0 < (Φ.layerAt (Φ.length - 1)).weight i₀ j₀ * a (z j₀) :=
    mul_pos hj₀ (ha (z j₀))
  have hle_sum :
      (Φ.layerAt (Φ.length - 1)).weight i₀ j₀ * a (z j₀) ≤
        ∑ j : Fin (Φ.dimAt (Φ.length - 1)),
          (Φ.layerAt (Φ.length - 1)).weight i₀ j * a (z j) :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw i₀ j) (ha (z j)).le)
      (Finset.mem_univ j₀)
  linarith [hb i₀]

end DiffusivityClosure

/-! ### 6. Intended-Domain Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Two-layer chain `ℝ² → ℝ² → ℝ⁴` underlying `witnessMatrixANN`. -/
noncomputable def witnessMatrixChain : NeuralNetwork.ANNChain 2 4 :=
  NeuralNetwork.ANNChain.cons
    ({ weight := (1 : Matrix (Fin 2) (Fin 2) ℝ)
       bias := 0 } : NeuralNetwork.AffineLayer 2 2)
    (NeuralNetwork.ANNChain.single
      ({ weight := Matrix.of fun r c ↦
           if r = 0 ∧ c = 0 then 1
           else if r = 2 ∧ c = 1 then 1
           else if r = 3 ∧ c = 0 then 1
           else 0
         bias := fun r ↦ if r = 0 then (1 / 2 : ℝ) else if r = 3 then (1 / 2 : ℝ) else 0 } :
        NeuralNetwork.AffineLayer 2 4))

/-- Explicit 2-layer `NeuralNetwork.ANN` (`ℝ² → ℝ² → ℝ⁴`) representing a `2 × 2` transition
operator surrogate (evaluated with `Real.sigmoid` in the non-vacuity witness below). -/
noncomputable def witnessMatrixANN : NeuralNetwork.ANN where
  inDim := 2
  outDim := 4
  chain := witnessMatrixChain

@[simp]
lemma witnessMatrixANN_inDim : witnessMatrixANN.inDim = 2 := rfl

@[simp]
lemma witnessMatrixANN_outDim : witnessMatrixANN.outDim = 2 * 2 := rfl

@[simp]
lemma witnessMatrixANN_length : witnessMatrixANN.length = 2 := rfl

/-- Target `2 × 2` discrete transition matrix `[[1, 1/2], [0, 1]]` matching a constant-velocity
kinematic step with `Δt = 1/2`. -/
noncomputable def witnessRocketTarget : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = j then 1 else 0

private lemma witnessMatrixChain_eval_zero (i j : Fin 2) :
    witnessMatrixChain.realize Real.sigmoid 0 (finProdFinEquiv (j, i)) =
      witnessRocketTarget i j := by
  rw [witnessMatrixChain, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]
  have hhead : ({ weight := (1 : Matrix (Fin 2) (Fin 2) ℝ), bias := 0 } :
      NeuralNetwork.AffineLayer 2 2).eval 0 = 0 := by
    ext k
    simp [NeuralNetwork.AffineLayer.eval_apply]
  rw [hhead]
  fin_cases i <;> fin_cases j <;>
    simp [NeuralNetwork.multidimAct_apply, Real.sigmoid_zero, Matrix.mulVec, dotProduct,
      witnessRocketTarget, finProdFinEquiv] <;>
    norm_num

private lemma realize_eq_of_eq_mk {Φ : NeuralNetwork.ANN} {m n : ℕ}
    {c : NeuralNetwork.ANNChain m n} (hΦ : Φ = NeuralNetwork.ANN.mk m n c)
    (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) (k : Fin Φ.outDim) :
    Φ.realize a x k =
      c.realize a (NeuralNetwork.castVec (by subst hΦ; rfl) x) (k.cast (by subst hΦ; rfl)) := by
  subst hΦ
  rfl

private lemma witnessMatrixANN_eval_zero :
    matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim 0 =
      witnessRocketTarget := by
  ext i j
  rw [matrixClosureEval_apply, closureEval_apply,
    realize_eq_of_eq_mk (rfl : witnessMatrixANN = NeuralNetwork.ANN.mk 2 4 witnessMatrixChain),
    NeuralNetwork.castVec_zero, ← witnessMatrixChain_eval_zero i j]
  congr 1

/-- Intended-domain non-vacuity and sharpness witness for matrix-valued closure models:
`witnessMatrixANN` with `Real.sigmoid` is a smooth (`ContDiff ℝ ω`) 2-layer network of positive
dimensions `2 → 2 → 4` producing `2 × 2` matrices, realizing `witnessRocketTarget ≠ 0` at `0`,
achieving zero `closureFrobeniusLoss` (and `IsMinOn`) and zero `relFrobeniusError` at exact
recovery, and incurring strictly positive `closureFrobeniusLoss` and `relFrobeniusError` under
perturbation. -/
theorem exists_matrixClosure_recovery_and_perturbation :
    witnessMatrixANN.inDim = 2 ∧
    witnessMatrixANN.outDim = 4 ∧
    witnessMatrixANN.length = 2 ∧
    witnessMatrixANN.HasPosDims ∧
    ContDiff ℝ ω (matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim) ∧
    matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim 0 =
      witnessRocketTarget ∧
    witnessRocketTarget ≠ 0 ∧
    (∃ (inputs : Fin 2 → Fin witnessMatrixANN.inDim → ℝ)
        (F_hat F_pert : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      closureFrobeniusLoss
        (fun k ↦ matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim
          (inputs k)) F_hat = 0 ∧
      IsMinOn
        (fun G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ ↦ closureFrobeniusLoss G F_hat)
        Set.univ
        (fun k ↦ matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim
          (inputs k)) ∧
      relFrobeniusError
        (matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim (inputs 0))
        (F_hat 0) = 0 ∧
      0 < closureFrobeniusLoss
        (fun k ↦ matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim
          (inputs k)) F_pert ∧
      0 < relFrobeniusError
        (matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim (inputs 0))
        (F_pert 0)) := by
  have hpos : witnessMatrixANN.HasPosDims := by
    simp [witnessMatrixANN, witnessMatrixChain]
  have htarget_ne : witnessRocketTarget ≠ 0 := by
    intro h
    have h00 : witnessRocketTarget 0 0 = 0 := congrFun (congrFun h 0) 0
    norm_num [witnessRocketTarget] at h00
  refine ⟨rfl, rfl, rfl, hpos,
    contDiff_matrixClosureEval witnessMatrixANN contDiff_sigmoid witnessMatrixANN_outDim,
    witnessMatrixANN_eval_zero, htarget_ne, ?_⟩
  let inputs : Fin 2 → Fin witnessMatrixANN.inDim → ℝ := fun k ↦ if k = 0 then 0 else fun _ ↦ 1
  let F_hat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim (inputs k)
  let F_pert : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ F_hat k + 1
  have hpert_ne_hat :
      (fun k ↦ matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim
        (inputs k)) ≠ F_pert := by
    intro h
    have h00 : (F_hat 0) 0 0 = (F_pert 0) 0 0 := congrFun (congrFun (congrFun h 0) 0) 0
    simp only [F_pert, Matrix.add_apply, Matrix.one_apply_eq] at h00
    linarith
  have hhat0 : F_hat 0 = witnessRocketTarget := by
    change matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim (inputs 0) =
      witnessRocketTarget
    have hin0 : inputs 0 = (0 : Fin witnessMatrixANN.inDim → ℝ) := rfl
    rw [hin0]
    exact witnessMatrixANN_eval_zero
  have hpert0_ne_zero : F_pert 0 ≠ 0 := by
    intro h
    have h00 : (F_pert 0) 0 0 = 0 := congrFun (congrFun h 0) 0
    simp only [F_pert, hhat0, Matrix.add_apply, Matrix.one_apply_eq] at h00
    norm_num [witnessRocketTarget] at h00
  have hpred0_ne_pert0 :
      matrixClosureEval witnessMatrixANN Real.sigmoid witnessMatrixANN_outDim (inputs 0) ≠
        F_pert 0 := by
    intro h
    have h00 : (F_hat 0) 0 0 = (F_pert 0) 0 0 := congrFun (congrFun h 0) 0
    simp only [F_pert, Matrix.add_apply, Matrix.one_apply_eq] at h00
    linarith
  refine ⟨inputs, F_hat, F_pert,
    closureFrobeniusLoss_self F_hat,
    isMinOn_closureFrobeniusLoss_of_exact F_hat (fun _ ↦ rfl),
    relFrobeniusError_self (F_hat 0),
    (closureFrobeniusLoss_pos_iff _ F_pert).mpr hpert_ne_hat,
    (relFrobeniusError_pos_iff hpert0_ne_zero _).mpr hpred0_ne_pert0⟩

/-- Explicit 2-layer `NeuralNetwork.ANN` (`ℝ¹ → ℝ² → ℝ¹`) modeling a strictly positive scalar
diffusivity surrogate (evaluated with `Real.sigmoid` in the non-vacuity witness below). -/
noncomputable def witnessDiffusivityANN : NeuralNetwork.ANN where
  inDim := 1
  outDim := 1
  chain := NeuralNetwork.ANNChain.cons
    ({ weight := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1
       bias := 0 } : NeuralNetwork.AffineLayer 1 2)
    (NeuralNetwork.ANNChain.single
      ({ weight := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
         bias := fun _ ↦ (1 / 10 : ℝ) } : NeuralNetwork.AffineLayer 2 1))

@[simp]
lemma witnessDiffusivityANN_inDim : witnessDiffusivityANN.inDim = 1 := rfl

@[simp]
lemma witnessDiffusivityANN_outDim : witnessDiffusivityANN.outDim = 1 := rfl

@[simp]
lemma witnessDiffusivityANN_length : witnessDiffusivityANN.length = 2 := rfl

/-- Intended-domain witness for the scalar diffusivity surrogate: `witnessDiffusivityANN` has
architecture `1 → 2 → 1` with positive layer dimensions, is real-analytic (`ContDiff ℝ ω`) under
`Real.sigmoid`, satisfies `0 < diffusivityClosureEval ... v` for every `v : ℝ`, achieves zero MSE
training loss at exact recovery, and has strictly positive MSE loss under perturbation. -/
theorem exists_diffusivityClosure_witness :
    witnessDiffusivityANN.inDim = 1 ∧
    witnessDiffusivityANN.outDim = 1 ∧
    witnessDiffusivityANN.length = 2 ∧
    witnessDiffusivityANN.HasPosDims ∧
    ContDiff ℝ ω
      (diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
        witnessDiffusivityANN_outDim) ∧
    (∀ v : ℝ,
      0 < diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
        witnessDiffusivityANN_outDim v) ∧
    (∃ (vGrid dRef dPert : Fin 2 → ℝ),
      diffusivityMSELoss vGrid dRef
        (diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
          witnessDiffusivityANN_outDim) = 0 ∧
      IsMinOn (diffusivityMSELoss vGrid dRef) Set.univ
        (diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
          witnessDiffusivityANN_outDim) ∧
      0 < diffusivityMSELoss vGrid dPert
        (diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
          witnessDiffusivityANN_outDim)) := by
  have hpos_dims : witnessDiffusivityANN.HasPosDims := by
    simp [witnessDiffusivityANN]
  have hw_nonneg : ∀ (i : Fin (witnessDiffusivityANN.dimAt (witnessDiffusivityANN.length - 1 + 1)))
      (j : Fin (witnessDiffusivityANN.dimAt (witnessDiffusivityANN.length - 1))),
      0 ≤ (witnessDiffusivityANN.layerAt (witnessDiffusivityANN.length - 1)).weight i j := by
    intro i j
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  have hb_pos : ∀ i : Fin (witnessDiffusivityANN.dimAt (witnessDiffusivityANN.length - 1 + 1)),
      0 < (witnessDiffusivityANN.layerAt (witnessDiffusivityANN.length - 1)).bias i := by
    intro i
    change (0 : ℝ) < 1 / 10
    norm_num
  have hpos_eval :
      ∀ v : ℝ,
        0 < diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
          witnessDiffusivityANN_outDim v :=
    diffusivityClosureEval_pos_of_nonneg_weights_pos_bias witnessDiffusivityANN
      (fun z ↦ Real.sigmoid_nonneg z) witnessDiffusivityANN_inDim witnessDiffusivityANN_outDim
      (by rfl) hw_nonneg hb_pos
  let vGrid : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let dRef : Fin 2 → ℝ := fun i ↦
    diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
      witnessDiffusivityANN_outDim (vGrid i)
  let dPert : Fin 2 → ℝ := fun i ↦ dRef i + 1
  have hpert_pos :
      0 < diffusivityMSELoss vGrid dPert
        (diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
          witnessDiffusivityANN_outDim) := by
    rw [diffusivityMSELoss_eq_mean_sq, Fin.sum_univ_two, Fintype.card_fin]
    have h0 :
        diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
          witnessDiffusivityANN_outDim (vGrid 0) - dPert 0 = -1 := by
      simp [dPert, dRef]
    have h1 :
        diffusivityClosureEval witnessDiffusivityANN Real.sigmoid witnessDiffusivityANN_inDim
          witnessDiffusivityANN_outDim (vGrid 1) - dPert 1 = -1 := by
      simp [dPert, dRef]
    rw [h0, h1]
    norm_num
  refine ⟨rfl, rfl, rfl, hpos_dims,
    contDiff_diffusivityClosureEval witnessDiffusivityANN contDiff_sigmoid
      witnessDiffusivityANN_inDim witnessDiffusivityANN_outDim,
    hpos_eval, vGrid, dRef, dPert,
    diffusivityMSELoss_eq_zero_of_exact vGrid dRef (fun _ ↦ rfl),
    isMinOn_diffusivityMSELoss_of_exact vGrid dRef (fun _ ↦ rfl),
    hpert_pos⟩

end Witnesses

end Papers.arxiv_2509_07474
