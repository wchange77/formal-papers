module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.Compact

/-!
# Snapshot Compressive Imaging Model, DIP-SCI Optimization, and Algorithm Operators

Core definitions and structural identities for Snapshot Compressive Imaging (SCI) with untrained
neural networks (Deep Image Prior / Deep Video Prior), following `arXiv:2406.03694v1`.

## Main declarations

* `sciMatrix`, `sciForward`, `frameVecEquiv`, `cubeVecEquiv`, `cubeFlatEquiv`,
  `sci_hadamard_eq_mulVec`, `sciMatrix_mul_transpose_eq_diagonal`: SCI forward measurement matrix
  $\mathbf{H} = [\mathbf{D}_1, \dots, \mathbf{D}_B]$ and Hadamard-diagonal correspondence using
  `Matrix.hadamard` (`⊙`).
* `frameAverage`, `repeatedAverage`, `norm_sub_le_norm_sub_repeatedAverage_add`: temporal frame
  averaging operator and triangle inequality decomposition.
* `DipHypothesis`, `IsLipschitzRealFun`, `IsDipSciMinimizer`, `exists_dipSciMinimizer`: DIP
  representation hypothesis on `ProbabilityTheory.uniformCubeMeasure` and
  `EuclideanSpace.unitCube`, Lipschitz continuity, and existence of DIP-SCI minimizers on
  $[0, 1]^k$.
* `gdStep`, `gapStep`, `clipUnit`, `skipFusion`, `baggedDvpAverage`, `sciBdvpStep`, `sciBdvpRun`,
  `sciMatrix_mulVec_gapStep_eq`: SCI-BDVP iterative algorithm operators (GD, GAP, `[0, 1]`
  clipping, bagging, skip connection).

## Source correspondence

Corresponds to `main.tex`:

* Section 1.2 (Notations): `frameVecEquiv` (with `Matrix.hadamard`).
* Section 3.1 (SCI inverse problem, Equations (1)–(2)): `sciMatrix`, `sciForward`, `cubeVecEquiv`,
  `cubeFlatEquiv`, `sci_hadamard_eq_mulVec`.
* Section 3.2 (DIP hypothesis and Equation (3)): `DipHypothesis`, `IsDipSciMinimizer`,
  `exists_dipSciMinimizer`.
* Section 3.2.2 (Figure 1 discussion): `frameAverage`, `repeatedAverage`,
  `norm_sub_le_norm_sub_repeatedAverage_add`.
* Section 4 (Figure 2, Algorithm 1): `gdStep`, `gapStep`, `clipUnit`, `skipFusion`,
  `baggedDvpAverage`, `sciBdvpStep`, `sciBdvpRun`, `sciMatrix_mulVec_gapStep_eq`.
* Section 6.1 (Definition 6.1): `IsLipschitzRealFun`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2406_03694

/-! ### 1. SCI Sensing Matrix, Hadamard Model, and Frame Averaging -/

section SciModel

private def frameIndexEquiv (n₁ n₂ : ℕ) : Fin n₂ × Fin n₁ ≃ Fin (n₁ * n₂) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n₂ n₁))

/-- Vectorize an `n₁ × n₂` frame into `EuclideanSpace ℝ (Fin (n₁ * n₂))` by concatenating columns.
-/
def frameVecEquiv (n₁ n₂ : ℕ) :
    (Fin n₁ → Fin n₂ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n₁ * n₂)) where
  toFun X := WithLp.toLp 2 fun idx ↦
    let p := (frameIndexEquiv n₁ n₂).symm idx
    X p.2 p.1
  invFun v r c := v (frameIndexEquiv n₁ n₂ (c, r))
  left_inv X := by
    ext r c
    dsimp only
    rw [(frameIndexEquiv n₁ n₂).symm_apply_apply]
  right_inv v := by
    ext idx
    dsimp only [WithLp.toLp_ofLp]
    change v (frameIndexEquiv n₁ n₂ ((frameIndexEquiv n₁ n₂).symm idx)) = v idx
    rw [(frameIndexEquiv n₁ n₂).apply_symm_apply]
  map_add' X Y := by
    ext idx
    simp
  map_smul' a X := by
    ext idx
    simp

lemma frameVecEquiv_def (n₁ n₂ : ℕ) (X : Fin n₁ → Fin n₂ → ℝ) :
    frameVecEquiv n₁ n₂ X = WithLp.toLp 2 fun idx ↦
      let p := (finProdFinEquiv.trans (finCongr (Nat.mul_comm n₂ n₁))).symm idx
      X p.2 p.1 := by
  rfl

@[simp]
lemma frameVecEquiv_apply (n₁ n₂ : ℕ) (X : Fin n₁ → Fin n₂ → ℝ) (r : Fin n₁) (c : Fin n₂) :
    frameVecEquiv n₁ n₂ X (Fin.cast (Nat.mul_comm n₂ n₁) (finProdFinEquiv (c, r))) =
      X r c := by
  change X ((frameIndexEquiv n₁ n₂).symm (frameIndexEquiv n₁ n₂ (c, r))).2
    ((frameIndexEquiv n₁ n₂).symm (frameIndexEquiv n₁ n₂ (c, r))).1 = X r c
  rw [(frameIndexEquiv n₁ n₂).symm_apply_apply]

/-- Equivalence between `B` separate frames in `EuclideanSpace ℝ (Fin n)` and the
concatenated vector in `EuclideanSpace ℝ (Fin B × Fin n)`. -/
def cubeVecEquiv (B n : ℕ) :
    (Fin B → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin B × Fin n) where
  toFun X := WithLp.toLp 2 fun p ↦ X p.1 p.2
  invFun x i := WithLp.toLp 2 fun j ↦ x (i, j)
  left_inv X := by
    ext i j
    rfl
  right_inv x := by
    ext ⟨i, j⟩
    rfl
  map_add' X Y := by
    ext ⟨i, j⟩
    rfl
  map_smul' c X := by
    ext ⟨i, j⟩
    rfl

lemma cubeVecEquiv_def (B n : ℕ) (X : Fin B → EuclideanSpace ℝ (Fin n)) :
    cubeVecEquiv B n X = WithLp.toLp 2 fun p ↦ X p.1 p.2 := by
  rfl

@[simp]
lemma cubeVecEquiv_apply (B n : ℕ) (X : Fin B → EuclideanSpace ℝ (Fin n)) (i : Fin B)
    (j : Fin n) :
    cubeVecEquiv B n X (i, j) = X i j := by
  rfl

@[simp]
lemma cubeVecEquiv_symm_apply (B n : ℕ) (x : EuclideanSpace ℝ (Fin B × Fin n)) (i : Fin B)
    (j : Fin n) :
    (cubeVecEquiv B n).symm x i j = x (i, j) := by
  rfl

theorem norm_sq_cubeVecEquiv {B n : ℕ} (X : Fin B → EuclideanSpace ℝ (Fin n)) :
    ‖cubeVecEquiv B n X‖ ^ 2 = ∑ i : Fin B, ‖X i‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, cubeVecEquiv_apply,
    Fintype.sum_prod_type]

/-- Isometric equivalence between `EuclideanSpace ℝ (Fin B × Fin n)` and
`EuclideanSpace ℝ (Fin (n * B))`. -/
def cubeFlatEquiv (n B : ℕ) :
    EuclideanSpace ℝ (Fin B × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * B)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm B n)))

lemma cubeFlatEquiv_def (n B : ℕ) :
    cubeFlatEquiv n B = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm B n))) := by
  rfl

/-- SCI sensing matrix `H = [D₁, ..., D_B]` in `Matrix (Fin n) (Fin B × Fin n) ℝ`, where block `i`
is the diagonal matrix `diag (D i)`. -/
def sciMatrix {B n : ℕ} (D : Fin B → Fin n → ℝ) : Matrix (Fin n) (Fin B × Fin n) ℝ :=
  Matrix.of fun j p ↦ if j = p.2 then D p.1 j else 0

lemma sciMatrix_def {B n : ℕ} (D : Fin B → Fin n → ℝ) :
    sciMatrix D = Matrix.of fun j p ↦ if j = p.2 then D p.1 j else 0 := by
  rfl

@[simp]
lemma sciMatrix_apply {B n : ℕ} (D : Fin B → Fin n → ℝ) (j : Fin n) (i : Fin B) (j' : Fin n) :
    sciMatrix D j (i, j') = if j = j' then D i j else 0 := by
  rfl

@[simp]
lemma sciMatrix_mulVec_apply {B n : ℕ} (D : Fin B → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin B × Fin n)) (j : Fin n) :
    ((sciMatrix D) *ᵥ x) j = ∑ i : Fin B, D i j * x (i, j) := by
  simp only [Matrix.mulVec, dotProduct, sciMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

@[simp]
lemma sciMatrix_transpose_mulVec_apply {B n : ℕ} (D : Fin B → Fin n → ℝ)
    (y : Fin n → ℝ) (i : Fin B) (j : Fin n) :
    ((sciMatrix D)ᵀ *ᵥ y) (i, j) = D i j * y j := by
  simp [Matrix.mulVec, dotProduct, sciMatrix]

/-- Applying `sciMatrix D` to an `EuclideanSpace ℝ (Fin B × Fin n)` vector viewed in
`EuclideanSpace ℝ (Fin n)`. -/
def sciForward {B n : ℕ} (D : Fin B → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((sciMatrix D) *ᵥ x)

lemma sciForward_def {B n : ℕ} (D : Fin B → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    sciForward D x = WithLp.toLp 2 ((sciMatrix D) *ᵥ x) := by
  rfl

@[simp]
lemma sciForward_apply {B n : ℕ} (D : Fin B → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin B × Fin n)) (j : Fin n) :
    sciForward D x j = ∑ i : Fin B, D i j * x (i, j) := by
  simp [sciForward_def]

/-- Hadamard-diagonal correspondence: vectorizing `∑ i, C i ⊙ X i` equals `sciMatrix D *ᵥ x` where
`D i = frameVecEquiv n₁ n₂ (C i)` and `x (i, j) = frameVecEquiv n₁ n₂ (X i) j`. -/
theorem sci_hadamard_eq_mulVec {B n₁ n₂ : ℕ} (C X : Fin B → Matrix (Fin n₁) (Fin n₂) ℝ) :
    frameVecEquiv n₁ n₂ (∑ i : Fin B, C i ⊙ X i) =
      sciForward (fun i j ↦ frameVecEquiv n₁ n₂ (C i) j)
        (cubeVecEquiv B (n₁ * n₂) fun i ↦ frameVecEquiv n₁ n₂ (X i)) := by
  ext idx
  rcases (frameIndexEquiv n₁ n₂).surjective idx with ⟨⟨c, r⟩, rfl⟩
  have hcast : frameIndexEquiv n₁ n₂ (c, r) =
      Fin.cast (Nat.mul_comm n₂ n₁) (finProdFinEquiv (c, r)) := rfl
  rw [hcast, sciForward_apply]
  have hl : (frameVecEquiv n₁ n₂ (∑ i : Fin B, C i ⊙ X i))
      (Fin.cast (Nat.mul_comm n₂ n₁) (finProdFinEquiv (c, r))) = (∑ i : Fin B, C i ⊙ X i) r c :=
    frameVecEquiv_apply n₁ n₂ _ r c
  rw [hl, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.hadamard_apply, cubeVecEquiv_apply]
  exact ((congrArg₂ (· * ·) (frameVecEquiv_apply n₁ n₂ (C i) r c)
    (frameVecEquiv_apply n₁ n₂ (X i) r c)).symm)

/-- The matrix `H * Hᵀ` for `H = sciMatrix D` is diagonal with entries `∑ i, (D i j) ^ 2`. -/
theorem sciMatrix_mul_transpose_eq_diagonal {B n : ℕ} (D : Fin B → Fin n → ℝ) :
    sciMatrix D * (sciMatrix D)ᵀ = Matrix.diagonal fun j ↦ ∑ i : Fin B, (D i j) ^ 2 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sciMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.diagonal_apply]
  by_cases h : j₁ = j₂
  · subst h
    simp [sq]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    by_cases hj1 : j₁ = j'
    · by_cases hj2 : j₂ = j'
      · exact False.elim (h (hj1.trans hj2.symm))
      · simp only [hj1, hj2, ↓reduceIte, mul_zero]
    · simp only [hj1, ↓reduceIte, zero_mul]

/-- Temporal average frame `x̄ = (1 / B) ∑ i, x_i`. -/
def frameAverage {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (B : ℝ)⁻¹ * ∑ i : Fin B, x (i, j)

lemma frameAverage_def {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    frameAverage x = WithLp.toLp 2 fun j ↦ (B : ℝ)⁻¹ * ∑ i : Fin B, x (i, j) := by
  rfl

@[simp]
lemma frameAverage_apply {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) (j : Fin n) :
    frameAverage x j = (B : ℝ)⁻¹ * ∑ i : Fin B, x (i, j) := by
  rfl

lemma frameAverage_sub {B n : ℕ} (x y : EuclideanSpace ℝ (Fin B × Fin n)) :
    frameAverage (x - y) = frameAverage x - frameAverage y := by
  ext j
  simp only [frameAverage_apply, PiLp.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Repeated average signal `x̄_B = [x̄ᵀ, ..., x̄ᵀ]ᵀ` formed by repeating `frameAverage x`
`B` times. -/
def repeatedAverage {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    EuclideanSpace ℝ (Fin B × Fin n) :=
  WithLp.toLp 2 fun p ↦ frameAverage x p.2

lemma repeatedAverage_def {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    repeatedAverage x = WithLp.toLp 2 fun p ↦ frameAverage x p.2 := by
  rfl

@[simp]
lemma repeatedAverage_apply {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) (i : Fin B)
    (j : Fin n) :
    repeatedAverage x (i, j) = frameAverage x j := by
  rfl

/-- Triangle-inequality error decomposition around `repeatedAverage x`. -/
theorem norm_sub_le_norm_sub_repeatedAverage_add {B n : ℕ}
    (x xhat : EuclideanSpace ℝ (Fin B × Fin n)) :
    ‖x - xhat‖ ≤ ‖x - repeatedAverage x‖ + ‖repeatedAverage x - xhat‖ :=
  norm_sub_le_norm_sub_add_norm_sub x (repeatedAverage x) xhat

end SciModel

/-! ### 2. DIP Hypothesis, Lipschitz Functions, and DIP-SCI Optimization -/

section DipSciOptimization

/-- Formal DIP hypothesis: for every signal `x ∈ Q`, almost surely with respect to
`u ~ ProbabilityTheory.uniformCubeMeasure p`, there exists `θ ∈ EuclideanSpace.unitCube k` with
`‖g θ u - x‖ ≤ δ`. -/
def DipHypothesis {p k n B : ℕ} (Q : Set (EuclideanSpace ℝ (Fin B × Fin n)))
    (g : EuclideanSpace ℝ (Fin k) → (Fin p → ℝ) → EuclideanSpace ℝ (Fin B × Fin n))
    (δ : ℝ) : Prop :=
  ∀ x ∈ Q, ∀ᵐ u ∂ProbabilityTheory.uniformCubeMeasure p,
    ∃ θ ∈ EuclideanSpace.unitCube k, ‖g θ u - x‖ ≤ δ

@[simp]
lemma dipHypothesis_iff {p k n B : ℕ} (Q : Set (EuclideanSpace ℝ (Fin B × Fin n)))
    (g : EuclideanSpace ℝ (Fin k) → (Fin p → ℝ) → EuclideanSpace ℝ (Fin B × Fin n))
    (δ : ℝ) :
    DipHypothesis Q g δ ↔
      ∀ x ∈ Q, ∀ᵐ u ∂ProbabilityTheory.uniformCubeMeasure p,
        ∃ θ ∈ EuclideanSpace.unitCube k, ‖g θ u - x‖ ≤ δ := by
  rfl

/-- Scalar `L`-Lipschitz predicate on `EuclideanSpace ℝ (Fin k)` (`L > 0`). -/
def IsLipschitzRealFun {k : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  0 < L ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin k), |f x₁ - f x₂| ≤ L * ‖x₁ - x₂‖

lemma isLipschitzRealFun_def {k : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    IsLipschitzRealFun L f ↔
      0 < L ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin k), |f x₁ - f x₂| ≤ L * ‖x₁ - x₂‖ := by
  rfl

theorem isLipschitzRealFun_iff_lipschitzWith {k : ℕ} {L : ℝ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    IsLipschitzRealFun L f ↔ LipschitzWith (Real.toNNReal L) f := by
  have hcoe : (Real.toNNReal L : ℝ) = L := Real.coe_toNNReal L hL.le
  constructor
  · intro ⟨_, hf⟩
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    simpa [Real.dist_eq, dist_eq_norm, hcoe] using hf x y
  · intro hf
    refine ⟨hL, fun x y ↦ ?_⟩
    have h := lipschitzWith_iff_dist_le_mul.mp hf x y
    simpa [Real.dist_eq, dist_eq_norm, hcoe] using h

/-- Predicate asserting that `xhat` solves the DIP-SCI optimization problem
`argmin_{c = g θ, θ ∈ [0, 1]^k} ‖y - H c‖`. -/
def IsDipSciMinimizer {B n k : ℕ} (y : EuclideanSpace ℝ (Fin n)) (D : Fin B → Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n))
    (xhat : EuclideanSpace ℝ (Fin B × Fin n)) : Prop :=
  ∃ θhat ∈ EuclideanSpace.unitCube k, xhat = g θhat ∧
    ∀ θ ∈ EuclideanSpace.unitCube k, ‖y - sciForward D (g θhat)‖ ≤ ‖y - sciForward D (g θ)‖

@[simp]
lemma isDipSciMinimizer_iff {B n k : ℕ} (y : EuclideanSpace ℝ (Fin n)) (D : Fin B → Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n))
    (xhat : EuclideanSpace ℝ (Fin B × Fin n)) :
    IsDipSciMinimizer y D g xhat ↔
      ∃ θhat ∈ EuclideanSpace.unitCube k, xhat = g θhat ∧
        ∀ θ ∈ EuclideanSpace.unitCube k,
          ‖y - sciForward D (g θhat)‖ ≤ ‖y - sciForward D (g θ)‖ := by
  rfl

/-- Existence of a DIP-SCI minimizer whenever `g` is continuous on `EuclideanSpace.unitCube k`. -/
theorem exists_dipSciMinimizer {B n k : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (D : Fin B → Fin n → ℝ) (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n))
    (hg : ContinuousOn g (EuclideanSpace.unitCube k)) :
    ∃ xhat : EuclideanSpace ℝ (Fin B × Fin n), IsDipSciMinimizer y D g xhat := by
  let obj : EuclideanSpace ℝ (Fin B × Fin n) → ℝ := fun c ↦ ‖y - sciForward D c‖
  have hlin : Continuous (fun c : EuclideanSpace ℝ (Fin B × Fin n) ↦ sciForward D c) := by
    have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin B × Fin n) ↦ (sciMatrix D) *ᵥ c) := by
      refine continuous_pi fun j ↦ ?_
      simp_rw [sciMatrix_mulVec_apply]
      fun_prop
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hcont
  have hobj : ContinuousOn (fun θ ↦ obj (g θ)) (EuclideanSpace.unitCube k) :=
    (continuous_const.sub hlin).norm.comp_continuousOn hg
  obtain ⟨θhat, hθmem, hmin⟩ :=
    (EuclideanSpace.isCompact_unitCube k).exists_isMinOn
      ⟨0, EuclideanSpace.zero_mem_unitCube k⟩ hobj
  refine ⟨g θhat, θhat, hθmem, rfl, fun θ hθ ↦ ?_⟩
  exact isMinOn_iff.mp hmin θ hθ

end DipSciOptimization

/-! ### 3. SCI-BDVP Iterative Algorithm Operators -/

section SciBdvpAlgorithm

/-- Gradient descent (GD) update step `x^G = x + μ Hᵀ (y - H x)`. -/
def gdStep {B n : ℕ} (D : Fin B → Fin n → ℝ) (μ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin B × Fin n)) : EuclideanSpace ℝ (Fin B × Fin n) :=
  x + μ • WithLp.toLp 2 ((sciMatrix D)ᵀ *ᵥ (y - sciForward D x))

lemma gdStep_def {B n : ℕ} (D : Fin B → Fin n → ℝ) (μ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    gdStep D μ y x = x + μ • WithLp.toLp 2 ((sciMatrix D)ᵀ *ᵥ (y - sciForward D x)) := by
  rfl

@[simp]
lemma gdStep_apply {B n : ℕ} (D : Fin B → Fin n → ℝ) (μ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin B × Fin n)) (i : Fin B) (j : Fin n) :
    gdStep D μ y x (i, j) =
      x (i, j) + μ * (D i j * (y j - ∑ i' : Fin B, D i' j * x (i', j))) := by
  rw [gdStep_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change x (i, j) + μ * ((sciMatrix D)ᵀ *ᵥ (y - sciForward D x).ofLp) (i, j) = _
  rw [sciMatrix_transpose_mulVec_apply]
  simp

/-- Generalized alternating projection (GAP) update step
`x^G = x + μ Hᵀ (H Hᵀ)⁻¹ (y - H x)` using the diagonal structure of `H Hᵀ`. -/
def gapStep {B n : ℕ} (D : Fin B → Fin n → ℝ) (μ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin B × Fin n)) : EuclideanSpace ℝ (Fin B × Fin n) :=
  let diagInv : Fin n → ℝ := fun j ↦ (∑ i : Fin B, (D i j) ^ 2)⁻¹
  let res : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ diagInv j * (y j - sciForward D x j)
  x + μ • WithLp.toLp 2 ((sciMatrix D)ᵀ *ᵥ res)

lemma gapStep_def {B n : ℕ} (D : Fin B → Fin n → ℝ) (μ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    gapStep D μ y x =
      x + μ • WithLp.toLp 2
        ((sciMatrix D)ᵀ *ᵥ (WithLp.toLp 2 fun j ↦
          (∑ i : Fin B, (D i j) ^ 2)⁻¹ * (y j - sciForward D x j))) := by
  rfl

@[simp]
lemma gapStep_apply {B n : ℕ} (D : Fin B → Fin n → ℝ) (μ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin B × Fin n)) (i : Fin B) (j : Fin n) :
    gapStep D μ y x (i, j) =
      x (i, j) + μ * (D i j * ((∑ i' : Fin B, (D i' j) ^ 2)⁻¹ *
        (y j - ∑ i' : Fin B, D i' j * x (i', j)))) := by
  rw [gapStep_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change x (i, j) + μ * ((sciMatrix D)ᵀ *ᵥ
    (fun j ↦ (∑ i' : Fin B, (D i' j) ^ 2)⁻¹ * (y j - sciForward D x j))) (i, j) = _
  rw [sciMatrix_transpose_mulVec_apply]
  simp

/-- When `μ = 1` and every pixel `j` has nonzero mask energy `∑ i, (D i j) ^ 2 ≠ 0`, the GAP step
projects exactly onto the measurement hyperplane `H x^G = y`. -/
theorem sciMatrix_mulVec_gapStep_eq {B n : ℕ} (D : Fin B → Fin n → ℝ)
    (hD : ∀ j : Fin n, ∑ i : Fin B, (D i j) ^ 2 ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    sciForward D (gapStep D 1 y x) = y := by
  ext j
  simp only [sciForward_apply, gapStep_apply, one_mul, mul_add, Finset.sum_add_distrib]
  have hsum : ∑ i : Fin B, D i j * (D i j * ((∑ i' : Fin B, (D i' j) ^ 2)⁻¹ *
      (y j - ∑ i' : Fin B, D i' j * x (i', j)))) =
      y j - ∑ i' : Fin B, D i' j * x (i', j) := by
    have hfac : ∀ i : Fin B,
        D i j * (D i j * ((∑ i' : Fin B, (D i' j) ^ 2)⁻¹ *
          (y j - ∑ i' : Fin B, D i' j * x (i', j)))) =
          (D i j) ^ 2 * ((∑ i' : Fin B, (D i' j) ^ 2)⁻¹ *
            (y j - ∑ i' : Fin B, D i' j * x (i', j))) := fun i ↦ by
      ring
    simp_rw [hfac, ← Finset.sum_mul, ← mul_assoc, mul_inv_cancel₀ (hD j), one_mul]
  rw [hsum]
  ring

/-- Entrywise `[0, 1]` clipping operator `clip(x, 0, 1)` on video cubes
`EuclideanSpace ℝ (Fin B × Fin n)`. -/
def clipUnit {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    EuclideanSpace ℝ (Fin B × Fin n) :=
  WithLp.toLp 2 fun p ↦ max 0 (min 1 (x p))

lemma clipUnit_def {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    clipUnit x = WithLp.toLp 2 fun p ↦ max 0 (min 1 (x p)) := by
  rfl

@[simp]
lemma clipUnit_apply {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n)) (p : Fin B × Fin n) :
    clipUnit x p = max 0 (min 1 (x p)) := by
  rfl

/-- Every coordinate of `clipUnit x` lies in `[0, 1]`. -/
theorem clipUnit_mem_Icc {B n : ℕ} (x : EuclideanSpace ℝ (Fin B × Fin n))
    (p : Fin B × Fin n) : clipUnit x p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Skip-connection fusion `α x^G + (1 - α) x^P`. -/
def skipFusion {B n : ℕ} (α : ℝ) (xG xP : EuclideanSpace ℝ (Fin B × Fin n)) :
    EuclideanSpace ℝ (Fin B × Fin n) :=
  α • xG + (1 - α) • xP

lemma skipFusion_def {B n : ℕ} (α : ℝ) (xG xP : EuclideanSpace ℝ (Fin B × Fin n)) :
    skipFusion α xG xP = α • xG + (1 - α) • xP := by
  rfl

@[simp]
lemma skipFusion_apply {B n : ℕ} (α : ℝ) (xG xP : EuclideanSpace ℝ (Fin B × Fin n))
    (p : Fin B × Fin n) :
    skipFusion α xG xP p = α * xG p + (1 - α) * xP p := by
  rfl

/-- Bagged-DVP averaging over `K` multi-scale DVP estimates `x^P = (1 / K) ∑ k, x^P_k`. -/
def baggedDvpAverage {B n : ℕ} {K : ℕ} (estimates : Fin K → EuclideanSpace ℝ (Fin B × Fin n)) :
    EuclideanSpace ℝ (Fin B × Fin n) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, estimates k

lemma baggedDvpAverage_def {B n K : ℕ} (estimates : Fin K → EuclideanSpace ℝ (Fin B × Fin n)) :
    baggedDvpAverage estimates = (K : ℝ)⁻¹ • ∑ k : Fin K, estimates k := by
  rfl

/-- Single iteration of SCI-BDVP: apply `descent`, clip entrywise to `[0, 1]` via `clipUnit`,
project via `proj`, and fuse via `skipFusion α`. -/
def sciBdvpStep {B n : ℕ}
    (descent : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (proj : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin B × Fin n)) : EuclideanSpace ℝ (Fin B × Fin n) :=
  let xG := clipUnit (descent x)
  let xP := proj xG
  skipFusion α xG xP

lemma sciBdvpStep_def {B n : ℕ}
    (descent : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (proj : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    sciBdvpStep descent proj α x =
      skipFusion α (clipUnit (descent x)) (proj (clipUnit (descent x))) := by
  rfl

/-- `T`-iteration SCI-BDVP trajectory initialized at `x₀ = Hᵀ y`. -/
def sciBdvpRun {B n : ℕ} (D : Fin B → Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (descent : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (proj : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (α : ℝ) (T : ℕ) : EuclideanSpace ℝ (Fin B × Fin n) :=
  (sciBdvpStep descent proj α)^[T] (WithLp.toLp 2 ((sciMatrix D)ᵀ *ᵥ y))

lemma sciBdvpRun_def {B n : ℕ} (D : Fin B → Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (descent : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (proj : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n))
    (α : ℝ) (T : ℕ) :
    sciBdvpRun D y descent proj α T =
      (sciBdvpStep descent proj α)^[T] (WithLp.toLp 2 ((sciMatrix D)ᵀ *ᵥ y)) := by
  rfl

end SciBdvpAlgorithm

end Papers.arxiv_2406_03694
