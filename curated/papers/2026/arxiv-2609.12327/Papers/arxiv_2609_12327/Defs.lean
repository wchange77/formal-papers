module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Wan, "LoRA-RC: Reservoir Computing
   with Low-Rank Adaptation", arXiv:2609.12327 (v1), https://arxiv.org/abs/2609.12327. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Core Definitions for LoRA-RC (Reservoir Computing with Low-Rank Adaptation)

Foundational definitions, norm wrappers, activation regularity, leaky reservoir state-space
dynamics, low-rank recurrent decomposition, admissible core set, and online update rules for
Wenbin Wan, *LoRA-RC: Reservoir Computing with Low-Rank Adaptation* (`arXiv:2609.12327v1`).

## Main declarations

- **Matrix norms & vector operations**: `spectralNorm`, `frobeniusNorm`, `hadamardVec`,
  `outerVec`, `matVec`, `seqLinfNorm`, and `spectralNorm_mul_transpose_of_orthonormal`.
- **Activation functions**: `IsComponentwiseLipschitzOne`,
  `compWiseAct`, `norm_compWiseAct_sub_le`, and `isComponentwiseLipschitzOne_tanh`.
- **Leaky reservoir model**: `reservoirStep`, `reservoirTrajectory`,
  and `readoutPredict`.
- **Admissible set & architecture assumptions**: `coreRadius`, `spectralBall`, `admissibleSet`,
  `loraRecurrent`, `IsBaseStable`, `IsAdmissibleInit`, `HasOrthonormalBases`.
- **Online adaptation signals & update regime**: `readoutPreProj`, `backpropSignal`,
  `coreGrad`, `filterCoreStep`, and `IsValidCoreUpdate`.

## Source correspondence

Corresponds to `z_main.tex` (`arXiv:2609.12327v1`), Sections 2–3:
- Section 2: `spectralNorm`, `frobeniusNorm`, `hadamardVec`, `outerVec`,
  `seqLinfNorm`, `reservoirStep`, `IsComponentwiseLipschitzOne`, `readoutPredict`.
- Section 3: `loraRecurrent`, `coreRadius` and `admissibleSet`, `IsBaseStable`,
  `IsAdmissibleInit`, `HasOrthonormalBases`, `readoutPreProj`, `backpropSignal`, `coreGrad`,
  `filterCoreStep`, and `IsValidCoreUpdate`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12327

open scoped Matrix

/-! ### 1. Matrix Spectral and Frobenius Norms -/

section MatrixNorms

/-- The induced Euclidean matrix 2-norm (spectral norm) `‖A‖` on `Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def spectralNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Definitional expansion of `spectralNorm`. -/
theorem spectralNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralNorm A =
      @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A :=
  rfl

/-- Nonnegativity of `spectralNorm`. -/
@[simp]
theorem spectralNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ spectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_nonneg A

/-- Spectral norm of the zero matrix is `0`. -/
@[simp]
theorem spectralNorm_zero (m n : ℕ) : spectralNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_zero

/-- Triangle inequality for `spectralNorm`. -/
theorem spectralNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_add_le A B

/-- Homogeneity of `spectralNorm` under scalar multiplication. -/
@[simp]
theorem spectralNorm_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralNorm (c • A) = |c| * spectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [spectralNorm, Real.norm_eq_abs] using norm_smul c A

/-- Submultiplicativity of `spectralNorm`. -/
theorem spectralNorm_mul_le {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mul A B

/-- Transpose invariance of `spectralNorm`. -/
@[simp]
theorem spectralNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralNorm Aᵀ = spectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [spectralNorm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

/-- Matrix-vector multiplication bound in `spectralNorm` and Euclidean norm. -/
theorem norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ spectralNorm A * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mulVec A x

/-- Any matrix `U : Matrix (Fin n) (Fin r) ℝ` with orthonormal columns (`Uᵀ * U = 1`) has
`spectralNorm U ≤ 1`. -/
theorem spectralNorm_le_one_of_orthonormal {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) : spectralNorm U ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hsq : spectralNorm U ^ 2 ≤ 1 := by
    have hmul : spectralNorm U * spectralNorm U = spectralNorm (Uᵀ * U) := by
      simpa only [spectralNorm, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
    rw [sq, hmul, hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [spectralNorm_nonneg U]

/-- **Spectral-norm invariance under orthonormal column bases**: if
`U, V : Matrix (Fin n) (Fin r) ℝ` satisfy `Uᵀ * U = 1` and `Vᵀ * V = 1`, then
`spectralNorm (U * M * Vᵀ) = spectralNorm M`. -/
theorem spectralNorm_mul_transpose_of_orthonormal {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    spectralNorm (U * M * Vᵀ) = spectralNorm M := by
  have hU1 : spectralNorm U ≤ 1 := spectralNorm_le_one_of_orthonormal hU
  have hV1 : spectralNorm V ≤ 1 := spectralNorm_le_one_of_orthonormal hV
  have hM0 : 0 ≤ spectralNorm M := spectralNorm_nonneg M
  refine le_antisymm ?_ ?_
  · calc spectralNorm (U * M * Vᵀ)
        ≤ spectralNorm (U * M) * spectralNorm Vᵀ := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm U * spectralNorm M) * spectralNorm V := by
          rw [spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right (spectralNorm_mul_le U M) (spectralNorm_nonneg V)
      _ ≤ (1 * spectralNorm M) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hU1 hM0) hV1
            (spectralNorm_nonneg V) (by positivity)
      _ = spectralNorm M := by ring
  · have hrec : Uᵀ * (U * M * Vᵀ) * V = M := by
      calc Uᵀ * (U * M * Vᵀ) * V
          = (Uᵀ * U) * M * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = 1 * M * 1 := by rw [hU, hV]
        _ = M := by simp
    have hUMV0 : 0 ≤ spectralNorm (U * M * Vᵀ) := spectralNorm_nonneg _
    calc spectralNorm M
        = spectralNorm (Uᵀ * (U * M * Vᵀ) * V) := by rw [hrec]
      _ ≤ spectralNorm (Uᵀ * (U * M * Vᵀ)) * spectralNorm V := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm Uᵀ * spectralNorm (U * M * Vᵀ)) * spectralNorm V :=
          mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg V)
      _ ≤ (1 * spectralNorm (U * M * Vᵀ)) * 1 := by
          rw [spectralNorm_transpose]
          refine mul_le_mul (mul_le_mul_of_nonneg_right hU1 hUMV0) hV1
            (spectralNorm_nonneg V) (by positivity)
      _ = spectralNorm (U * M * Vᵀ) := by ring

/-- The Frobenius norm `‖A‖_F` on `Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A

/-- Definitional expansion of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A =
      @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A :=
  rfl

/-- Nonnegativity of `frobeniusNorm`. -/
@[simp]
theorem frobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg A

/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobeniusNorm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius InnerProductSpace in
  rw [frobeniusNorm_def, norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
  simp [sq]

end MatrixNorms

/-! ### 2. Vector Operations, Sequence Norm, and Lipschitz Activations -/

section VectorsAndActivations

/-- Matrix-vector action `A *ᵥ x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin x

/-- Definitional expansion of `matVec`. -/
theorem matVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVec A x = A.toEuclideanLin x :=
  rfl

/-- Coordinate evaluation of `matVec`. -/
@[simp]
theorem matVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    matVec A x i = ∑ j : Fin n, A i j * x j := by
  simp [matVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Linearity of `matVec` in the vector argument. -/
theorem matVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matVec A (x - y) = matVec A x - matVec A y :=
  map_sub A.toEuclideanLin x y

/-- Operator norm bound for `matVec`. -/
theorem norm_matVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matVec A x‖ ≤ spectralNorm A * ‖x‖ :=
  norm_toEuclideanLin_le A x

/-- Elementwise (Hadamard) product `u ⊙ v` of two Euclidean vectors in `ℝ^n`. -/
noncomputable def hadamardVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ u i * v i)

/-- Definitional expansion of `hadamardVec`. -/
theorem hadamardVec_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    hadamardVec u v = WithLp.toLp 2 (fun i : Fin n ↦ u i * v i) :=
  rfl

/-- Coordinate evaluation of `hadamardVec`. -/
@[simp]
theorem hadamardVec_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardVec u v i = u i * v i :=
  rfl

/-- Rank-one outer product `u vᵀ ∈ ℝ^{m × n}` of two Euclidean vectors. -/
def outerVec {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Definitional expansion of `outerVec`. -/
theorem outerVec_def {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    outerVec u v = Matrix.of fun i j ↦ u i * v j :=
  rfl

/-- Entry evaluation of `outerVec`. -/
@[simp]
theorem outerVec_apply {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) :
    outerVec u v i j = u i * v j :=
  rfl

/-- Sequence supremum norm `‖s‖_∞ = sup_{k ≥ 0} ‖s_k‖`. -/
noncomputable def seqLinfNorm {p : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin p)) : ℝ :=
  sSup (Set.range fun k : ℕ ↦ ‖s k‖)

/-- Definitional expansion of `seqLinfNorm`. -/
theorem seqLinfNorm_def {p : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    seqLinfNorm s = sSup (Set.range fun k : ℕ ↦ ‖s k‖) :=
  rfl

/-- Guarded entry bound `‖s k‖ ≤ seqLinfNorm s` when `s` is norm-bounded. -/
theorem norm_apply_le_seqLinfNorm {p : ℕ} {s : ℕ → EuclideanSpace ℝ (Fin p)}
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖s k‖)) (k : ℕ) :
    ‖s k‖ ≤ seqLinfNorm s :=
  le_csSup hbdd ⟨k, rfl⟩

/-- Nonnegativity of `seqLinfNorm` for any sequence. -/
theorem seqLinfNorm_nonneg {p : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    0 ≤ seqLinfNorm s := by
  by_cases hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖s k‖)
  · exact le_trans (norm_nonneg (s 0)) (norm_apply_le_seqLinfNorm hbdd 0)
  · simp [seqLinfNorm, Real.sSup_of_not_bddAbove hbdd]

/-- **Assumption 1**: scalar activation `σ : ℝ → ℝ` is Lipschitz
with constant `L_σ ≤ 1`. -/
def IsComponentwiseLipschitzOne (σ : ℝ → ℝ) : Prop :=
  ∃ L : NNReal, (L : ℝ) ≤ 1 ∧ LipschitzWith L σ

/-- Definitional expansion of `IsComponentwiseLipschitzOne`. -/
theorem isComponentwiseLipschitzOne_def (σ : ℝ → ℝ) :
    IsComponentwiseLipschitzOne σ ↔ ∃ L : NNReal, (L : ℝ) ≤ 1 ∧ LipschitzWith L σ :=
  Iff.rfl

/-- Equivalence between `IsComponentwiseLipschitzOne σ` and `LipschitzWith 1 σ`. -/
@[simp]
theorem isComponentwiseLipschitzOne_iff_lipschitzWith_one (σ : ℝ → ℝ) :
    IsComponentwiseLipschitzOne σ ↔ LipschitzWith 1 σ := by
  refine ⟨fun ⟨L, hL1, hL⟩ ↦ hL.weaken (NNReal.coe_le_coe.mp hL1), fun h1 ↦ ⟨1, le_rfl, h1⟩⟩

/-- Componentwise application of a scalar activation `σ : ℝ → ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def compWiseAct (σ : ℝ → ℝ) {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ σ (z i))

/-- Definitional expansion of `compWiseAct`. -/
theorem compWiseAct_def (σ : ℝ → ℝ) {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    compWiseAct σ z = WithLp.toLp 2 (fun i : Fin n ↦ σ (z i)) :=
  rfl

/-- Coordinate evaluation of `compWiseAct`. -/
@[simp]
theorem compWiseAct_apply (σ : ℝ → ℝ) {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    compWiseAct σ z i = σ (z i) :=
  rfl

/-- Under `IsComponentwiseLipschitzOne σ`, the componentwise vector map `compWiseAct σ` is
1-Lipschitz in Euclidean norm: `‖compWiseAct σ z - compWiseAct σ z'‖ ≤ ‖z - z'‖`. -/
theorem norm_compWiseAct_sub_le {σ : ℝ → ℝ} (hσ : IsComponentwiseLipschitzOne σ) {n : ℕ}
    (z z' : EuclideanSpace ℝ (Fin n)) :
    ‖compWiseAct σ z - compWiseAct σ z'‖ ≤ ‖z - z'‖ := by
  have h1 : LipschitzWith 1 σ :=
    (isComponentwiseLipschitzOne_iff_lipschitzWith_one σ).mp hσ
  have hsq : ‖compWiseAct σ z - compWiseAct σ z'‖ ^ 2 ≤ ‖z - z'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |σ (z i) - σ (z' i)| ≤ |z i - z' i| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h1.dist_le_mul (z i) (z' i)
    have hsq_i : (σ (z i) - σ (z' i)) ^ 2 ≤ (z i - z' i) ^ 2 := by
      nlinarith [sq_abs (σ (z i) - σ (z' i)), sq_abs (z i - z' i),
        abs_nonneg (σ (z i) - σ (z' i)), abs_nonneg (z i - z' i)]
    simpa only [PiLp.sub_apply, compWiseAct_apply, Real.norm_eq_abs, sq_abs] using hsq_i
  nlinarith [norm_nonneg (compWiseAct σ z - compWiseAct σ z'), norm_nonneg (z - z')]

/-- The hyperbolic tangent activation `Real.tanh` satisfies `IsComponentwiseLipschitzOne`. -/
theorem isComponentwiseLipschitzOne_tanh : IsComponentwiseLipschitzOne Real.tanh := by
  rw [isComponentwiseLipschitzOne_iff_lipschitzWith_one]
  have hdiff : Differentiable ℝ Real.tanh := by
    have heq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.differentiable_sinh.div Real.differentiable_cosh fun t ↦ (Real.cosh_pos t).ne'
  refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hderiv : deriv Real.tanh x = (Real.cosh x ^ 2)⁻¹ := by
    have hsc : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
      (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
    have heq : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
      funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
    rw [heq] at hsc
    rw [hsc.deriv]
    have hch : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [hcosh_ne]
    linarith
  have hnonneg : 0 ≤ deriv Real.tanh x := by
    rw [hderiv]
    positivity
  rw [Real.nnNorm_of_nonneg hnonneg, ← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mk, hderiv]
  have hcosh1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hcosh_sq : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  exact inv_le_one_of_one_le₀ hcosh_sq

end VectorsAndActivations

/-! ### 3. Leaky Reservoir Dynamics, Admissible Core Set, and LoRA-RC Architecture -/

section LoRARCDefs

/-- One discrete-time leaky reservoir step:
`r_{k+1} = (1 - α) r_k + α σ(W_k r_k + W^{in} s_k)`. -/
noncomputable def reservoirStep {n p : ℕ} (α : ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (Win : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - α) • r + α • compWiseAct σ (matVec W r + matVec Win s)

/-- Definitional expansion of `reservoirStep`. -/
theorem reservoirStep_def {n p : ℕ} (α : ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (Win : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin p)) :
    reservoirStep α σ W Win r s =
      (1 - α) • r + α • compWiseAct σ (matVec W r + matVec Win s) :=
  rfl

/-- Reservoir state trajectory `{r_k}_{k ≥ 0}` driven by a time-varying recurrent matrix
sequence `W : ℕ → Matrix (Fin n) (Fin n) ℝ` and input sequence `s : ℕ → EuclideanSpace ℝ (Fin p)`
from initial state `r₀`. -/
noncomputable def reservoirTrajectory {n p : ℕ} (α : ℝ) (σ : ℝ → ℝ)
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (Win : Matrix (Fin n) (Fin p) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => r₀
  | k + 1 => reservoirStep α σ (W k) Win (reservoirTrajectory α σ W Win r₀ s k) (s k)

/-- Initial state of `reservoirTrajectory`. -/
@[simp]
theorem reservoirTrajectory_zero {n p : ℕ} (α : ℝ) (σ : ℝ → ℝ)
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (Win : Matrix (Fin n) (Fin p) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    reservoirTrajectory α σ W Win r₀ s 0 = r₀ :=
  rfl

/-- Recursive step of `reservoirTrajectory`. -/
@[simp]
theorem reservoirTrajectory_succ {n p : ℕ} (α : ℝ) (σ : ℝ → ℝ)
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (Win : Matrix (Fin n) (Fin p) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (s : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    reservoirTrajectory α σ W Win r₀ s (k + 1) =
      reservoirStep α σ (W k) Win (reservoirTrajectory α σ W Win r₀ s k) (s k) :=
  rfl

/-- One-step-ahead linear readout prediction `ŷ_{k+1} = W^{out}_k r_{k+1}` (Section 2). -/
noncomputable def readoutPredict {q n : ℕ} (Wout : Matrix (Fin q) (Fin n) ℝ)
    (rNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin q) :=
  matVec Wout rNext

/-- Definitional expansion of `readoutPredict`. -/
theorem readoutPredict_def {q n : ℕ} (Wout : Matrix (Fin q) (Fin n) ℝ)
    (rNext : EuclideanSpace ℝ (Fin n)) :
    readoutPredict Wout rNext = matVec Wout rNext :=
  rfl

/-- Core spectral-norm radius `ρ_M = κ - κ₀`. -/
def coreRadius (κ₀ κ : ℝ) : ℝ := κ - κ₀

/-- Definitional expansion of `coreRadius`. -/
theorem coreRadius_def (κ₀ κ : ℝ) : coreRadius κ₀ κ = κ - κ₀ := rfl

/-- Positivity of `coreRadius κ₀ κ` when `κ₀ < κ`. -/
theorem coreRadius_pos {κ₀ κ : ℝ} (hκ : κ₀ < κ) : 0 < coreRadius κ₀ κ :=
  sub_pos.mpr hκ

/-- Closed spectral-norm ball `{A ∈ ℝ^{m × n} : ‖A‖ ≤ R}`. -/
def spectralBall (m n : ℕ) (R : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A : Matrix (Fin m) (Fin n) ℝ | spectralNorm A ≤ R}

/-- Definitional expansion of `spectralBall`. -/
theorem spectralBall_def (m n : ℕ) (R : ℝ) :
    spectralBall m n R = {A : Matrix (Fin m) (Fin n) ℝ | spectralNorm A ≤ R} :=
  rfl

/-- Membership equivalence for `spectralBall`. -/
@[simp]
theorem mem_spectralBall_iff {m n : ℕ} {R : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ spectralBall m n R ↔ spectralNorm A ≤ R :=
  Iff.rfl

/-- **Definition 1**: the admissible core set
`ℳ = {M ∈ ℝ^{r × r} : ‖M‖ ≤ ρ_M}` where `ρ_M = κ - κ₀`. -/
def admissibleSet (r : ℕ) (κ₀ κ : ℝ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  spectralBall r r (coreRadius κ₀ κ)

/-- Definitional expansion of `admissibleSet`. -/
theorem admissibleSet_def (r : ℕ) (κ₀ κ : ℝ) :
    admissibleSet r κ₀ κ = spectralBall r r (coreRadius κ₀ κ) :=
  rfl

/-- Membership equivalence for `admissibleSet`. -/
@[simp]
theorem mem_admissibleSet_iff {r : ℕ} {κ₀ κ : ℝ} {M : Matrix (Fin r) (Fin r) ℝ} :
    M ∈ admissibleSet r κ₀ κ ↔ spectralNorm M ≤ coreRadius κ₀ κ :=
  Iff.rfl

/-- Low-rank adapted recurrent matrix `W(M) = W₀ + U M Vᵀ` (Section 3). -/
def loraRecurrent {n r : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix (Fin n) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  W₀ + U * M * Vᵀ

/-- Definitional expansion of `loraRecurrent`. -/
theorem loraRecurrent_def {n r : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix (Fin n) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
    loraRecurrent W₀ U V M = W₀ + U * M * Vᵀ :=
  rfl

/-- **Assumption 2**: base reservoir stability `‖W₀‖ ≤ κ₀`. -/
def IsBaseStable {n : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ) (κ₀ : ℝ) : Prop :=
  spectralNorm W₀ ≤ κ₀

/-- Definitional expansion of `IsBaseStable`. -/
theorem isBaseStable_def {n : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ) (κ₀ : ℝ) :
    IsBaseStable W₀ κ₀ ↔ spectralNorm W₀ ≤ κ₀ :=
  Iff.rfl

/-- **Assumption 3**: initial fast and applied cores lie in `ℳ`. -/
def IsAdmissibleInit {r : ℕ} (Mhat₀ M₀ : Matrix (Fin r) (Fin r) ℝ) (κ₀ κ : ℝ) : Prop :=
  Mhat₀ ∈ admissibleSet r κ₀ κ ∧ M₀ ∈ admissibleSet r κ₀ κ

/-- Definitional expansion of `IsAdmissibleInit`. -/
theorem isAdmissibleInit_def {r : ℕ} (Mhat₀ M₀ : Matrix (Fin r) (Fin r) ℝ) (κ₀ κ : ℝ) :
    IsAdmissibleInit Mhat₀ M₀ κ₀ κ ↔
      Mhat₀ ∈ admissibleSet r κ₀ κ ∧ M₀ ∈ admissibleSet r κ₀ κ :=
  Iff.rfl

/-- **Assumption 4**: fixed adaptation bases `U, V ∈ ℝ^{n × r}` satisfy
`Uᵀ U = I` and `Vᵀ V = I` (and `W^{in}` has finite spectral norm `spectralNorm Win`). -/
def HasOrthonormalBases {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1

/-- Definitional expansion of `HasOrthonormalBases`. -/
theorem hasOrthonormalBases_def {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) :
    HasOrthonormalBases U V ↔ Uᵀ * U = 1 ∧ Vᵀ * V = 1 :=
  Iff.rfl

/-- Unprojected normalized stochastic-gradient readout step:
`W^{out}_k + η_R (e_{k+1} r_{k+1}ᵀ) / (ε + ‖r_{k+1}‖²)`. -/
noncomputable def readoutPreProj {q n : ℕ} (Wout : Matrix (Fin q) (Fin n) ℝ)
    (e : EuclideanSpace ℝ (Fin q)) (rNext : EuclideanSpace ℝ (Fin n))
    (ηR ε : ℝ) : Matrix (Fin q) (Fin n) ℝ :=
  Wout + (ηR / (ε + ‖rNext‖ ^ 2)) • outerVec e rNext

/-- Definitional expansion of `readoutPreProj`. -/
theorem readoutPreProj_def {q n : ℕ} (Wout : Matrix (Fin q) (Fin n) ℝ)
    (e : EuclideanSpace ℝ (Fin q)) (rNext : EuclideanSpace ℝ (Fin n))
    (ηR ε : ℝ) :
    readoutPreProj Wout e rNext ηR ε =
      Wout + (ηR / (ε + ‖rNext‖ ^ 2)) • outerVec e rNext :=
  rfl

/-- Backpropagated local activation signal (Section 3.2):
`δ^a_k = -α (σ'(a_k) ⊙ (W^{out}_k)ᵀ e_{k+1})`. -/
noncomputable def backpropSignal {q n : ℕ} (α : ℝ) (σ' : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (Wout : Matrix (Fin q) (Fin n) ℝ)
    (e : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin n) :=
  (-α) • hadamardVec (compWiseAct σ' a) (matVec Woutᵀ e)

/-- Definitional expansion of `backpropSignal`. -/
theorem backpropSignal_def {q n : ℕ} (α : ℝ) (σ' : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (Wout : Matrix (Fin q) (Fin n) ℝ)
    (e : EuclideanSpace ℝ (Fin q)) :
    backpropSignal α σ' a Wout e =
      (-α) • hadamardVec (compWiseAct σ' a) (matVec Woutᵀ e) :=
  rfl

/-- Projected core adaptation gradient signal:
`G^M_k = Uᵀ (δ^a_k r_kᵀ) V + λ_M M̂_k`. -/
noncomputable def coreGrad {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ)
    (δa rVec : EuclideanSpace ℝ (Fin n)) (lamM : ℝ) (Mhat : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Uᵀ * outerVec δa rVec * V + lamM • Mhat

/-- Definitional expansion of `coreGrad`. -/
theorem coreGrad_def {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ)
    (δa rVec : EuclideanSpace ℝ (Fin n)) (lamM : ℝ) (Mhat : Matrix (Fin r) (Fin r) ℝ) :
    coreGrad U V δa rVec lamM Mhat = Uᵀ * outerVec δa rVec * V + lamM • Mhat :=
  rfl

/-- First-order low-pass filter step:
`M_{k+1} = (1 - β) M_k + β M̂_{k+1}`. -/
def filterCoreStep {r : ℕ} (β : ℝ) (M MhatNext : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (1 - β) • M + β • MhatNext

/-- Definitional expansion of `filterCoreStep`. -/
theorem filterCoreStep_def {r : ℕ} (β : ℝ) (M MhatNext : Matrix (Fin r) (Fin r) ℝ) :
    filterCoreStep β M MhatNext = (1 - β) • M + β • MhatNext :=
  rfl

/-- **Assumption 5**: at each time step `k`, recurrent adaptation is
either frozen (`M̂_{k+1} = M̂_k` and `M_{k+1} = M_k`) or performed by projecting a tentative
fast-core iterate onto `ℳ` followed by low-pass filtering. -/
def IsValidCoreUpdate {r : ℕ} (β : ℝ)
    (proj : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ)
    (Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ k : ℕ,
    (Mhat (k + 1) = Mhat k ∧ M (k + 1) = M k) ∨
      (∃ Mtilde : Matrix (Fin r) (Fin r) ℝ,
        Mhat (k + 1) = proj Mtilde ∧ M (k + 1) = filterCoreStep β (M k) (Mhat (k + 1)))

/-- Definitional expansion of `IsValidCoreUpdate`. -/
theorem isValidCoreUpdate_def {r : ℕ} (β : ℝ)
    (proj : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ)
    (Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    IsValidCoreUpdate β proj Mhat M ↔
      ∀ k : ℕ,
        (Mhat (k + 1) = Mhat k ∧ M (k + 1) = M k) ∨
          (∃ Mtilde : Matrix (Fin r) (Fin r) ℝ,
            Mhat (k + 1) = proj Mtilde ∧ M (k + 1) = filterCoreStep β (M k) (Mhat (k + 1))) :=
  Iff.rfl

end LoRARCDefs

end Papers.arxiv_2609_12327
