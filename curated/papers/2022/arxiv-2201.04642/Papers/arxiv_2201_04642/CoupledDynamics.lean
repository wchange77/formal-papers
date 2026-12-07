module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R. Sowinski, Jonathan
   Carroll-Nellenback, Jeremy M. DeSilva, Adam Frank, Gourab Ghoshal, Marcelo Gleiser, Hari
   Seldon, "Consensus between Epistemic Agents is Difficult", arXiv:2201.04642 (v1),
   https://arxiv.org/abs/2201.04642, DOI: https://doi.org/10.3390/e24101378. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Coupled Linear SDE Operators, Spectral Decomposition, and Matrix Exponential

Formalizes the dimensional and dimensionless drift and noise operators, natural time and length
scales, deterministic and stochastic asymmetry parameters, eigenvector diagonalization, rotated
noise covariance, and idempotent matrix exponential for the two-process coupled linear stochastic
differential equation of Sowinski et al., *Consensus between Epistemic Agents is Difficult*
(`arXiv:2201.04642v1`).

## Main declarations

- `Papers.arxiv_2201_04642.driftMatrix`, `noiseMatrix`: dimensional deterministic drift and
  stochastic diffusion matrices (`A`, `B`).
- `Papers.arxiv_2201_04642.naturalTimeScale`, `naturalLengthScale`, `asymmetryParam`:
  characteristic scales `τ`, `ℓ` and asymmetry parameters `a`, `b`.
- `Papers.arxiv_2201_04642.dimlessDrift`, `dimlessNoise`: dimensionless drift and noise
  matrices (`Ã`, `B̃`), together with scaling identities `dimlessDrift_eq_scale` and
  `dimlessNoise_eq_scale`.
- `Papers.arxiv_2201_04642.eigenvecZero`, `eigenvecOne`, `similarityMatrix`,
  `similarityMatrixInv`: normal-mode eigenvectors `v₀`, `v₁` and similarity matrices `S`, `S⁻¹`
  diagonalizing `dimlessDrift a` (`similarityMatrixInv_mul_dimlessDrift_mul_similarityMatrix`).
- `Papers.arxiv_2201_04642.rotatedNoiseCov`, `rotatedNoiseCov_eq`: rotated noise covariance
  `S⁻¹ B̃ B̃ᵀ S⁻ᵀ` in the normal-mode frame.
- `Papers.arxiv_2201_04642.dimlessDrift_sq`, `exp_smul_dimlessDrift`,
  `exp_neg_smul_dimlessDrift`, `hasDerivAt_exp_neg_smul_dimlessDrift_mulVec`: idempotence
  `Ã² = Ã`, closed-form matrix exponential `exp(t Ã) = I + (eᵗ - 1) Ã`, and homogeneous ODE
  derivative.

## Source correspondence

- Equations `(4)`–`(7)` and Appendix `A1.1` (`main_ArXiV.tex`, lines `173`–`194`, `276`–`317`):
  `driftMatrix`, `noiseMatrix`, `naturalTimeScale`, `naturalLengthScale`, `asymmetryParam`,
  `dimlessDrift`, `dimlessNoise`, `asymmetryParam_mem_Ioo`, `dimlessDrift_eq_scale`,
  `dimlessNoise_eq_scale`.
- Appendix `A1.2` (`main_ArXiV.tex`, lines `319`–`366`): `eigenvecZero`, `eigenvecOne`,
  `similarityMatrix`, `similarityMatrixInv`, `dimlessDrift_mulVec_eigenvecZero`,
  `dimlessDrift_mulVec_eigenvecOne`, `similarityMatrix_mul_inv`, `inv_mul_similarityMatrix`,
  `similarityMatrixInv_mul_dimlessDrift_mul_similarityMatrix`, `rotatedNoiseCov`,
  `rotatedNoiseCov_eq`.
- Appendix `A1.3` (`main_ArXiV.tex`, lines `367`–`388`): `dimlessDrift_sq`,
  `exp_smul_dimlessDrift`, `exp_neg_smul_dimlessDrift`,
  `hasDerivAt_exp_neg_smul_dimlessDrift_mulVec`.

## Formalization Notes

In Appendix `A1.2` (`main_ArXiV.tex`, lines `351`–`355`), the diagonal entries of the rotated
noise covariance `S⁻¹ B̃ B̃ᵀ S⁻ᵀ` are printed in swapped order because the text lists the
eigenvalue-`1` mode `Y₁` before the eigenvalue-`0` mode `Y₂` despite defining `S = [v₀ v₁]`.
`rotatedNoiseCov_eq` gives the exact entries corresponding to `S = [v₀ v₁]`.
-/

namespace Papers.arxiv_2201_04642

private lemma sqrt_two_mul_one_add_sq (a : ℝ) :
    Real.sqrt (2 * (1 + a ^ 2)) = Real.sqrt 2 * Real.sqrt (1 + a ^ 2) :=
  Real.sqrt_mul (by norm_num) (1 + a ^ 2)

private lemma sqrt_one_add_sq_div_two (a : ℝ) :
    Real.sqrt ((1 + a ^ 2) / 2) = Real.sqrt (1 + a ^ 2) / Real.sqrt 2 :=
  Real.sqrt_div (by positivity) 2

end Papers.arxiv_2201_04642

@[expose] public section

namespace Papers.arxiv_2201_04642

open scoped Matrix

/-! ### Dimensional and dimensionless operators and scales -/

/-- Dimensional deterministic coupling matrix `A = [[α₁, -α₁], [-α₂, α₂]]` for two linearly
coupled processes. -/
noncomputable def driftMatrix (α₁ α₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => α₁
    | 0, 1 => -α₁
    | 1, 0 => -α₂
    | 1, 1 => α₂

theorem driftMatrix_def (α₁ α₂ : ℝ) :
    driftMatrix α₁ α₂ =
      Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => α₁
        | 0, 1 => -α₁
        | 1, 0 => -α₂
        | 1, 1 => α₂ := rfl

@[simp]
theorem driftMatrix_apply_zero_zero (α₁ α₂ : ℝ) : driftMatrix α₁ α₂ 0 0 = α₁ := rfl

@[simp]
theorem driftMatrix_apply_zero_one (α₁ α₂ : ℝ) : driftMatrix α₁ α₂ 0 1 = -α₁ := rfl

@[simp]
theorem driftMatrix_apply_one_zero (α₁ α₂ : ℝ) : driftMatrix α₁ α₂ 1 0 = -α₂ := rfl

@[simp]
theorem driftMatrix_apply_one_one (α₁ α₂ : ℝ) : driftMatrix α₁ α₂ 1 1 = α₂ := rfl

/-- Dimensional diagonal noise amplitude matrix `B = diag(β₁, β₂)` for independent white-noise
forcing of two processes. -/
noncomputable def noiseMatrix (β₁ β₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => β₁
    | 1, 1 => β₂
    | _, _ => 0

theorem noiseMatrix_def (β₁ β₂ : ℝ) :
    noiseMatrix β₁ β₂ =
      Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => β₁
        | 1, 1 => β₂
        | _, _ => 0 := rfl

@[simp]
theorem noiseMatrix_apply_zero_zero (β₁ β₂ : ℝ) : noiseMatrix β₁ β₂ 0 0 = β₁ := rfl

@[simp]
theorem noiseMatrix_apply_zero_one (β₁ β₂ : ℝ) : noiseMatrix β₁ β₂ 0 1 = 0 := rfl

@[simp]
theorem noiseMatrix_apply_one_zero (β₁ β₂ : ℝ) : noiseMatrix β₁ β₂ 1 0 = 0 := rfl

@[simp]
theorem noiseMatrix_apply_one_one (β₁ β₂ : ℝ) : noiseMatrix β₁ β₂ 1 1 = β₂ := rfl

/-- Natural relaxation time scale `τ = (α₁ + α₂)⁻¹` determined by the deterministic coupling
rates `α₁` and `α₂`. -/
noncomputable def naturalTimeScale (α₁ α₂ : ℝ) : ℝ :=
  (α₁ + α₂)⁻¹

theorem naturalTimeScale_def (α₁ α₂ : ℝ) :
    naturalTimeScale α₁ α₂ = (α₁ + α₂)⁻¹ := rfl

/-- Natural characteristic length scale `ℓ = √(α₁ + α₂) / (β₁ + β₂)` determined by the
deterministic and stochastic coupling parameters. -/
noncomputable def naturalLengthScale (α₁ α₂ β₁ β₂ : ℝ) : ℝ :=
  Real.sqrt (α₁ + α₂) / (β₁ + β₂)

theorem naturalLengthScale_def (α₁ α₂ β₁ β₂ : ℝ) :
    naturalLengthScale α₁ α₂ β₁ β₂ = Real.sqrt (α₁ + α₂) / (β₁ + β₂) := rfl

/-- Dimensionless asymmetry parameter `(x₁ - x₂) / (x₁ + x₂)` formed from two coupling
constants `x₁, x₂`. -/
noncomputable def asymmetryParam (x₁ x₂ : ℝ) : ℝ :=
  (x₁ - x₂) / (x₁ + x₂)

theorem asymmetryParam_def (x₁ x₂ : ℝ) :
    asymmetryParam x₁ x₂ = (x₁ - x₂) / (x₁ + x₂) := rfl

/-- Dimensionless deterministic drift matrix `Ã = (1 / 2) • [[1 + a, -(1 + a)], [-(1 - a), 1 - a]]`
parameterized by the deterministic asymmetry `a`. -/
noncomputable def dimlessDrift (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) •
    Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => 1 + a
      | 0, 1 => -(1 + a)
      | 1, 0 => -(1 - a)
      | 1, 1 => 1 - a

theorem dimlessDrift_def (a : ℝ) :
    dimlessDrift a =
      (1 / 2 : ℝ) •
        Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => 1 + a
          | 0, 1 => -(1 + a)
          | 1, 0 => -(1 - a)
          | 1, 1 => 1 - a := rfl

@[simp]
theorem dimlessDrift_apply_zero_zero (a : ℝ) : dimlessDrift a 0 0 = (1 + a) / 2 := by
  simp [dimlessDrift_def, div_eq_inv_mul]

@[simp]
theorem dimlessDrift_apply_zero_one (a : ℝ) : dimlessDrift a 0 1 = -(1 + a) / 2 := by
  simp [dimlessDrift_def, div_eq_inv_mul]

@[simp]
theorem dimlessDrift_apply_one_zero (a : ℝ) : dimlessDrift a 1 0 = -(1 - a) / 2 := by
  simp [dimlessDrift_def, div_eq_inv_mul]

@[simp]
theorem dimlessDrift_apply_one_one (a : ℝ) : dimlessDrift a 1 1 = (1 - a) / 2 := by
  simp [dimlessDrift_def, div_eq_inv_mul]

/-- Dimensionless stochastic noise matrix `B̃ = (1 / 2) • diag(1 + b, 1 - b)` parameterized by
the stochastic asymmetry `b`. -/
noncomputable def dimlessNoise (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) •
    Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => 1 + b
      | 1, 1 => 1 - b
      | _, _ => 0

theorem dimlessNoise_def (b : ℝ) :
    dimlessNoise b =
      (1 / 2 : ℝ) •
        Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => 1 + b
          | 1, 1 => 1 - b
          | _, _ => 0 := rfl

@[simp]
theorem dimlessNoise_apply_zero_zero (b : ℝ) : dimlessNoise b 0 0 = (1 + b) / 2 := by
  simp [dimlessNoise_def, div_eq_inv_mul]

@[simp]
theorem dimlessNoise_apply_zero_one (b : ℝ) : dimlessNoise b 0 1 = 0 := by
  simp [dimlessNoise_def]

@[simp]
theorem dimlessNoise_apply_one_zero (b : ℝ) : dimlessNoise b 1 0 = 0 := by
  simp [dimlessNoise_def]

@[simp]
theorem dimlessNoise_apply_one_one (b : ℝ) : dimlessNoise b 1 1 = (1 - b) / 2 := by
  simp [dimlessNoise_def, div_eq_inv_mul]

/-- For strictly positive coupling rates `x₁, x₂ > 0`, the asymmetry parameter
`(x₁ - x₂) / (x₁ + x₂)` lies strictly inside `(-1, 1)`. -/
theorem asymmetryParam_mem_Ioo {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    asymmetryParam x₁ x₂ ∈ Set.Ioo (-1) 1 := by
  rw [asymmetryParam_def, Set.mem_Ioo, lt_div_iff₀ (by linarith), div_lt_one (by linarith)]
  constructor <;> linarith

/-- Rescaling the dimensional drift matrix `A` by the natural time scale `τ = (α₁ + α₂)⁻¹` yields
the dimensionless drift operator `Ã(a)` with `a = (α₁ - α₂) / (α₁ + α₂)`. -/
theorem dimlessDrift_eq_scale {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≠ 0) :
    naturalTimeScale α₁ α₂ • driftMatrix α₁ α₂ = dimlessDrift (asymmetryParam α₁ α₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [naturalTimeScale_def, asymmetryParam_def] <;> field_simp <;> ring

/-- Rescaling the dimensional noise matrix `B` by `ℓ √τ` yields the dimensionless noise operator
`B̃(b)` with `b = (β₁ - β₂) / (β₁ + β₂)`. -/
theorem dimlessNoise_eq_scale {α₁ α₂ β₁ β₂ : ℝ} (hα : 0 < α₁ + α₂) (hβ : β₁ + β₂ ≠ 0) :
    (naturalLengthScale α₁ α₂ β₁ β₂ * Real.sqrt (naturalTimeScale α₁ α₂)) • noiseMatrix β₁ β₂ =
      dimlessNoise (asymmetryParam β₁ β₂) := by
  have hsqrt : Real.sqrt (α₁ + α₂) * (Real.sqrt (α₁ + α₂))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, noiseMatrix_apply_zero_zero,
      smul_eq_mul, dimlessNoise_apply_zero_zero, naturalLengthScale_def, naturalTimeScale_def,
      asymmetryParam_def, Real.sqrt_inv]
    calc
      Real.sqrt (α₁ + α₂) / (β₁ + β₂) * (Real.sqrt (α₁ + α₂))⁻¹ * β₁ =
          (Real.sqrt (α₁ + α₂) * (Real.sqrt (α₁ + α₂))⁻¹) * (β₁ / (β₁ + β₂)) := by ring
      _ = β₁ / (β₁ + β₂) := by rw [hsqrt, one_mul]
      _ = (1 + (β₁ - β₂) / (β₁ + β₂)) / 2 := by field_simp; ring
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.smul_apply, noiseMatrix_apply_one_one,
      smul_eq_mul, dimlessNoise_apply_one_one, naturalLengthScale_def, naturalTimeScale_def,
      asymmetryParam_def, Real.sqrt_inv]
    calc
      Real.sqrt (α₁ + α₂) / (β₁ + β₂) * (Real.sqrt (α₁ + α₂))⁻¹ * β₂ =
          (Real.sqrt (α₁ + α₂) * (Real.sqrt (α₁ + α₂))⁻¹) * (β₂ / (β₁ + β₂)) := by ring
      _ = β₂ / (β₁ + β₂) := by rw [hsqrt, one_mul]
      _ = (1 - (β₁ - β₂) / (β₁ + β₂)) / 2 := by field_simp; ring

/-! ### Spectral decomposition and normal-mode basis -/

/-- Normalized null eigenvector `v₀ = (1 / √2) (1, 1)ᵀ` of `dimlessDrift a` corresponding to
translational invariance of the center of mass. -/
noncomputable def eigenvecZero : Fin 2 → ℝ :=
  fun _ ↦ 1 / Real.sqrt 2

theorem eigenvecZero_def : eigenvecZero = fun _ ↦ 1 / Real.sqrt 2 := rfl

@[simp]
theorem eigenvecZero_apply (i : Fin 2) : eigenvecZero i = 1 / Real.sqrt 2 := rfl

/-- Normalized unit-eigenvalue eigenvector `v₁ = (2(1 + a²))⁻¹/² (-(1 + a), 1 - a)ᵀ` of
`dimlessDrift a` corresponding to relative separation relaxation. -/
noncomputable def eigenvecOne (a : ℝ) : Fin 2 → ℝ :=
  fun i ↦
    match i with
    | 0 => -(1 + a) / Real.sqrt (2 * (1 + a ^ 2))
    | 1 => (1 - a) / Real.sqrt (2 * (1 + a ^ 2))

theorem eigenvecOne_def (a : ℝ) :
    eigenvecOne a =
      fun i ↦
        match i with
        | 0 => -(1 + a) / Real.sqrt (2 * (1 + a ^ 2))
        | 1 => (1 - a) / Real.sqrt (2 * (1 + a ^ 2)) := rfl

@[simp]
theorem eigenvecOne_apply_zero (a : ℝ) :
    eigenvecOne a 0 = -(1 + a) / Real.sqrt (2 * (1 + a ^ 2)) := rfl

@[simp]
theorem eigenvecOne_apply_one (a : ℝ) :
    eigenvecOne a 1 = (1 - a) / Real.sqrt (2 * (1 + a ^ 2)) := rfl

/-- Similarity matrix `S = [v₀ v₁]` whose columns are the normal-mode eigenvectors of
`dimlessDrift a`. -/
noncomputable def similarityMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match j with
    | 0 => eigenvecZero i
    | 1 => eigenvecOne a i

theorem similarityMatrix_def (a : ℝ) :
    similarityMatrix a =
      Matrix.of fun (i j : Fin 2) ↦
        match j with
        | 0 => eigenvecZero i
        | 1 => eigenvecOne a i := rfl

@[simp]
theorem similarityMatrix_apply_zero (a : ℝ) (i : Fin 2) :
    similarityMatrix a i 0 = eigenvecZero i := rfl

@[simp]
theorem similarityMatrix_apply_one (a : ℝ) (i : Fin 2) :
    similarityMatrix a i 1 = eigenvecOne a i := rfl

/-- Inverse similarity matrix `S⁻¹` mapping original coordinates `(X₁, X₂)` to normal-mode
coordinates `(Y₁, Y₂) = S⁻¹ X`. -/
noncomputable def similarityMatrixInv (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => (1 - a) / Real.sqrt 2
    | 0, 1 => (1 + a) / Real.sqrt 2
    | 1, 0 => -Real.sqrt ((1 + a ^ 2) / 2)
    | 1, 1 => Real.sqrt ((1 + a ^ 2) / 2)

theorem similarityMatrixInv_def (a : ℝ) :
    similarityMatrixInv a =
      Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => (1 - a) / Real.sqrt 2
        | 0, 1 => (1 + a) / Real.sqrt 2
        | 1, 0 => -Real.sqrt ((1 + a ^ 2) / 2)
        | 1, 1 => Real.sqrt ((1 + a ^ 2) / 2) := rfl

@[simp]
theorem similarityMatrixInv_apply_zero_zero (a : ℝ) :
    similarityMatrixInv a 0 0 = (1 - a) / Real.sqrt 2 := rfl

@[simp]
theorem similarityMatrixInv_apply_zero_one (a : ℝ) :
    similarityMatrixInv a 0 1 = (1 + a) / Real.sqrt 2 := rfl

@[simp]
theorem similarityMatrixInv_apply_one_zero (a : ℝ) :
    similarityMatrixInv a 1 0 = -Real.sqrt ((1 + a ^ 2) / 2) := rfl

@[simp]
theorem similarityMatrixInv_apply_one_one (a : ℝ) :
    similarityMatrixInv a 1 1 = Real.sqrt ((1 + a ^ 2) / 2) := rfl

/-- `eigenvecZero` spans the `0`-eigenspace of `dimlessDrift a`. -/
theorem dimlessDrift_mulVec_eigenvecZero (a : ℝ) :
    dimlessDrift a *ᵥ eigenvecZero = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `eigenvecOne a` spans the `1`-eigenspace of `dimlessDrift a`. -/
theorem dimlessDrift_mulVec_eigenvecOne (a : ℝ) :
    dimlessDrift a *ᵥ eigenvecOne a = eigenvecOne a := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The dimensionless drift matrix `Ã(a)` is an oblique projection: `Ã(a)² = Ã(a)`. -/
theorem dimlessDrift_sq (a : ℝ) :
    dimlessDrift a * dimlessDrift a = dimlessDrift a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Right-inverse identity `S(a) S(a)⁻¹ = I`. -/
theorem similarityMatrix_mul_inv (a : ℝ) :
    similarityMatrix a * similarityMatrixInv a = 1 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have ha : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [similarityMatrix_def, eigenvecOne_def, similarityMatrixInv_def,
    sqrt_two_mul_one_add_sq, sqrt_one_add_sq_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;>
    simp only [h2sq] <;>
    ring

/-- Left-inverse identity `S(a)⁻¹ S(a) = I`. -/
theorem inv_mul_similarityMatrix (a : ℝ) :
    similarityMatrixInv a * similarityMatrix a = 1 :=
  mul_eq_one_comm.mp (similarityMatrix_mul_inv a)

/-- Similarity diagonalization `S(a)⁻¹ Ã(a) S(a) = diag(0, 1)`. -/
theorem similarityMatrixInv_mul_dimlessDrift_mul_similarityMatrix (a : ℝ) :
    similarityMatrixInv a * dimlessDrift a * similarityMatrix a =
      Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0 := by
  have h0 : dimlessDrift a * similarityMatrix a =
      Matrix.of fun (i j : Fin 2) ↦ if j = 1 then eigenvecOne a i else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [mul_assoc, h0]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have ha : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [eigenvecOne_def, similarityMatrixInv_def,
    sqrt_two_mul_one_add_sq, sqrt_one_add_sq_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;>
    simp only [h2sq] <;>
    ring

/-- Instantaneous noise covariance matrix `S(a)⁻¹ B̃(b) B̃(b)ᵀ S(a)⁻ᵀ` in the diagonalized
normal-mode frame. -/
noncomputable def rotatedNoiseCov (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  similarityMatrixInv a * dimlessNoise b * (dimlessNoise b)ᵀ * (similarityMatrixInv a)ᵀ

theorem rotatedNoiseCov_def (a b : ℝ) :
    rotatedNoiseCov a b =
      similarityMatrixInv a * dimlessNoise b * (dimlessNoise b)ᵀ * (similarityMatrixInv a)ᵀ := rfl

/-- Explicit entrywise formula for the rotated noise covariance `S(a)⁻¹ B̃(b) B̃(b)ᵀ S(a)⁻ᵀ`. -/
theorem rotatedNoiseCov_eq (a b : ℝ) :
    rotatedNoiseCov a b =
      (1 / 4 : ℝ) •
        Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => (1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b
          | 0, 1 => Real.sqrt (1 + a ^ 2) * (a - 2 * b + a * b ^ 2)
          | 1, 0 => Real.sqrt (1 + a ^ 2) * (a - 2 * b + a * b ^ 2)
          | 1, 1 => (1 + a ^ 2) * (1 + b ^ 2) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hasq : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  simp only [rotatedNoiseCov_def, similarityMatrixInv_def, sqrt_one_add_sq_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;>
    simp only [h2sq, hasq] <;>
    ring

@[simp]
theorem rotatedNoiseCov_apply_zero_zero (a b : ℝ) :
    rotatedNoiseCov a b 0 0 = ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 4 := by
  simp [rotatedNoiseCov_eq, div_eq_inv_mul]

@[simp]
theorem rotatedNoiseCov_apply_zero_one (a b : ℝ) :
    rotatedNoiseCov a b 0 1 = Real.sqrt (1 + a ^ 2) * (a - 2 * b + a * b ^ 2) / 4 := by
  simp [rotatedNoiseCov_eq, div_eq_inv_mul]

@[simp]
theorem rotatedNoiseCov_apply_one_zero (a b : ℝ) :
    rotatedNoiseCov a b 1 0 = Real.sqrt (1 + a ^ 2) * (a - 2 * b + a * b ^ 2) / 4 := by
  simp [rotatedNoiseCov_eq, div_eq_inv_mul]

@[simp]
theorem rotatedNoiseCov_apply_one_one (a b : ℝ) :
    rotatedNoiseCov a b 1 1 = (1 + a ^ 2) * (1 + b ^ 2) / 4 := by
  simp [rotatedNoiseCov_eq, div_eq_inv_mul]

/-! ### Matrix exponential and homogeneous evolution -/

/-- Closed-form matrix exponential `exp(t Ã(a)) = I + (eᵗ - 1) Ã(a)` resulting from idempotence
`Ã(a)² = Ã(a)`. -/
theorem exp_smul_dimlessDrift (a t : ℝ) :
    NormedSpace.exp (t • dimlessDrift a) = 1 + (Real.exp t - 1) • dimlessDrift a := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := dimlessDrift a
  have hpow : ∀ n : ℕ, (t • P) ^ (n + 1) = t ^ (n + 1) • P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, dimlessDrift_sq, ← pow_succ]
  have hsum_real : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * t ^ n) := by
    simpa only [smul_eq_mul] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) t)
  have htail_real :
      HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ * t ^ (n + 1)) (Real.exp t - 1) := by
    have h1 := ((summable_nat_add_iff 1).mpr hsum_real).hasSum
    have h2 := h1.zero_add (f := fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * t ^ n)
    have hexp : Real.exp t = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * t ^ n := by
      rw [congr_fun Real.exp_eq_exp_ℝ t, congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) t]
      simp only [smul_eq_mul]
    have h0 : ((0 : ℕ).factorial : ℝ)⁻¹ * t ^ 0 = 1 := by simp
    have htsum := h2.tsum_eq
    rw [h0, ← hexp] at htsum
    convert h1 using 1
    linarith
  have htail_mat :
      HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ • (t • P) ^ (n + 1))
        ((Real.exp t - 1) • P) := by
    have hsmul := htail_real.smul_const P
    refine hsmul.congr_fun fun n ↦ ?_
    rw [hpow n, smul_smul]
  have hfull_mat := htail_mat.zero_add (f := fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • P) ^ n)
  have h0_mat : ((0 : ℕ).factorial : ℝ)⁻¹ • (t • P) ^ 0 = 1 := by simp
  rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (t • P), hfull_mat.tsum_eq, h0_mat]

/-- Propagator matrix `exp(-t Ã(a)) = I + (e⁻ᵗ - 1) Ã(a)` for backward-exponential time
evolution. -/
theorem exp_neg_smul_dimlessDrift (a t : ℝ) :
    NormedSpace.exp ((-t) • dimlessDrift a) = 1 + (Real.exp (-t) - 1) • dimlessDrift a :=
  exp_smul_dimlessDrift a (-t)

/-- The trajectory `t ↦ exp(-(t - t₀) Ã(a)) x₀` solves the homogeneous deterministic linear ODE
`dx/dt = -Ã(a) x`. -/
theorem hasDerivAt_exp_neg_smul_dimlessDrift_mulVec
    (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ NormedSpace.exp ((-(s - t₀)) • dimlessDrift a) *ᵥ x₀)
      (-(dimlessDrift a *ᵥ (NormedSpace.exp ((-(t - t₀)) • dimlessDrift a) *ᵥ x₀))) t := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := dimlessDrift a
  have hfn :
      (fun s ↦ NormedSpace.exp ((-(s - t₀)) • P) *ᵥ x₀) =
        fun s ↦ x₀ + (Real.exp (-(s - t₀)) - 1) • (P *ᵥ x₀) := by
    ext s
    rw [exp_neg_smul_dimlessDrift, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [hfn]
  have harg : HasDerivAt (fun s : ℝ ↦ -(s - t₀)) (-1 : ℝ) t := by
    convert ((hasDerivAt_id t).sub_const t₀).neg using 1
    ext s
    simp
  have hcoeff : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - t₀)) - 1) (-Real.exp (-(t - t₀))) t := by
    have hcomp := (Real.hasDerivAt_exp (-(t - t₀))).comp t harg
    simpa only [Function.comp_def, mul_neg_one] using hcomp.sub_const 1
  have hderiv :
      HasDerivAt (fun s : ℝ ↦ x₀ + (Real.exp (-(s - t₀)) - 1) • (P *ᵥ x₀))
        ((-Real.exp (-(t - t₀))) • (P *ᵥ x₀)) t := by
    simpa only [zero_add] using (hcoeff.smul_const (P *ᵥ x₀)).const_add x₀
  convert hderiv using 1
  rw [exp_neg_smul_dimlessDrift, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  change -((P *ᵥ x₀) + (Real.exp (-(t - t₀)) - 1) • ((P * P) *ᵥ x₀)) =
    (-Real.exp (-(t - t₀))) • (P *ᵥ x₀)
  rw [dimlessDrift_sq]
  ext i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Papers.arxiv_2201_04642
