module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Alemanno, "Residual subspace
   evolution strategies for nonlinear inverse problems", arXiv:2512.10325 (v1),
   https://arxiv.org/abs/2512.10325v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Core Definitions and Tikhonov Subspace Solve for RSES

This module formalizes the core definitions, ridge-regularized least-squares subproblem, and
iterative state update of Residual Subspace Evolution Strategies (RSES) for nonlinear inverse
problems `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`.

## Main declarations

- `Papers.arxiv_2512_10325.residualEnergy`: quadratic residual energy
  `φ(x) = (1 / 2) * ‖F x‖ ^ 2`.
- `Papers.arxiv_2512_10325.probeSubspace`, `Papers.arxiv_2512_10325.residualDiffMatrix`,
  `Papers.arxiv_2512_10325.probeSurrogate`: probe span, measured residual-difference matrix
  `B = [F(x + p₁) - F(x), ..., F(x + pₖ) - F(x)]`, and linearized residual surrogate
  `F(x) + B w`.
- `Papers.arxiv_2512_10325.ridgeObjective`, `Papers.arxiv_2512_10325.ridgeWeights`:
  Tikhonov-regularized subspace objective `Ψ(w) = (1 / 2) * ‖r + B w‖ ^ 2 + (lam / 2) * ‖w‖ ^ 2`
  and closed-form minimizer `w* = -(Bᵀ B + lam I)⁻¹ Bᵀ r`.
- `Papers.arxiv_2512_10325.ridgeGram_posDef`, `Papers.arxiv_2512_10325.ridgeWeights_normal_eq`,
  `Papers.arxiv_2512_10325.ridgeWeights_isLeast`,
  `Papers.arxiv_2512_10325.ridgeWeights_eq_iff`: positive definiteness of the ridge Gram
  matrix, normal equations, and unique global optimality of `ridgeWeights`.
- `Papers.arxiv_2512_10325.ridgeSchedule`, `Papers.arxiv_2512_10325.rsesStep`,
  `Papers.arxiv_2512_10325.rsesIterate`, `Papers.arxiv_2512_10325.rsesBestIterate`:
  residual-dependent damping schedule `lam = max (beta * ‖r‖ ^ 2) eps`, single RSES update,
  and deterministic multi-step rollout with tolerance stopping and best-iterate tracking.

## Source correspondence

- `main.tex`:
  - Eq. (2): `residualEnergy`.
  - Eqs. (3)–(6): `residualDiffMatrix`, `probeSurrogate`.
  - Eqs. (7)–(9):
    `ridgeObjective`, `ridgeGram_posDef`, `ridgeWeights_normal_eq`, `ridgeWeights_isLeast`,
    `ridgeWeights_eq_iff`.
  - Algorithm 1 and Eq. (10):
    `ridgeSchedule`, `rsesStep`, `rsesIterate`, `rsesBestIterate`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_10325

/-! ### Residual energy and probe subspace -/

section EnergyAndProbes

variable {n m k : ℕ}

/-- The quadratic residual energy `φ(x) = (1 / 2) * ‖F x‖ ^ 2` of a forward map
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def residualEnergy (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖F x‖ ^ 2

/-- Definitional formula for `residualEnergy`. -/
theorem residualEnergy_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    residualEnergy F x = (1 / 2 : ℝ) * ‖F x‖ ^ 2 := rfl

/-- The residual energy is always nonnegative. -/
@[simp]
theorem residualEnergy_nonneg (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ residualEnergy F x := by
  rw [residualEnergy_def]
  positivity

/-- The residual energy vanishes if and only if `F x = 0`. -/
@[simp]
theorem residualEnergy_eq_zero_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    residualEnergy F x = 0 ↔ F x = 0 := by
  rw [residualEnergy_def]
  constructor
  · intro h
    have hsq : ‖F x‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    simp [h]

/-- Comparison of residual energies is equivalent to comparison of residual Euclidean norms. -/
theorem residualEnergy_le_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) :
    residualEnergy F x ≤ residualEnergy F y ↔ ‖F x‖ ≤ ‖F y‖ := by
  rw [residualEnergy_def, residualEnergy_def]
  constructor
  · intro h
    have hsq : ‖F x‖ ^ 2 ≤ ‖F y‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · intro h
    have hsq : ‖F x‖ ^ 2 ≤ ‖F y‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    linarith

/-- Strict comparison of residual energies is equivalent to strict comparison of residual norms. -/
theorem residualEnergy_lt_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) :
    residualEnergy F x < residualEnergy F y ↔ ‖F x‖ < ‖F y‖ := by
  rw [residualEnergy_def, residualEnergy_def]
  constructor
  · intro h
    have hsq : ‖F x‖ ^ 2 < ‖F y‖ ^ 2 := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · intro h
    have hsq : ‖F x‖ ^ 2 < ‖F y‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    linarith

/-- The linear span of the columns `p₁, ..., pₖ` of a probe matrix `P : Matrix (Fin n) (Fin k) ℝ`
inside `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def probeSubspace (P : Matrix (Fin n) (Fin k) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin k ↦ WithLp.toLp 2 (P.col j))

/-- Definitional unfolding of `probeSubspace`. -/
theorem probeSubspace_def (P : Matrix (Fin n) (Fin k) ℝ) :
    probeSubspace P = Submodule.span ℝ (Set.range fun j : Fin k ↦ WithLp.toLp 2 (P.col j)) := rfl

/-- Each column `p_j` of `P` belongs to `probeSubspace P`. -/
theorem col_mem_probeSubspace (P : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    WithLp.toLp 2 (P.col j) ∈ probeSubspace P :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Every linear combination `P.toEuclideanLin w` lies in `probeSubspace P`. -/
theorem toEuclideanLin_mem_probeSubspace (P : Matrix (Fin n) (Fin k) ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    P.toEuclideanLin w ∈ probeSubspace P := by
  have hcol : P.toEuclideanLin w = ∑ j : Fin k, w j • WithLp.toLp 2 (P.col j) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hcol]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (col_mem_probeSubspace P j)

/-- The residual-difference matrix `B ∈ ℝ^{m × k}` whose `j`-th column is
`F(x + p_j) - F(x)`, where `p_j` is the `j`-th column of `P`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def residualDiffMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (F (x + WithLp.toLp 2 (P.col j)) - F x) i

/-- Entrywise formula for `residualDiffMatrix`. -/
@[simp]
theorem residualDiffMatrix_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    residualDiffMatrix F x P i j = (F (x + WithLp.toLp 2 (P.col j)) - F x) i := rfl

/-- The `j`-th column of `residualDiffMatrix F x P` equals `F(x + p_j) - F(x)`. -/
theorem residualDiffMatrix_col (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    WithLp.toLp 2 ((residualDiffMatrix F x P).col j) =
      F (x + WithLp.toLp 2 (P.col j)) - F x := by
  ext i
  rfl

/-- The affine residual surrogate `F(x) + B w` on weight vector `w : EuclideanSpace ℝ (Fin k)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def probeSurrogate (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) :=
  F x + (residualDiffMatrix F x P).toEuclideanLin w

/-- Definitional formula for `probeSurrogate`. -/
theorem probeSurrogate_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    probeSurrogate F x P w = F x + (residualDiffMatrix F x P).toEuclideanLin w := rfl

/-- Evaluating `probeSurrogate` at `w = 0` recovers `F x`. -/
@[simp]
theorem probeSurrogate_zero (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) :
    probeSurrogate F x P 0 = F x := by
  simp [probeSurrogate_def]

end EnergyAndProbes

/-! ### Tikhonov-regularized subspace objective and normal equations -/

section RidgeSubproblem

variable {m k : ℕ}

/-- The ridge-regularized minimal-residual objective
`Ψ(w) = (1 / 2) * ‖r + B w‖ ^ 2 + (lam / 2) * ‖w‖ ^ 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ridgeObjective (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * ‖r + B.toEuclideanLin w‖ ^ 2 + (lam / 2 : ℝ) * ‖w‖ ^ 2

/-- Definitional formula for `ridgeObjective`. -/
theorem ridgeObjective_def (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ridgeObjective r B lam w =
      (1 / 2 : ℝ) * ‖r + B.toEuclideanLin w‖ ^ 2 + (lam / 2 : ℝ) * ‖w‖ ^ 2 := rfl

/-- Relation between `ridgeObjective` and `Matrix.tikhonovObjective`:
`ridgeObjective r B lam w = (1 / 2) * B.tikhonovObjective (-r) lam w`. -/
theorem ridgeObjective_eq_half_tikhonovObjective (r : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin k) ℝ) (lam : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ridgeObjective r B lam w = (1 / 2 : ℝ) * B.tikhonovObjective (-r) lam w := by
  rw [ridgeObjective_def, Matrix.tikhonovObjective_def, sub_neg_eq_add, add_comm r]
  ring

/-- Evaluating `ridgeObjective` at `w = 0` yields `(1 / 2) * ‖r‖ ^ 2`. -/
@[simp]
theorem ridgeObjective_zero (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    (lam : ℝ) :
    ridgeObjective r B lam 0 = (1 / 2 : ℝ) * ‖r‖ ^ 2 := by
  simp [ridgeObjective_def]

/-- The ridge-regularized recombination weight vector
`w* = -(Bᵀ B + lam I)⁻¹ Bᵀ r = (B.tikhonovMatrix lam).toEuclideanLin (-r)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ridgeWeights (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    (lam : ℝ) : EuclideanSpace ℝ (Fin k) :=
  (B.tikhonovMatrix lam).toEuclideanLin (-r)

/-- Definitional formula for `ridgeWeights`. -/
theorem ridgeWeights_def (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    (lam : ℝ) :
    ridgeWeights r B lam = (B.tikhonovMatrix lam).toEuclideanLin (-r) := rfl

/-- Explicit matrix formula
`ridgeWeights r B lam = -((Bᵀ * B + lam • 1)⁻¹ * Bᵀ).toEuclideanLin r`. -/
theorem ridgeWeights_eq_neg_mul (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    (lam : ℝ) :
    ridgeWeights r B lam =
      -(((Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ * Bᵀ).toEuclideanLin r) := by
  rw [ridgeWeights_def, Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq, map_neg]

/-- For `0 < lam`, the regularized Gram matrix `Bᵀ * B + lam • 1` is symmetric positive definite. -/
theorem ridgeGram_posDef (B : Matrix (Fin m) (Fin k) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  have h := Matrix.posDef_conjTranspose_mul_self_add_smul_one B hlam
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using h

/-- For `0 < lam`, the regularized Gram matrix `Bᵀ * B + lam • 1` is nonsingular (`IsUnit`). -/
theorem ridgeGram_isUnit (B : Matrix (Fin m) (Fin k) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
  (ridgeGram_posDef B hlam).isUnit

/-- **Normal equations (`eq:ridge_solution`).** For `0 < lam`, `w* = ridgeWeights r B lam` satisfies
`(Bᵀ * B + lam • 1).toEuclideanLin w* = -(Bᵀ.toEuclideanLin r)`. -/
theorem ridgeWeights_normal_eq (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin (ridgeWeights r B lam) =
      -(Bᵀ.toEuclideanLin r) := by
  have hstat := Matrix.tikhonovMatrix_stationary_eq B (-r) hlam
  dsimp only at hstat
  rw [← ridgeWeights_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq, sub_neg_eq_add, map_add] at hstat
  have hlin : (Bᵀ * B + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin
      (ridgeWeights r B lam) =
      Bᵀ.toEuclideanLin (B.toEuclideanLin (ridgeWeights r B lam)) +
        lam • ridgeWeights r B lam := by
    rw [Matrix.toEuclideanLin, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rw [hlin]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← hstat]
  abel

/-- **Exact quadratic excess identity for `ridgeObjective`.** For `0 < lam`, setting
`w* := ridgeWeights r B lam`, every `w : EuclideanSpace ℝ (Fin k)` satisfies
`ridgeObjective r B lam w - ridgeObjective r B lam w* =
  (1 / 2) * ‖B.toEuclideanLin (w - w*)‖ ^ 2 + (lam / 2) * ‖w - w*‖ ^ 2`. -/
theorem ridgeObjective_sub_ridgeWeights (r : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin k) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin k)) :
    ridgeObjective r B lam w - ridgeObjective r B lam (ridgeWeights r B lam) =
      (1 / 2 : ℝ) * ‖B.toEuclideanLin (w - ridgeWeights r B lam)‖ ^ 2 +
        (lam / 2 : ℝ) * ‖w - ridgeWeights r B lam‖ ^ 2 := by
  rw [ridgeObjective_eq_half_tikhonovObjective, ridgeObjective_eq_half_tikhonovObjective,
    ridgeWeights_def]
  have hdiff := Matrix.tikhonovObjective_sub_tikhonovMatrix B (-r) hlam w
  dsimp only at hdiff
  linarith

/-- **Global optimality (`eq:ridge_problem`).** For `0 < lam`, `ridgeWeights r B lam` minimizes
`ridgeObjective r B lam` over all `w : EuclideanSpace ℝ (Fin k)`. -/
theorem ridgeWeights_isLeast (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (ridgeObjective r B lam))
      (ridgeObjective r B lam (ridgeWeights r B lam)) := by
  refine ⟨⟨ridgeWeights r B lam, rfl⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hid := ridgeObjective_sub_ridgeWeights r B hlam w
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖B.toEuclideanLin (w - ridgeWeights r B lam)‖ ^ 2 +
      (lam / 2 : ℝ) * ‖w - ridgeWeights r B lam‖ ^ 2 := by positivity
  linarith

/-- **Unique global minimizer of `ridgeObjective`.** For `0 < lam`, `w` attains the minimum value
`ridgeObjective r B lam (ridgeWeights r B lam)` if and only if `w = ridgeWeights r B lam`. -/
theorem ridgeWeights_eq_iff (r : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (w : EuclideanSpace ℝ (Fin k)) :
    ridgeObjective r B lam w = ridgeObjective r B lam (ridgeWeights r B lam) ↔
      w = ridgeWeights r B lam := by
  rw [ridgeObjective_eq_half_tikhonovObjective, ridgeObjective_eq_half_tikhonovObjective,
    ridgeWeights_def]
  constructor
  · intro heq
    exact (Matrix.tikhonovObjective_eq_iff B (-r) hlam w).mp (by linarith)
  · intro h
    rw [h]

end RidgeSubproblem

/-! ### Residual-dependent ridge schedule and deterministic RSES rollout -/

section RSESAlgorithm

variable {n m k : ℕ}

/-- The residual-dependent ridge regularisation schedule
`λ(r) = max(β ‖r‖₂², ε)` (Eq. 10 / Algorithm 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def ridgeSchedule (beta eps : ℝ) (r : EuclideanSpace ℝ (Fin m)) : ℝ :=
  max (beta * ‖r‖ ^ 2) eps

/-- Definitional formula for `ridgeSchedule`. -/
theorem ridgeSchedule_def (beta eps : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    ridgeSchedule beta eps r = max (beta * ‖r‖ ^ 2) eps := rfl

/-- `beta * ‖r‖ ^ 2 ≤ ridgeSchedule beta eps r`. -/
theorem mul_norm_sq_le_ridgeSchedule (beta eps : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    beta * ‖r‖ ^ 2 ≤ ridgeSchedule beta eps r :=
  le_max_left _ _

/-- `eps ≤ ridgeSchedule beta eps r`. -/
theorem le_ridgeSchedule (beta eps : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    eps ≤ ridgeSchedule beta eps r :=
  le_max_right _ _

/-- When `0 < eps`, `ridgeSchedule beta eps r` is strictly positive. -/
theorem ridgeSchedule_pos (beta : ℝ) {eps : ℝ} (heps : 0 < eps)
    (r : EuclideanSpace ℝ (Fin m)) :
    0 < ridgeSchedule beta eps r :=
  lt_of_lt_of_le heps (le_ridgeSchedule beta eps r)

/-- One deterministic RSES state update `x ↦ x + P w*`, where `B = residualDiffMatrix F x P`,
`lam = ridgeSchedule beta eps (F x)`, and `w* = ridgeWeights (F x) B lam`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rsesStep (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let r := F x
  let B := residualDiffMatrix F x P
  let lam := ridgeSchedule beta eps r
  x + P.toEuclideanLin (ridgeWeights r B lam)

/-- Definitional unfolding of `rsesStep`. -/
theorem rsesStep_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) :
    rsesStep F beta eps x P =
      x + P.toEuclideanLin
        (ridgeWeights (F x) (residualDiffMatrix F x P) (ridgeSchedule beta eps (F x))) := rfl

/-- Every RSES step displacement `rsesStep F beta eps x P - x` lies in `probeSubspace P`. -/
theorem rsesStep_sub_mem_probeSubspace (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) :
    rsesStep F beta eps x P - x ∈ probeSubspace P := by
  rw [rsesStep_def, add_sub_cancel_left]
  exact toEuclideanLin_mem_probeSubspace P _

/-- Multi-step RSES rollout (Algorithm 1) driven by a sequence of probe matrices
`P : ℕ → Matrix (Fin n) (Fin k) ℝ`, halting (freezing the iterate) once `‖F x_t‖ < tol`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rsesIterate (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps tol : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin k) ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 =>
      let x := rsesIterate F beta eps tol x₀ P t
      if ‖F x‖ < tol then x else rsesStep F beta eps x (P t)

/-- Base case `t = 0` of `rsesIterate`. -/
@[simp]
theorem rsesIterate_zero (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps tol : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin k) ℝ) :
    rsesIterate F beta eps tol x₀ P 0 = x₀ := rfl

/-- Recursive step of `rsesIterate`. -/
theorem rsesIterate_succ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps tol : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin k) ℝ) (t : ℕ) :
    rsesIterate F beta eps tol x₀ P (t + 1) =
      let x := rsesIterate F beta eps tol x₀ P t
      if ‖F x‖ < tol then x else rsesStep F beta eps x (P t) := rfl

/-- Once the stopping criterion `‖F (rsesIterate ... t)‖ < tol` is reached, all subsequent
iterates remain frozen at `rsesIterate ... t`. -/
theorem rsesIterate_eq_of_norm_lt (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps tol : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin k) ℝ) {t s : ℕ}
    (htol : ‖F (rsesIterate F beta eps tol x₀ P t)‖ < tol) (hts : t ≤ s) :
    rsesIterate F beta eps tol x₀ P s = rsesIterate F beta eps tol x₀ P t := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [rsesIterate_succ]
    simp [ih, htol]

/-- Best-so-far iterate among `0 ≤ t ≤ T` minimizing `‖F x_t‖` (Algorithm 1, line 11). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rsesBestIterate (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps tol : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin k) ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | T + 1 =>
      let best := rsesBestIterate F beta eps tol x₀ P T
      let curr := rsesIterate F beta eps tol x₀ P (T + 1)
      if ‖F curr‖ ≤ ‖F best‖ then curr else best

/-- Base case `T = 0` of `rsesBestIterate`. -/
@[simp]
theorem rsesBestIterate_zero (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps tol : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin k) ℝ) :
    rsesBestIterate F beta eps tol x₀ P 0 = x₀ := rfl

/-- The best-so-far iterate at horizon `T` has residual norm at most `‖F (rsesIterate ... t)‖`
for every `t ≤ T`. -/
theorem norm_rsesBestIterate_le (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (beta eps tol : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin k) ℝ) (T : ℕ) {t : ℕ} (ht : t ≤ T) :
    ‖F (rsesBestIterate F beta eps tol x₀ P T)‖ ≤
      ‖F (rsesIterate F beta eps tol x₀ P t)‖ := by
  induction T with
  | zero =>
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact le_rfl
  | succ T ih =>
    rw [rsesBestIterate]
    rcases Nat.of_le_succ ht with hle | rfl
    · split_ifs with hcurr
      · exact hcurr.trans (ih hle)
      · exact ih hle
    · split_ifs with hcurr
      · exact le_rfl
      · exact le_of_not_ge hcurr

end RSESAlgorithm

end Papers.arxiv_2512_10325
