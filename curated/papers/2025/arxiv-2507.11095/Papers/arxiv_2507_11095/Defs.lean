module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Stotsky, "Performance Enhancement of the Recursive Least Squares Algorithms with Rank
Two Updates", arXiv:2507.11095 (v1), https://arxiv.org/abs/2507.11095. Original paper
copyright (c) 2025 Alexander Stotsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-!
# Moving-Window Recursive Least Squares with Rank-Two Updates: Core Definitions

Core mathematical definitions and basic structural properties for Alexander Stotsky,
*Performance Enhancement of the Recursive Least Squares Algorithms with Rank Two Updates*
(`arXiv:2507.11095v1`, `Lambda_2_Arxiv1.tex`).

## Main declarations

- **Harmonic regressor and moving-window least-squares problem (`Section 2`)**:
  - `Papers.arxiv_2507_11095.harmonicRegressor`: harmonic regressor vector
    `[cos(q_0 k), sin(q_0 k), ..., cos(q_h k), sin(q_h k)]` over `Fin m × Fin 2`.
  - `Papers.arxiv_2507_11095.perfIndex`: exponentially weighted moving-window quadratic
    performance index `S_k(θ)`.
  - `Papers.arxiv_2507_11095.infoMatrix`, `Papers.arxiv_2507_11095.rhsVec`: moving-window
    information matrix `A_k` and normal-equation right-hand side `b_k`, with symmetry and
    positive semidefiniteness for `0 ≤ λ`.
- **Rank-two and rank-one recursive update operators (`Sections 2–3`)**:
  - `Papers.arxiv_2507_11095.scaledDowndateRegressor`,
    `Papers.arxiv_2507_11095.rankTwoRegMatrix`,
    `Papers.arxiv_2507_11095.rankTwoSignMatrix`,
    `Papers.arxiv_2507_11095.rankTwoRhsUpdate`,
    `Papers.arxiv_2507_11095.augmentedOutput`,
    `Papers.arxiv_2507_11095.capacitanceMatrix`.
  - `Papers.arxiv_2507_11095.rlsr2GainStep`, `Papers.arxiv_2507_11095.rlsr2ParamStep`,
    `Papers.arxiv_2507_11095.rlsr2AugmentedParamStep`.
  - `Papers.arxiv_2507_11095.rlsr1GainStep`, `Papers.arxiv_2507_11095.rlsr1ParamStep`,
    `Papers.arxiv_2507_11095.rlsr2DecomposedGainStep`.
  - `Papers.arxiv_2507_11095.newtonSchulzStep`,
    `Papers.arxiv_2507_11095.richardsonPartialSum`.
- **Error models and Lyapunov function (`Section 4`)**:
  - `Papers.arxiv_2507_11095.invError`, `Papers.arxiv_2507_11095.paramError`,
    `Papers.arxiv_2507_11095.lyapunovFn`.

## Source correspondence

- Section 2 ("Least Squares Estimation in Moving Window with Exponential Forgetting"):
  `harmonicRegressor`, `perfIndex`, `infoMatrix`, `rhsVec`, `scaledDowndateRegressor`,
  `rankTwoRegMatrix`, `rankTwoSignMatrix`, `rankTwoRhsUpdate`, `capacitanceMatrix`,
  `rlsr2GainStep`, `rlsr2ParamStep`, `rlsr1GainStep`, `rlsr1ParamStep`.
- Section 3 ("Parameter Calculation with Desired Accuracy & Simplification of Recursive Matrix
  Inversion Algorithm"): `richardsonPartialSum`, `rlsr2DecomposedGainStep`, `newtonSchulzStep`.
- Section 4 ("Parameter Estimation with RLS Algorithm with Rank Two Updates"): `augmentedOutput`,
  `rlsr2AugmentedParamStep`, `invError`, `paramError`, `lyapunovFn`.
-/

public section

namespace Papers.arxiv_2507_11095

open scoped Matrix

/-! ### Harmonic regressor -/

section HarmonicRegressor

/-- Harmonic regressor vector
`[cos (q 0 * k), sin (q 0 * k), ..., cos (q (m - 1) * k), sin (q (m - 1) * k)]`
indexed on `Fin m × Fin 2` for frequencies `q : Fin m → ℝ` and time index `k : ℤ`. -/
noncomputable def harmonicRegressor {m : ℕ} (q : Fin m → ℝ) (k : ℤ) : Fin m × Fin 2 → ℝ :=
  fun p ↦ if p.2 = 0 then Real.cos (q p.1 * (k : ℝ)) else Real.sin (q p.1 * (k : ℝ))

/-- Definitional formula for `harmonicRegressor`. -/
theorem harmonicRegressor_def {m : ℕ} (q : Fin m → ℝ) (k : ℤ) :
    harmonicRegressor q k =
      fun p ↦ if p.2 = 0 then Real.cos (q p.1 * (k : ℝ)) else Real.sin (q p.1 * (k : ℝ)) :=
  by rfl

/-- Cosine component of `harmonicRegressor`. -/
@[simp, grind =]
theorem harmonicRegressor_apply_zero {m : ℕ} (q : Fin m → ℝ) (k : ℤ) (i : Fin m) :
    harmonicRegressor q k (i, 0) = Real.cos (q i * (k : ℝ)) :=
  by rfl

/-- Sine component of `harmonicRegressor`. -/
@[simp, grind =]
theorem harmonicRegressor_apply_one {m : ℕ} (q : Fin m → ℝ) (k : ℤ) (i : Fin m) :
    harmonicRegressor q k (i, 1) = Real.sin (q i * (k : ℝ)) :=
  by rfl

/-- Squared Euclidean norm of `harmonicRegressor q k` equals `m`. -/
@[simp, grind =]
theorem harmonicRegressor_dotProduct_self {m : ℕ} (q : Fin m → ℝ) (k : ℤ) :
    harmonicRegressor q k ⬝ᵥ harmonicRegressor q k = (m : ℝ) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, harmonicRegressor_apply_zero,
    harmonicRegressor_apply_one]
  have hterm : ∀ i : Fin m,
      Real.cos (q i * (k : ℝ)) * Real.cos (q i * (k : ℝ)) +
        Real.sin (q i * (k : ℝ)) * Real.sin (q i * (k : ℝ)) = 1 := fun i ↦ by
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  simp [hterm]

end HarmonicRegressor

/-! ### Moving-window least-squares objective, information matrix, and normal vector -/

section MovingWindow

variable {n : Type*}

/-- Exponentially weighted moving-window quadratic least-squares performance index
`∑ j ∈ [k - (w - 1), k], λ ^ (k - j) * (y j - φ j ⬝ᵥ θ) ^ 2`. -/
noncomputable def perfIndex [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ)
    (θ : n → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) * (y j - φ j ⬝ᵥ θ) ^ 2

/-- Definitional formula for `perfIndex`. -/
theorem perfIndex_def [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ)
    (θ : n → ℝ) :
    perfIndex φ y w lam k θ =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) * (y j - φ j ⬝ᵥ θ) ^ 2 :=
  by rfl

/-- Moving-window performance index for an empty window `w = 0` vanishes. -/
@[simp, grind =]
theorem perfIndex_zero_window [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (lam : ℝ) (k : ℤ)
    (θ : n → ℝ) :
    perfIndex φ y 0 lam k θ = 0 := by
  simp [perfIndex_def]

/-- Nonnegativity of `perfIndex` when `0 ≤ λ`. -/
theorem perfIndex_nonneg [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℤ) (θ : n → ℝ) :
    0 ≤ perfIndex φ y w lam k θ := by
  rw [perfIndex_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (zpow_nonneg hlam _) (sq_nonneg _)

private lemma sum_window_eq_sum_range {M : Type*} [AddCommMonoid M] (w : ℕ) (k : ℤ)
    (f : ℤ → ℕ → M) :
    ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, f j (k - j).toNat =
      ∑ m ∈ Finset.range w, f (k - (m : ℤ)) m := by
  refine Finset.sum_bij (fun j _ ↦ (k - j).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨k - (m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have harg : k - ((k - j).toNat : ℤ) = j := by rw [Finset.mem_Icc] at hj; omega
    rw [harg]

private lemma sum_window_zpow_eq_sum_range {M : Type*} [AddCommMonoid M] [Module ℝ M] (w : ℕ)
    (lam : ℝ) (k : ℤ) (g : ℤ → M) :
    ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • g j =
      ∑ m ∈ Finset.range w, lam ^ m • g (k - (m : ℤ)) := by
  calc
    ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • g j
        = ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j).toNat • g j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    _ = ∑ m ∈ Finset.range w, lam ^ m • g (k - (m : ℤ)) :=
        sum_window_eq_sum_range w k (fun j m ↦ lam ^ m • g j)

/-- Reindexing `perfIndex` over `m ∈ Finset.range w` with lag `j = k - m`. -/
theorem perfIndex_eq_sum_range [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) (θ : n → ℝ) :
    perfIndex φ y w lam k θ =
      ∑ m ∈ Finset.range w, lam ^ m * (y (k - (m : ℤ)) - φ (k - (m : ℤ)) ⬝ᵥ θ) ^ 2 := by
  rw [perfIndex_def]
  exact sum_window_zpow_eq_sum_range (M := ℝ) w lam k fun j ↦ (y j - φ j ⬝ᵥ θ) ^ 2

/-- Moving-window exponentially weighted information matrix
`A_k = ∑ j ∈ [k - (w - 1), k], λ ^ (k - j) • (φ j * φ jᵀ)`. -/
noncomputable def infoMatrix (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) : Matrix n n ℝ :=
  ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • Matrix.vecMulVec (φ j) (φ j)

/-- Definitional formula for `infoMatrix`. -/
theorem infoMatrix_def (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    infoMatrix φ w lam k =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • Matrix.vecMulVec (φ j) (φ j) :=
  by rfl

/-- Entrywise formula for `infoMatrix`. -/
@[simp, grind =]
theorem infoMatrix_apply (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (r c : n) :
    infoMatrix φ w lam k r c =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) * (φ j r * φ j c) := by
  simp [infoMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- Information matrix for an empty window `w = 0` vanishes. -/
@[simp, grind =]
theorem infoMatrix_zero_window (φ : ℤ → n → ℝ) (lam : ℝ) (k : ℤ) :
    infoMatrix φ 0 lam k = 0 := by
  simp [infoMatrix_def]

/-- Reindexing `infoMatrix` over `m ∈ Finset.range w` with lag `j = k - m`. -/
theorem infoMatrix_eq_sum_range (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    infoMatrix φ w lam k =
      ∑ m ∈ Finset.range w, lam ^ m • Matrix.vecMulVec (φ (k - (m : ℤ))) (φ (k - (m : ℤ))) := by
  rw [infoMatrix_def]
  exact sum_window_zpow_eq_sum_range w lam k fun j ↦ Matrix.vecMulVec (φ j) (φ j)

/-- The moving-window information matrix is symmetric. -/
@[simp, grind =]
theorem infoMatrix_transpose (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    (infoMatrix φ w lam k)ᵀ = infoMatrix φ w lam k := by
  ext r c
  simp only [Matrix.transpose_apply, infoMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The moving-window information matrix is Hermitian (real symmetric). -/
theorem isHermitian_infoMatrix (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    (infoMatrix φ w lam k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact infoMatrix_transpose φ w lam k

/-- When `0 ≤ λ`, the moving-window information matrix is positive semidefinite. -/
theorem posSemidef_infoMatrix [Finite n] (φ : ℤ → n → ℝ) (w : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : ℤ) :
    (infoMatrix φ w lam k).PosSemidef := by
  have := Fintype.ofFinite n
  rw [infoMatrix_def]
  refine Matrix.posSemidef_sum _ fun j _ ↦ ?_
  have hvec : (Matrix.vecMulVec (φ j) (φ j)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (φ j)
  exact hvec.smul (zpow_nonneg hlam _)

/-- Moving-window exponentially weighted normal-equation right-hand side vector
`b_k = ∑ j ∈ [k - (w - 1), k], λ ^ (k - j) • (y j • φ j)`. -/
noncomputable def rhsVec (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) : n → ℝ :=
  ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • (y j • φ j)

/-- Definitional formula for `rhsVec`. -/
theorem rhsVec_def (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    rhsVec φ y w lam k =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • (y j • φ j) :=
  by rfl

/-- Coordinatewise formula for `rhsVec`. -/
@[simp, grind =]
theorem rhsVec_apply (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (r : n) :
    rhsVec φ y w lam k r =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) * (y j * φ j r) := by
  simp [rhsVec_def, Finset.sum_apply, smul_eq_mul]

/-- Moving-window right-hand side for an empty window `w = 0` vanishes. -/
@[simp, grind =]
theorem rhsVec_zero_window (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (lam : ℝ) (k : ℤ) :
    rhsVec φ y 0 lam k = 0 := by
  simp [rhsVec_def]

/-- Reindexing `rhsVec` over `m ∈ Finset.range w` with lag `j = k - m`. -/
theorem rhsVec_eq_sum_range (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    rhsVec φ y w lam k =
      ∑ m ∈ Finset.range w, lam ^ m • (y (k - (m : ℤ)) • φ (k - (m : ℤ))) := by
  rw [rhsVec_def]
  exact sum_window_zpow_eq_sum_range w lam k fun j ↦ y j • φ j

/-- Under exact linear measurements `y j = φ j ⬝ᵥ θ_star` on the window,
`rhsVec φ y w lam k = infoMatrix φ w lam k *ᵥ θ_star`. -/
theorem rhsVec_eq_infoMatrix_mulVec [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ)
    (lam : ℝ) (k : ℤ) (θ_star : n → ℝ)
    (hy : ∀ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, y j = φ j ⬝ᵥ θ_star) :
    rhsVec φ y w lam k = infoMatrix φ w lam k *ᵥ θ_star := by
  ext r
  rw [rhsVec_apply, Matrix.mulVec_apply_eq_sum]
  simp only [infoMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hy j hj, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

end MovingWindow

/-! ### Rank-two update building blocks and recursive step operators -/

section RankTwoOps

variable {n : Type*}

/-- Scaled downdate regressor `φ̃_{k-w} = √(λ ^ w) • φ (k - w)` leaving the window at step `k`. -/
noncomputable def scaledDowndateRegressor (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) : n → ℝ :=
  Real.sqrt (lam ^ w) • φ (k - (w : ℤ))

/-- Definitional formula for `scaledDowndateRegressor`. -/
theorem scaledDowndateRegressor_def (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    scaledDowndateRegressor φ w lam k = Real.sqrt (lam ^ w) • φ (k - (w : ℤ)) :=
  by rfl

/-- Coordinatewise formula for `scaledDowndateRegressor`. -/
@[simp, grind =]
theorem scaledDowndateRegressor_apply (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (i : n) :
    scaledDowndateRegressor φ w lam k i = Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) i :=
  by rfl

/-- Two-column regressor matrix `Q_k = [φ_k, φ̃_{k-w}] : Matrix n (Fin 2) ℝ`. -/
noncomputable def rankTwoRegMatrix (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    Matrix n (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then φ k i else scaledDowndateRegressor φ w lam k i

/-- Definitional formula for `rankTwoRegMatrix`. -/
theorem rankTwoRegMatrix_def (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    rankTwoRegMatrix φ w lam k =
      Matrix.of fun i j ↦ if j = 0 then φ k i else scaledDowndateRegressor φ w lam k i :=
  by rfl

/-- Entrywise formula for column `0` of `rankTwoRegMatrix`. -/
@[simp, grind =]
theorem rankTwoRegMatrix_apply_zero (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (i : n) :
    rankTwoRegMatrix φ w lam k i 0 = φ k i :=
  by rfl

/-- Entrywise formula for column `1` of `rankTwoRegMatrix`. -/
@[simp, grind =]
theorem rankTwoRegMatrix_apply_one (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (i : n) :
    rankTwoRegMatrix φ w lam k i 1 = scaledDowndateRegressor φ w lam k i :=
  by rfl

/-- Column `0` of `rankTwoRegMatrix` is `φ k`. -/
@[simp, grind =]
theorem rankTwoRegMatrix_col_zero (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    (rankTwoRegMatrix φ w lam k).col 0 = φ k :=
  by rfl

/-- Column `1` of `rankTwoRegMatrix` is `scaledDowndateRegressor φ w lam k`. -/
@[simp, grind =]
theorem rankTwoRegMatrix_col_one (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    (rankTwoRegMatrix φ w lam k).col 1 = scaledDowndateRegressor φ w lam k :=
  by rfl

/-- Diagonal signature matrix `D = diag(1, -1) : Matrix (Fin 2) (Fin 2) ℝ` for simultaneous
updating and downdating. -/
def rankTwoSignMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j : Fin 2 ↦ if j = 0 then 1 else -1

/-- Definitional formula for `rankTwoSignMatrix`. -/
theorem rankTwoSignMatrix_def :
    rankTwoSignMatrix = Matrix.diagonal fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else -1 :=
  by rfl

/-- Entrywise formula for `rankTwoSignMatrix`. -/
@[simp, grind =]
theorem rankTwoSignMatrix_apply (i j : Fin 2) :
    rankTwoSignMatrix i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  rw [rankTwoSignMatrix_def, Matrix.diagonal_apply]

/-- `rankTwoSignMatrix` is symmetric (`Dᵀ = D`). -/
@[simp, grind =]
theorem rankTwoSignMatrix_transpose : rankTwoSignMatrixᵀ = rankTwoSignMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rankTwoSignMatrix` is an involution (`D * D = 1`). -/
@[simp, grind =]
theorem rankTwoSignMatrix_mul_self : rankTwoSignMatrix * rankTwoSignMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `rankTwoSignMatrix` is invertible. -/
theorem isUnit_rankTwoSignMatrix : IsUnit rankTwoSignMatrix :=
  isUnit_iff_exists_inv.mpr ⟨rankTwoSignMatrix, rankTwoSignMatrix_mul_self⟩

/-- `rankTwoSignMatrix` equals its own inverse (`D⁻¹ = D`). -/
@[simp, grind =]
theorem inv_rankTwoSignMatrix : rankTwoSignMatrix⁻¹ = rankTwoSignMatrix :=
  Matrix.inv_eq_right_inv rankTwoSignMatrix_mul_self

/-- Rank-two right-hand-side update vector
`d_k = y_k • φ_k - (λ ^ w * y_{k-w}) • φ_{k-w}`. -/
noncomputable def rankTwoRhsUpdate (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    n → ℝ :=
  y k • φ k - (lam ^ w * y (k - (w : ℤ))) • φ (k - (w : ℤ))

/-- Definitional formula for `rankTwoRhsUpdate`. -/
theorem rankTwoRhsUpdate_def (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    rankTwoRhsUpdate φ y w lam k =
      y k • φ k - (lam ^ w * y (k - (w : ℤ))) • φ (k - (w : ℤ)) :=
  by rfl

/-- Coordinatewise formula for `rankTwoRhsUpdate`. -/
@[simp, grind =]
theorem rankTwoRhsUpdate_apply (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (i : n) :
    rankTwoRhsUpdate φ y w lam k i =
      y k * φ k i - lam ^ w * y (k - (w : ℤ)) * φ (k - (w : ℤ)) i := by
  simp [rankTwoRhsUpdate_def, smul_eq_mul, mul_assoc]

/-- Augmented two-component output vector `ỹ_k = [y_k, √(λ ^ w) * y_{k-w}]ᵀ : Fin 2 → ℝ`. -/
noncomputable def augmentedOutput (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then y k else Real.sqrt (lam ^ w) * y (k - (w : ℤ))

/-- Definitional formula for `augmentedOutput`. -/
theorem augmentedOutput_def (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    augmentedOutput y w lam k =
      fun j ↦ if j = 0 then y k else Real.sqrt (lam ^ w) * y (k - (w : ℤ)) :=
  by rfl

/-- Component `0` of `augmentedOutput` is `y k`. -/
@[simp, grind =]
theorem augmentedOutput_zero (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    augmentedOutput y w lam k 0 = y k :=
  by rfl

/-- Component `1` of `augmentedOutput` is `√(λ ^ w) * y (k - w)`. -/
@[simp, grind =]
theorem augmentedOutput_one (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    augmentedOutput y w lam k 1 = Real.sqrt (lam ^ w) * y (k - (w : ℤ)) :=
  by rfl

/-- Under exact linear measurements at `k` and `k - w`, `augmentedOutput y w lam k` equals
`Q_kᵀ *ᵥ θ_star`. -/
theorem augmentedOutput_eq_rankTwoRegMatrix_transpose_mulVec [Fintype n] (φ : ℤ → n → ℝ)
    (y : ℤ → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (θ_star : n → ℝ)
    (hyk : y k = φ k ⬝ᵥ θ_star) (hykw : y (k - (w : ℤ)) = φ (k - (w : ℤ)) ⬝ᵥ θ_star) :
    augmentedOutput y w lam k = (rankTwoRegMatrix φ w lam k)ᵀ *ᵥ θ_star := by
  ext j
  fin_cases j
  · change augmentedOutput y w lam k 0 = ((rankTwoRegMatrix φ w lam k)ᵀ *ᵥ θ_star) 0
    simp [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, hyk, mul_comm]
  · change augmentedOutput y w lam k 1 = ((rankTwoRegMatrix φ w lam k)ᵀ *ᵥ θ_star) 1
    simp only [augmentedOutput_one, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply, hykw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Square `2 × 2` capacitance matrix `S = λ • D + Qᵀ * Γ * Q`. -/
noncomputable def capacitanceMatrix [Fintype n] (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  lam • rankTwoSignMatrix + Qᵀ * Γ * Q

/-- Definitional formula for `capacitanceMatrix`. -/
theorem capacitanceMatrix_def [Fintype n] (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (lam : ℝ) :
    capacitanceMatrix Γ Q lam = lam • rankTwoSignMatrix + Qᵀ * Γ * Q :=
  by rfl

/-- Symmetry of `capacitanceMatrix` when `Γ` is symmetric. -/
theorem isHermitian_capacitanceMatrix [Fintype n] {Γ : Matrix n n ℝ} (hΓ : Γ.IsHermitian)
    (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    (capacitanceMatrix Γ Q lam).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, capacitanceMatrix_def,
    Matrix.transpose_add, Matrix.transpose_smul, rankTwoSignMatrix_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΓt : Γᵀ = Γ := by simpa [Matrix.IsHermitian] using hΓ
  rw [hΓt, Matrix.mul_assoc]

/-- Recursive RLSR2 matrix inverse (gain) update
`Γ_next = λ⁻¹ • (Γ - Γ * Q * S⁻¹ * Qᵀ * Γ)` where `S = capacitanceMatrix Γ Q lam`. -/
noncomputable def rlsr2GainStep [Fintype n] (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) : Matrix n n ℝ :=
  lam⁻¹ • (Γ - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ * Γ)

/-- Definitional formula for `rlsr2GainStep`. -/
theorem rlsr2GainStep_def [Fintype n] (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    rlsr2GainStep Γ Q lam = lam⁻¹ • (Γ - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ * Γ) :=
  by rfl

/-- Symmetry of `rlsr2GainStep` when `Γ` is symmetric. -/
theorem isHermitian_rlsr2GainStep [Fintype n] {Γ : Matrix n n ℝ}
    (hΓ : Γ.IsHermitian) (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    (rlsr2GainStep Γ Q lam).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, rlsr2GainStep_def,
    Matrix.transpose_smul, Matrix.transpose_sub]
  have hΓt : Γᵀ = Γ := by simpa [Matrix.IsHermitian] using hΓ
  have hSt : (capacitanceMatrix Γ Q lam)ᵀ = capacitanceMatrix Γ Q lam := by
    simpa [Matrix.IsHermitian] using isHermitian_capacitanceMatrix hΓ Q lam
  have hSinvt : ((capacitanceMatrix Γ Q lam)⁻¹)ᵀ = (capacitanceMatrix Γ Q lam)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΓt, hSinvt, Matrix.mul_assoc]

/-- Recursive RLSR2 parameter update in rank-two form (Eq. (5)):
`θ_next = (1 - Γ * Q * S⁻¹ * Qᵀ) *ᵥ (θ + λ⁻¹ • (Γ *ᵥ d))`. -/
noncomputable def rlsr2ParamStep [Fintype n] [DecidableEq n] (θ : n → ℝ) (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (d : n → ℝ) (lam : ℝ) : n → ℝ :=
  (1 - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ) *ᵥ (θ + lam⁻¹ • (Γ *ᵥ d))

/-- Definitional formula for `rlsr2ParamStep`. -/
theorem rlsr2ParamStep_def [Fintype n] [DecidableEq n] (θ : n → ℝ) (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (d : n → ℝ) (lam : ℝ) :
    rlsr2ParamStep θ Γ Q d lam =
      (1 - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ) *ᵥ (θ + lam⁻¹ • (Γ *ᵥ d)) :=
  by rfl

/-- Augmented-output recursive RLSR2 parameter update (Eq. (11)):
`θ_next = θ - Γ * Q * S⁻¹ *ᵥ (Qᵀ *ᵥ θ - ỹ)`. -/
noncomputable def rlsr2AugmentedParamStep [Fintype n] (θ : n → ℝ) (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (yTilde : Fin 2 → ℝ) (lam : ℝ) : n → ℝ :=
  θ - (Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹) *ᵥ (Qᵀ *ᵥ θ - yTilde)

/-- Definitional formula for `rlsr2AugmentedParamStep`. -/
theorem rlsr2AugmentedParamStep_def [Fintype n] (θ : n → ℝ) (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (yTilde : Fin 2 → ℝ) (lam : ℝ) :
    rlsr2AugmentedParamStep θ Γ Q yTilde lam =
      θ - (Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹) *ᵥ (Qᵀ *ᵥ θ - yTilde) :=
  by rfl

/-- Classical rank-one RLS gain update (Eq. (6)):
`Γ_next = λ⁻¹ • (Γ - (λ + φ_kᵀ * Γ * φ_k)⁻¹ • ((Γ *ᵥ φ_k) ⊗ (φ_k ᵥ* Γ)))`. -/
noncomputable def rlsr1GainStep [Fintype n] (Γ : Matrix n n ℝ) (φk : n → ℝ) (lam : ℝ) :
    Matrix n n ℝ :=
  lam⁻¹ • (Γ - (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) (φk ᵥ* Γ))

/-- Definitional formula for `rlsr1GainStep`. -/
theorem rlsr1GainStep_def [Fintype n] (Γ : Matrix n n ℝ) (φk : n → ℝ) (lam : ℝ) :
    rlsr1GainStep Γ φk lam =
      lam⁻¹ • (Γ - (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) (φk ᵥ* Γ)) :=
  by rfl

/-- Classical rank-one RLS parameter update (repaired Eq. (7)):
`θ_next = θ + (λ + φ_kᵀ * Γ * φ_k)⁻¹ • ((y_k - φ_k ⬝ᵥ θ) • (Γ *ᵥ φ_k))`. -/
noncomputable def rlsr1ParamStep [Fintype n] (θ : n → ℝ) (Γ : Matrix n n ℝ) (φk : n → ℝ)
    (yk lam : ℝ) : n → ℝ :=
  θ + (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • ((yk - φk ⬝ᵥ θ) • (Γ *ᵥ φk))

/-- Definitional formula for `rlsr1ParamStep`. -/
theorem rlsr1ParamStep_def [Fintype n] (θ : n → ℝ) (Γ : Matrix n n ℝ) (φk : n → ℝ)
    (yk lam : ℝ) :
    rlsr1ParamStep θ Γ φk yk lam =
      θ + (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • ((yk - φk ⬝ᵥ θ) • (Γ *ᵥ φk)) :=
  by rfl

/-- Decomposed parallel rank-two inverse approximation obtained by dropping off-diagonal entries of
the capacitance matrix (Eq. (9), with the downdate quadratic form `φ̃ᵀ * Γ * φ̃`):
`λ⁻¹ • (Γ - updating - downdating)`. -/
noncomputable def rlsr2DecomposedGainStep [Fintype n] (Γ : Matrix n n ℝ) (φk φtilde : n → ℝ)
    (lam : ℝ) : Matrix n n ℝ :=
  lam⁻¹ •
    (Γ - (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) (φk ᵥ* Γ) -
      (-lam + φtilde ⬝ᵥ (Γ *ᵥ φtilde))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φtilde) (φtilde ᵥ* Γ))

/-- Definitional formula for `rlsr2DecomposedGainStep`. -/
theorem rlsr2DecomposedGainStep_def [Fintype n] (Γ : Matrix n n ℝ) (φk φtilde : n → ℝ)
    (lam : ℝ) :
    rlsr2DecomposedGainStep Γ φk φtilde lam =
      lam⁻¹ •
        (Γ - (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) (φk ᵥ* Γ) -
          (-lam + φtilde ⬝ᵥ (Γ *ᵥ φtilde))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φtilde) (φtilde ᵥ* Γ)) :=
  by rfl

/-- One-step Newton–Schulz inverse correction `Γ_corr = Γ + (1 - Γ * A) * Γ`. -/
noncomputable def newtonSchulzStep [Fintype n] [DecidableEq n] (Γ A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Γ + (1 - Γ * A) * Γ

/-- Definitional formula for `newtonSchulzStep`. -/
theorem newtonSchulzStep_def [Fintype n] [DecidableEq n] (Γ A : Matrix n n ℝ) :
    newtonSchulzStep Γ A = Γ + (1 - Γ * A) * Γ :=
  by rfl

/-- Nonrecursive Richardson power-series parameter refinement (Eq. (8)):
`θ_0 - (∑ j ∈ range (i_star + 1), (1 - G_0 * A)^j) *ᵥ (G_0 *ᵥ (A *ᵥ θ_0 - b))`. -/
noncomputable def richardsonPartialSum [Fintype n] [DecidableEq n] (G₀ A : Matrix n n ℝ)
    (b θ₀ : n → ℝ) (i_star : ℕ) : n → ℝ :=
  θ₀ - (∑ j ∈ Finset.range (i_star + 1), (1 - G₀ * A) ^ j) *ᵥ (G₀ *ᵥ (A *ᵥ θ₀ - b))

/-- Definitional formula for `richardsonPartialSum`. -/
theorem richardsonPartialSum_def [Fintype n] [DecidableEq n] (G₀ A : Matrix n n ℝ)
    (b θ₀ : n → ℝ) (i_star : ℕ) :
    richardsonPartialSum G₀ A b θ₀ i_star =
      θ₀ - (∑ j ∈ Finset.range (i_star + 1), (1 - G₀ * A) ^ j) *ᵥ (G₀ *ᵥ (A *ᵥ θ₀ - b)) :=
  by rfl

end RankTwoOps

/-! ### Error models and Lyapunov function (Section 4) -/

section ErrorModels

variable {n : Type*}

/-- Matrix inversion error `E = 1 - Γ * A`. -/
noncomputable def invError [Fintype n] [DecidableEq n] (Γ A : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - Γ * A

/-- Definitional formula for `invError`. -/
theorem invError_def [Fintype n] [DecidableEq n] (Γ A : Matrix n n ℝ) :
    invError Γ A = 1 - Γ * A :=
  by rfl

/-- Exact inverse has zero inversion error (`invError A⁻¹ A = 0` when `IsUnit A`). -/
@[simp, grind =]
theorem invError_inv_self [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    invError A⁻¹ A = 0 := by
  rw [invError_def, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), sub_self]

/-- Parameter estimation error `θ̃ = θ - θ_star`. -/
noncomputable def paramError (θ θ_star : n → ℝ) : n → ℝ :=
  θ - θ_star

/-- Definitional formula for `paramError`. -/
theorem paramError_def (θ θ_star : n → ℝ) :
    paramError θ θ_star = θ - θ_star :=
  by rfl

/-- Parameter error vanishes when `θ = θ_star`. -/
@[simp, grind =]
theorem paramError_self (θ : n → ℝ) : paramError θ θ = 0 :=
  sub_self θ

/-- Parameter error vanishes iff `θ = θ_star`. -/
@[simp, grind =]
theorem paramError_eq_zero_iff {θ θ_star : n → ℝ} :
    paramError θ θ_star = 0 ↔ θ = θ_star :=
  sub_eq_zero

/-- Quadratic Lyapunov function `V(A, θ̃) = θ̃ ⬝ᵥ (A *ᵥ θ̃)`. -/
noncomputable def lyapunovFn [Fintype n] (A : Matrix n n ℝ) (θ_err : n → ℝ) : ℝ :=
  θ_err ⬝ᵥ (A *ᵥ θ_err)

/-- Definitional formula for `lyapunovFn`. -/
theorem lyapunovFn_def [Fintype n] (A : Matrix n n ℝ) (θ_err : n → ℝ) :
    lyapunovFn A θ_err = θ_err ⬝ᵥ (A *ᵥ θ_err) :=
  by rfl

/-- Lyapunov function at zero parameter error vanishes. -/
@[simp, grind =]
theorem lyapunovFn_zero_right [Fintype n] (A : Matrix n n ℝ) :
    lyapunovFn A 0 = 0 := by
  simp [lyapunovFn_def]

/-- Nonnegativity of `lyapunovFn` for positive semidefinite `A`. -/
theorem lyapunovFn_nonneg [Fintype n] {A : Matrix n n ℝ} (hA : A.PosSemidef) (θ_err : n → ℝ) :
    0 ≤ lyapunovFn A θ_err := by
  simpa [lyapunovFn_def] using hA.dotProduct_mulVec_nonneg θ_err

end ErrorModels

end Papers.arxiv_2507_11095
