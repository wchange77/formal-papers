module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Prabhat, Raktim Bhattacharya, "A
   Convex Optimization Framework for Computing Robustness Margins of Kalman Filters",
   arXiv:2403.02996 (v1), https://arxiv.org/abs/2403.02996v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Foundational Matrix Operators, Robustness Cost Functions, and Inverse-Bound LMI

Shared foundational definitions and theorems for Himanshu Prabhat and Raktim Bhattacharya,
*A Convex Optimization Framework for Computing Robustness Margins of Kalman Filters*
(`arXiv:2403.02996v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Symmetric matrix sum and diagonal precision recovery**: `symPart M = M + Mᵀ` and
   `covFromPrecision η = (Matrix.diagonal η)⁻¹` (`Q⁻¹ = diag(η)`, `R⁻¹ = diag(ζ)`).
2. **Robustness margin cost functions and convexity**: `robustnessCost` (`‖η‖₂ + γ ‖ζ‖_λ`) and
   `weightedRobustnessCost` (`‖W_q η‖₂ + γ ‖W_r ζ‖_λ`), explicit `λ = 1` and `λ = 2`
   evaluations, nonnegativity, and convexity for `γ ≥ 0` and `λ ≥ 1`.
3. **Shared `2 × 2` inverse-bound LMI**: `invBoundLMIMatrix X Z`, automatic positive definiteness
   of `X` and `Z`, Schur complement characterizations, and trace-budget equivalences.

## Source correspondence

- `macros.tex`: `\sym` (`symPart`), `\diag` (`Matrix.diagonal`),
  `\tr` (`Matrix.trace`).
- `root.tex`:
  - `\elab{thm1}`, `\elab{thm2}`, `\elab{Jcase}`: `covFromPrecision`, `robustnessCost`,
    `weightedRobustnessCost`, `robustnessCost_lam_one`, `robustnessCost_lam_two`,
    `convexOn_univ_robustnessCost`, `convexOn_univ_weightedRobustnessCost`.
  - `\elab{cor1B}` and `\elab{Cor2}`: `invBoundLMIMatrix`,
    `posDef_of_posSemidef_invBoundLMIMatrix`, `posSemidef_invBoundLMIMatrix_iff`,
    `posSemidef_invBoundLMIMatrix_iff_posDef_and`, `trace_inv_le_of_invBoundLMI`,
    `trace_inv_le_iff_exists_invBoundLMI`, `exists_invBoundLMI_iff_posDef_and_trace_inv_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02996

open Matrix Set WithLp
open scoped ENNReal MatrixOrder

/-! ### 1. Symmetric matrix sum and diagonal precision recovery -/

section SymPartAndPrecision

variable {n m : Type*}

/-- The symmetric matrix sum $\mathrm{sym}(M) = M + M^\top$. -/
def symPart (M : Matrix n n ℝ) : Matrix n n ℝ := M + Mᵀ

/-- Definitional unfolding of `symPart M`. -/
theorem symPart_def (M : Matrix n n ℝ) : symPart M = M + Mᵀ := by rfl

/-- Entrywise evaluation of `symPart M`. -/
@[simp, grind =]
theorem symPart_apply (M : Matrix n n ℝ) (i j : n) : symPart M i j = M i j + M j i := by rfl

/-- `symPart M` is always symmetric. -/
theorem isSymm_symPart (M : Matrix n n ℝ) : (symPart M).IsSymm := by
  ext i j; simp [symPart_apply, add_comm]

/-- `symPart M` is always Hermitian over `ℝ`. -/
theorem isHermitian_symPart (M : Matrix n n ℝ) : (symPart M).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_symPart M)

/-- Transposing `symPart M` leaves it unchanged. -/
@[simp]
theorem symPart_transpose (M : Matrix n n ℝ) : (symPart M)ᵀ = symPart M := isSymm_symPart M

/-- `symPart` of the zero matrix is zero. -/
@[simp]
theorem symPart_zero : symPart (0 : Matrix n n ℝ) = 0 := by
  ext i j; simp [symPart_apply]

/-- Additivity of `symPart`. -/
theorem symPart_add (M₁ M₂ : Matrix n n ℝ) : symPart (M₁ + M₂) = symPart M₁ + symPart M₂ := by
  ext i j; simp [symPart_apply]; ring

/-- `symPart` preserves subtraction. -/
theorem symPart_sub (M₁ M₂ : Matrix n n ℝ) : symPart (M₁ - M₂) = symPart M₁ - symPart M₂ := by
  ext i j; simp [symPart_apply]; ring

/-- Scalar homogeneity of `symPart`. -/
theorem symPart_smul (c : ℝ) (M : Matrix n n ℝ) : symPart (c • M) = c • symPart M := by
  ext i j; simp [symPart_apply, mul_add]

/-- `symPart` commutes with negation. -/
@[simp]
theorem symPart_neg (M : Matrix n n ℝ) : symPart (-M) = -symPart M := by
  ext i j; simp [symPart_apply]; ring

section Precision

variable [DecidableEq m]

/-- Noise covariance matrix recovered from a diagonal precision vector $\eta$:
$Q = (\mathrm{diag}(\eta))^{-1} = \mathrm{diag}(\eta^{-1})$. -/
noncomputable def covFromPrecision (η : m → ℝ) : Matrix m m ℝ := diagonal (fun i ↦ (η i)⁻¹)

/-- Definitional unfolding of `covFromPrecision η`. -/
theorem covFromPrecision_def (η : m → ℝ) :
    covFromPrecision η = diagonal (fun i ↦ (η i)⁻¹) := by rfl

/-- `covFromPrecision η` equals the diagonal matrix of pointwise reciprocals `i ↦ (η i)⁻¹`. -/
theorem covFromPrecision_eq_diagonal (η : m → ℝ) :
    covFromPrecision η = diagonal (fun i ↦ (η i)⁻¹) := by rfl

/-- Diagonal entry of `covFromPrecision η`. -/
@[simp, grind =]
theorem covFromPrecision_apply_same (η : m → ℝ) (i : m) : covFromPrecision η i i = (η i)⁻¹ := by
  rw [covFromPrecision_def, diagonal_apply_eq]

/-- Off-diagonal entry of `covFromPrecision η`. -/
@[simp, grind =]
theorem covFromPrecision_apply_ne (η : m → ℝ) {i j : m} (h : i ≠ j) :
    covFromPrecision η i j = 0 := by
  rw [covFromPrecision_def, diagonal_apply_ne _ h]

/-- For a constant precision vector, `covFromPrecision` is a scalar multiple of the identity. -/
theorem covFromPrecision_const (c : ℝ) :
    covFromPrecision (fun _ : m ↦ c) = c⁻¹ • (1 : Matrix m m ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `covFromPrecision η` is symmetric for every precision vector $\eta$. -/
theorem isSymm_covFromPrecision (η : m → ℝ) : (covFromPrecision η).IsSymm := by
  rw [covFromPrecision_def]; exact isSymm_diagonal _

/-- If every precision component $\eta_i > 0$, `covFromPrecision η` is positive definite. -/
theorem posDef_covFromPrecision {η : m → ℝ} (hη : ∀ i, 0 < η i) :
    (covFromPrecision η).PosDef := by
  rw [covFromPrecision_def]; exact PosDef.diagonal fun i ↦ inv_pos.mpr (hη i)

/-- If every precision component $\eta_i \ge 0$, `covFromPrecision η` is positive semidefinite. -/
theorem posSemidef_covFromPrecision {η : m → ℝ} (hη : ∀ i, 0 ≤ η i) :
    (covFromPrecision η).PosSemidef := by
  rw [covFromPrecision_def]; exact PosSemidef.diagonal fun i ↦ inv_nonneg.mpr (hη i)

/-- When $\eta > 0$, $\mathrm{diag}(\eta)\,\mathrm{covFromPrecision}(\eta) = I$. -/
theorem diagonal_mul_covFromPrecision [Fintype m] {η : m → ℝ} (hη : ∀ i, 0 < η i) :
    diagonal η * covFromPrecision η = 1 := by
  rw [covFromPrecision_def, diagonal_mul_diagonal]
  have h1 : (fun i ↦ η i * (η i)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (hη i).ne'
  rw [h1, diagonal_one]

/-- When $\eta > 0$, $\mathrm{covFromPrecision}(\eta)\,\mathrm{diag}(\eta) = I$. -/
theorem covFromPrecision_mul_diagonal [Fintype m] {η : m → ℝ} (hη : ∀ i, 0 < η i) :
    covFromPrecision η * diagonal η = 1 := by
  rw [covFromPrecision_def, diagonal_mul_diagonal]
  have h1 : (fun i ↦ (η i)⁻¹ * η i) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ inv_mul_cancel₀ (hη i).ne'
  rw [h1, diagonal_one]

/-- When $\eta > 0$, $(\mathrm{diag}(\eta))^{-1} = \mathrm{covFromPrecision}(\eta)$. -/
theorem inv_diagonal_eq_covFromPrecision [Fintype m] {η : m → ℝ} (hη : ∀ i, 0 < η i) :
    (diagonal η)⁻¹ = covFromPrecision η :=
  inv_eq_right_inv (diagonal_mul_covFromPrecision hη)

/-- When $\eta > 0$, $(\mathrm{covFromPrecision}(\eta))^{-1} = \mathrm{diag}(\eta)$. -/
theorem inv_covFromPrecision [Fintype m] {η : m → ℝ} (hη : ∀ i, 0 < η i) :
    (covFromPrecision η)⁻¹ = diagonal η :=
  inv_eq_right_inv (covFromPrecision_mul_diagonal hη)

/-- Loewner antimonotonicity of recovered noise covariance: if $0 < \eta_1 \le \eta_2$
componentwise, then $\mathrm{covFromPrecision}(\eta_1) - \mathrm{covFromPrecision}(\eta_2)
\succeq 0$. -/
theorem posSemidef_covFromPrecision_sub_of_le {η₁ η₂ : m → ℝ}
    (hη₁ : ∀ i, 0 < η₁ i) (hle : ∀ i, η₁ i ≤ η₂ i) :
    (covFromPrecision η₁ - covFromPrecision η₂).PosSemidef := by
  have hsub : covFromPrecision η₁ - covFromPrecision η₂ =
      diagonal (fun i ↦ (η₁ i)⁻¹ - (η₂ i)⁻¹) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hsub, posSemidef_diagonal_iff]
  exact fun i ↦ sub_nonneg.mpr (inv_anti₀ (hη₁ i) (hle i))

/-- Active-index representation of the quadratic term $L\,\mathrm{covFromPrecision}(\eta)\,L^\top$:
when $\eta \ge 0$ and column $i$ of $L$ vanishes whenever $\eta_i = 0$, every entry equals the sum
strictly over active indices $\{i \mid 0 < \eta_i\}$, independent of the totalized value `0⁻¹`. -/
theorem mul_covFromPrecision_mul_transpose_apply_eq_sum_pos {n : Type*} [Fintype m]
    (L : Matrix n m ℝ) {η : m → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hcol : ∀ i, η i = 0 → ∀ r, L r i = 0) (r s : n) :
    (L * covFromPrecision η * Lᵀ) r s =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < η i), (η i)⁻¹ * L r i * L s i := by
  have h1 : (L * covFromPrecision η * Lᵀ) r s =
      ∑ i : m, (η i)⁻¹ * L r i * L s i := by
    rw [covFromPrecision_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_diagonal, transpose_apply]
    ring
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < η i
  · simp [hi]
  · have hzero : η i = 0 := le_antisymm (not_lt.mp hi) (hη i)
    simp [hi, hcol i hzero r]

end Precision

end SymPartAndPrecision

/-! ### 2. Robustness margin cost functions and convexity -/

section RobustnessCost

variable {m p : Type*} [Fintype m] [Fintype p]

/-- Unweighted robustness margin objective $J(\eta, \zeta) = \|\eta\|_2 + \gamma \|\zeta\|_\lambda$.
-/
noncomputable def robustnessCost (γ lam : ℝ) (η : m → ℝ) (ζ : p → ℝ) : ℝ :=
  ‖toLp 2 η‖ + γ * ‖toLp (ENNReal.ofReal lam) ζ‖

/-- Definitional unfolding of `robustnessCost γ lam η ζ`. -/
theorem robustnessCost_def (γ lam : ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    robustnessCost γ lam η ζ = ‖toLp 2 η‖ + γ * ‖toLp (ENNReal.ofReal lam) ζ‖ := by rfl

/-- Evaluation of `robustnessCost` at $\lambda = 1$:
$J(\eta, \zeta) = \|\eta\|_2 + \gamma \sum_j |\zeta_j|$. -/
theorem robustnessCost_lam_one (γ : ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    robustnessCost γ 1 η ζ = ‖toLp 2 η‖ + γ * ∑ j : p, |ζ j| := by
  rw [robustnessCost_def, ENNReal.ofReal_one,
    PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp

/-- Evaluation of `robustnessCost` at $\lambda = 2$:
$J(\eta, \zeta) = \|\eta\|_2 + \gamma \|\zeta\|_2$. -/
theorem robustnessCost_lam_two (γ : ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    robustnessCost γ 2 η ζ = ‖toLp 2 η‖ + γ * ‖toLp 2 ζ‖ := by
  rw [robustnessCost_def, ENNReal.ofReal_ofNat]

/-- Weighted robustness margin objective
$J_{W_q, W_r}(\eta, \zeta) = \|W_q \eta\|_2 + \gamma \|W_r \zeta\|_\lambda$. -/
noncomputable def weightedRobustnessCost (γ lam : ℝ) (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ)
    (η : m → ℝ) (ζ : p → ℝ) : ℝ :=
  ‖toLp 2 (Wq *ᵥ η)‖ + γ * ‖toLp (ENNReal.ofReal lam) (Wr *ᵥ ζ)‖

/-- Definitional unfolding of `weightedRobustnessCost γ lam Wq Wr η ζ`. -/
theorem weightedRobustnessCost_def (γ lam : ℝ) (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ)
    (η : m → ℝ) (ζ : p → ℝ) :
    weightedRobustnessCost γ lam Wq Wr η ζ =
      ‖toLp 2 (Wq *ᵥ η)‖ + γ * ‖toLp (ENNReal.ofReal lam) (Wr *ᵥ ζ)‖ := by rfl

/-- With identity weight matrices $W_q = I$ and $W_r = I$, `weightedRobustnessCost` reduces to
`robustnessCost`. -/
@[simp]
theorem weightedRobustnessCost_one [DecidableEq m] [DecidableEq p] (γ lam : ℝ)
    (η : m → ℝ) (ζ : p → ℝ) :
    weightedRobustnessCost γ lam 1 1 η ζ = robustnessCost γ lam η ζ := by
  simp [weightedRobustnessCost_def, robustnessCost_def]

/-- For $\gamma \ge 0$ and $\lambda \ge 1$, `robustnessCost γ lam η ζ` is nonnegative. -/
theorem robustnessCost_nonneg {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam)
    (η : m → ℝ) (ζ : p → ℝ) : 0 ≤ robustnessCost γ lam η ζ := by
  have : Fact (1 ≤ ENNReal.ofReal lam) := ⟨ENNReal.one_le_ofReal.mpr hlam⟩
  rw [robustnessCost_def]
  exact add_nonneg (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))

/-- For $\gamma \ge 0$ and $\lambda \ge 1$, `weightedRobustnessCost γ lam Wq Wr η ζ` is nonnegative.
-/
theorem weightedRobustnessCost_nonneg {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam)
    (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    0 ≤ weightedRobustnessCost γ lam Wq Wr η ζ := by
  have : Fact (1 ≤ ENNReal.ofReal lam) := ⟨ENNReal.one_le_ofReal.mpr hlam⟩
  rw [weightedRobustnessCost_def]
  exact add_nonneg (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))

/-- At zero precision vectors $\eta = 0$ and $\zeta = 0$ (for $\lambda \ge 1$), `robustnessCost`
vanishes. -/
theorem robustnessCost_zero {lam : ℝ} (γ : ℝ) (hlam : 1 ≤ lam) :
    robustnessCost γ lam (0 : m → ℝ) (0 : p → ℝ) = 0 := by
  have : Fact (1 ≤ ENNReal.ofReal lam) := ⟨ENNReal.one_le_ofReal.mpr hlam⟩
  simp [robustnessCost_def]

/-- Convexity of the weighted robustness margin objective on `(m → ℝ) × (p → ℝ)` for
$\gamma \ge 0$ and $\lambda \ge 1$. -/
theorem convexOn_univ_weightedRobustnessCost {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam)
    (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ) :
    ConvexOn ℝ univ (fun x : (m → ℝ) × (p → ℝ) ↦ weightedRobustnessCost γ lam Wq Wr x.1 x.2) := by
  have : Fact (1 ≤ ENNReal.ofReal lam) := ⟨ENNReal.one_le_ofReal.mpr hlam⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [weightedRobustnessCost_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    mulVec_add, mulVec_smul, smul_eq_mul]
  have h1 : ‖toLp 2 (a • (Wq *ᵥ x.1) + b • (Wq *ᵥ y.1))‖ ≤
      a * ‖toLp 2 (Wq *ᵥ x.1)‖ + b * ‖toLp 2 (Wq *ᵥ y.1)‖ := by
    calc ‖toLp 2 (a • (Wq *ᵥ x.1) + b • (Wq *ᵥ y.1))‖
        = ‖a • toLp 2 (Wq *ᵥ x.1) + b • toLp 2 (Wq *ᵥ y.1)‖ := rfl
      _ ≤ ‖a • toLp 2 (Wq *ᵥ x.1)‖ + ‖b • toLp 2 (Wq *ᵥ y.1)‖ := norm_add_le _ _
      _ = a * ‖toLp 2 (Wq *ᵥ x.1)‖ + b * ‖toLp 2 (Wq *ᵥ y.1)‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have h2 : ‖toLp (ENNReal.ofReal lam) (a • (Wr *ᵥ x.2) + b • (Wr *ᵥ y.2))‖ ≤
      a * ‖toLp (ENNReal.ofReal lam) (Wr *ᵥ x.2)‖ +
        b * ‖toLp (ENNReal.ofReal lam) (Wr *ᵥ y.2)‖ := by
    calc ‖toLp (ENNReal.ofReal lam) (a • (Wr *ᵥ x.2) + b • (Wr *ᵥ y.2))‖
        = ‖a • toLp (ENNReal.ofReal lam) (Wr *ᵥ x.2) +
            b • toLp (ENNReal.ofReal lam) (Wr *ᵥ y.2)‖ := rfl
      _ ≤ ‖a • toLp (ENNReal.ofReal lam) (Wr *ᵥ x.2)‖ +
            ‖b • toLp (ENNReal.ofReal lam) (Wr *ᵥ y.2)‖ := norm_add_le _ _
      _ = a * ‖toLp (ENNReal.ofReal lam) (Wr *ᵥ x.2)‖ +
            b * ‖toLp (ENNReal.ofReal lam) (Wr *ᵥ y.2)‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  nlinarith

/-- Convexity of the unweighted robustness margin objective on `(m → ℝ) × (p → ℝ)` for
$\gamma \ge 0$ and $\lambda \ge 1$. -/
theorem convexOn_univ_robustnessCost {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam) :
    ConvexOn ℝ univ (fun x : (m → ℝ) × (p → ℝ) ↦ robustnessCost γ lam x.1 x.2) := by
  classical
  simpa only [weightedRobustnessCost_one] using
    convexOn_univ_weightedRobustnessCost hγ hlam (1 : Matrix m m ℝ) (1 : Matrix p p ℝ)

end RobustnessCost

/-! ### 3. Shared 2 × 2 inverse-bound LMI -/

section InvBoundLMI

variable {n : Type*} [DecidableEq n]

/-- The $2 \times 2$ block inverse-bound LMI matrix
$\begin{bmatrix} X & I \\ I & Z \end{bmatrix}$. -/
def invBoundLMIMatrix (X Z : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks X 1 1 Z

/-- Definitional unfolding of `invBoundLMIMatrix X Z`. -/
theorem invBoundLMIMatrix_def (X Z : Matrix n n ℝ) :
    invBoundLMIMatrix X Z = fromBlocks X 1 1 Z := by rfl

/-- Top-left block entry of `invBoundLMIMatrix X Z`. -/
@[simp]
theorem invBoundLMIMatrix_inl_inl (X Z : Matrix n n ℝ) (i j : n) :
    invBoundLMIMatrix X Z (Sum.inl i) (Sum.inl j) = X i j := by rfl

/-- Top-right block entry of `invBoundLMIMatrix X Z`. -/
@[simp]
theorem invBoundLMIMatrix_inl_inr (X Z : Matrix n n ℝ) (i j : n) :
    invBoundLMIMatrix X Z (Sum.inl i) (Sum.inr j) = (1 : Matrix n n ℝ) i j := by rfl

/-- Bottom-left block entry of `invBoundLMIMatrix X Z`. -/
@[simp]
theorem invBoundLMIMatrix_inr_inl (X Z : Matrix n n ℝ) (i j : n) :
    invBoundLMIMatrix X Z (Sum.inr i) (Sum.inl j) = (1 : Matrix n n ℝ) i j := by rfl

/-- Bottom-right block entry of `invBoundLMIMatrix X Z`. -/
@[simp]
theorem invBoundLMIMatrix_inr_inr (X Z : Matrix n n ℝ) (i j : n) :
    invBoundLMIMatrix X Z (Sum.inr i) (Sum.inr j) = Z i j := by rfl

/-- Affine combination identity for `invBoundLMIMatrix` when $a + b = 1$. -/
theorem invBoundLMIMatrix_affine_comb (X₁ X₂ Z₁ Z₂ : Matrix n n ℝ) {a b : ℝ} (hab : a + b = 1) :
    invBoundLMIMatrix (a • X₁ + b • X₂) (a • Z₁ + b • Z₂) =
      a • invBoundLMIMatrix X₁ Z₁ + b • invBoundLMIMatrix X₂ Z₂ := by
  ext (i₁ | i₂) (j₁ | j₂) <;>
    simp only [invBoundLMIMatrix_inl_inl, invBoundLMIMatrix_inl_inr, invBoundLMIMatrix_inr_inl,
      invBoundLMIMatrix_inr_inr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [← add_mul, hab, one_mul]
  · rw [← add_mul, hab, one_mul]

private lemma invBoundLMIMatrix_quad [Fintype n] (X Z : Matrix n n ℝ) (u v : n → ℝ) :
    star (Sum.elim u v) ⬝ᵥ (invBoundLMIMatrix X Z *ᵥ Sum.elim u v) =
      u ⬝ᵥ (X *ᵥ u) + 2 * (u ⬝ᵥ v) + v ⬝ᵥ (Z *ᵥ v) := by
  have hmul : invBoundLMIMatrix X Z *ᵥ Sum.elim u v = Sum.elim (X *ᵥ u + v) (u + Z *ᵥ v) := by
    rw [invBoundLMIMatrix_def, fromBlocks_mulVec]; simp
  rw [hmul, star_trivial, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, dotProduct_comm v u]
  ring

private lemma posDef_snd_of_posSemidef_invBoundLMIMatrix [Finite n] {X Z : Matrix n n ℝ}
    (h : (invBoundLMIMatrix X Z).PosSemidef) : Z.PosDef := by
  have := Fintype.ofFinite n
  have hH : X.IsHermitian ∧ Z.IsHermitian := by
    have hHerm := isHermitian_fromBlocks_iff.mp (invBoundLMIMatrix_def X Z ▸ h.isHermitian)
    exact ⟨hHerm.1, hHerm.2.2.2⟩
  refine PosDef.of_dotProduct_mulVec_pos hH.2 fun v hv ↦ ?_
  have hvv : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) ?_
    intro heq; exact hv (dotProduct_self_eq_zero.mp heq.symm)
  have hXv : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
    have h0 := h.dotProduct_mulVec_nonneg (Sum.elim v 0)
    rw [invBoundLMIMatrix_quad] at h0; simpa using h0
  let t : ℝ := (v ⬝ᵥ v) / (v ⬝ᵥ (X *ᵥ v) + 1)
  have hden : 0 < v ⬝ᵥ (X *ᵥ v) + 1 := by linarith
  have ht_pos : 0 < t := div_pos hvv hden
  have ht_mul : t * (v ⬝ᵥ (X *ᵥ v) + 1) = v ⬝ᵥ v := div_mul_cancel₀ _ hden.ne'
  have hquad := h.dotProduct_mulVec_nonneg (Sum.elim (-t • v) v)
  rw [invBoundLMIMatrix_quad] at hquad
  simp only [neg_smul, mulVec_neg, mulVec_smul, smul_dotProduct, dotProduct_smul, neg_dotProduct,
    dotProduct_neg, smul_eq_mul] at hquad
  rw [star_trivial]; nlinarith

/-- Positive semidefiniteness of $\begin{bmatrix} X & I \\ I & Z \end{bmatrix}$ automatically
implies that both diagonal blocks $X$ and $Z$ are strictly positive definite. -/
theorem posDef_of_posSemidef_invBoundLMIMatrix [Finite n] {X Z : Matrix n n ℝ}
    (h : (invBoundLMIMatrix X Z).PosSemidef) : X.PosDef ∧ Z.PosDef := by
  have := Fintype.ofFinite n
  have hZ : Z.PosDef := posDef_snd_of_posSemidef_invBoundLMIMatrix h
  have hswap : (invBoundLMIMatrix Z X).PosSemidef := by
    have hH : Z.IsHermitian ∧ X.IsHermitian := by
      have hHerm := isHermitian_fromBlocks_iff.mp (invBoundLMIMatrix_def X Z ▸ h.isHermitian)
      exact ⟨hHerm.2.2.2, hHerm.1⟩
    rw [invBoundLMIMatrix_def]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_fromBlocks_iff.mpr ⟨hH.1, by simp, by simp, hH.2⟩) fun x ↦ ?_
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [← invBoundLMIMatrix_def, hx, invBoundLMIMatrix_quad]
    have h0 := h.dotProduct_mulVec_nonneg (Sum.elim (x ∘ Sum.inr) (x ∘ Sum.inl))
    rw [invBoundLMIMatrix_quad, dotProduct_comm (x ∘ Sum.inr) (x ∘ Sum.inl)] at h0
    linarith
  exact ⟨posDef_snd_of_posSemidef_invBoundLMIMatrix hswap, hZ⟩

section InvBoundSchur

variable [Fintype n]

/-- Schur complement characterization of `invBoundLMIMatrix`: for $Z \succ 0$,
$\begin{bmatrix} X & I \\ I & Z \end{bmatrix} \succeq 0 \iff X - Z^{-1} \succeq 0$. -/
theorem posSemidef_invBoundLMIMatrix_iff (X : Matrix n n ℝ) {Z : Matrix n n ℝ} (hZ : Z.PosDef) :
    (invBoundLMIMatrix X Z).PosSemidef ↔ (X - Z⁻¹).PosSemidef := by
  let _ : Invertible Z := hZ.isUnit.invertible
  have h := hZ.fromBlocks₂₂ X (1 : Matrix n n ℝ)
  simpa [invBoundLMIMatrix_def] using h

/-- Unconditional Schur complement characterization of `invBoundLMIMatrix`:
$\begin{bmatrix} X & I \\ I & Z \end{bmatrix} \succeq 0 \iff Z \succ 0 \wedge X - Z^{-1} \succeq 0$.
-/
theorem posSemidef_invBoundLMIMatrix_iff_posDef_and (X Z : Matrix n n ℝ) :
    (invBoundLMIMatrix X Z).PosSemidef ↔ Z.PosDef ∧ (X - Z⁻¹).PosSemidef :=
  ⟨fun h ↦ let hZ := (posDef_of_posSemidef_invBoundLMIMatrix h).2
    ⟨hZ, (posSemidef_invBoundLMIMatrix_iff X hZ).mp h⟩,
   fun ⟨hZ, hXZ⟩ ↦ (posSemidef_invBoundLMIMatrix_iff X hZ).mpr hXZ⟩

/-- If $\begin{bmatrix} X & I \\ I & Z \end{bmatrix} \succeq 0$ and $\mathrm{tr}(X) \le \theta$,
then $\mathrm{tr}(Z^{-1}) \le \theta$ without separately assuming $Z \succ 0$. -/
theorem trace_inv_le_of_invBoundLMI {X Z : Matrix n n ℝ} {θ : ℝ}
    (hLMI : (invBoundLMIMatrix X Z).PosSemidef) (htr : X.trace ≤ θ) : Z⁻¹.trace ≤ θ := by
  have hXZ : (X - Z⁻¹).PosSemidef :=
    ((posSemidef_invBoundLMIMatrix_iff_posDef_and X Z).mp hLMI).2
  have htr_nonneg : 0 ≤ (X - Z⁻¹).trace := hXZ.trace_nonneg
  rw [trace_sub] at htr_nonneg
  linarith

/-- For $Z \succ 0$, $\mathrm{tr}(Z^{-1}) \le \theta$ holds if and only if there exists
$X \in \mathbb{R}^{n \times n}$ satisfying `(invBoundLMIMatrix X Z).PosSemidef` and
$\mathrm{tr}(X) \le \theta$. -/
theorem trace_inv_le_iff_exists_invBoundLMI {Z : Matrix n n ℝ} (hZ : Z.PosDef) (θ : ℝ) :
    Z⁻¹.trace ≤ θ ↔ ∃ X : Matrix n n ℝ, (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ := by
  refine ⟨fun htr ↦ ⟨Z⁻¹, ?_, htr⟩, fun ⟨_, hLMI, htr⟩ ↦ trace_inv_le_of_invBoundLMI hLMI htr⟩
  rw [posSemidef_invBoundLMIMatrix_iff Z⁻¹ hZ, sub_self]
  exact PosSemidef.zero

/-- Unconditional trace-bound equivalence: there exists $X$ satisfying
$\begin{bmatrix} X & I \\ I & Z \end{bmatrix} \succeq 0$ and $\mathrm{tr}(X) \le \theta$ if and
only if $Z \succ 0$ and $\mathrm{tr}(Z^{-1}) \le \theta$. -/
theorem exists_invBoundLMI_iff_posDef_and_trace_inv_le (Z : Matrix n n ℝ) (θ : ℝ) :
    (∃ X : Matrix n n ℝ, (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ) ↔
      Z.PosDef ∧ Z⁻¹.trace ≤ θ :=
  ⟨fun ⟨_, hLMI, htr⟩ ↦
      ⟨(posDef_of_posSemidef_invBoundLMIMatrix hLMI).2, trace_inv_le_of_invBoundLMI hLMI htr⟩,
   fun ⟨hZ, htr⟩ ↦ (trace_inv_le_iff_exists_invBoundLMI hZ θ).mp htr⟩

end InvBoundSchur

end InvBoundLMI

end Papers.arxiv_2403_02996
