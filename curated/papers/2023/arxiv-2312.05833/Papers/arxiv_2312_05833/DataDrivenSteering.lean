module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Robust Covariance Control for Uncertain Linear Systems", arXiv:2312.05833 (v1),
   https://arxiv.org/abs/2312.05833. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05833.ProblemFormulation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Hankel
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Data-Driven Mean and Covariance Steering for Uncertain Linear Systems

This module formalizes Section 3 and Appendix A of Joshua Pilipovsky and Panagiotis Tsiotras,
*Data-Driven Robust Covariance Control for Uncertain Linear Systems* (`arXiv:2312.05833v1`), in
standard Lean axioms:

1. **Behavioral Data Matrices, Persistence of Excitation, and Gain Parameterization**:
   Block Hankel matrices `hankelMatrix`, `hankelMatrix₁`, persistence of excitation
   `IsPersistentlyExciting`, full row rank data `HasFullRowRankData` and Moore–Penrose right
   inverse `HasFullRowRankData.fromRows_mul_pinv`, and feedback gain parameterization
   `IsGainParameterized` (`HasFullRowRankData.isGainParameterized_pinv_mul`,
   `HasFullRowRankData.exists_isGainParameterized`).
2. **Subsection 3.1 & Appendix A — Direct Data-Driven Covariance Steering**:
   Covariance dynamics and control cost identities in `G_k` and `S_k = G_k \Sigma_k` variables,
   the relaxed SDP (`relaxedCovCost`, `ddcsLMI₁`, `ddcsLMI₂`, `ddcsEq₁`, `ddcsEq₂`,
   `IsRelaxedDDCSFeasible`, `IsRelaxedDDCSOptimal`) with Schur-complement equivalences
   (`posSemidef_ddcsLMI₁_iff`, `posSemidef_ddcsLMI₂_iff`), relaxation soundness
   (`relaxed_ddcs_of_covSteering`), one-step and multi-step closed-loop covariance trajectory
   domination and cost upper bounds (`covCost_le_relaxedCovCost_of_feasible`,
   `IsRelaxedDDCSFeasible.actualCovTraj_le`, `IsRelaxedDDCSFeasible.actualCovTraj_terminal_le`,
   `IsRelaxedDDCSFeasible.actualCovCost_le_relaxedCovCost`), and convexity
   (`convex_setOf_isRelaxedDDCSFeasible`, `convexOn_relaxedCovCost`).
3. **Subsection 3.2 — Indirect Data-Driven Mean Steering**:
   Data-driven open-loop system matrices `meanDataMatrix`, `meanDataMatrixV`, `meanDataMatrixMu`,
   feasibility and optimality predicates `IsDataDrivenMeanFeasible`, `IsDataDrivenMeanOptimal`,
   exact dynamics, feasibility, and global optimality equivalences
   (`HasFullRowRankData.meanNext_eq_data_pinv_mulVec`,
   `HasFullRowRankData.meanProblem_eqConstraint_iff`,
   `HasFullRowRankData.isDataDrivenMeanFeasible_iff`,
   `HasFullRowRankData.isDataDrivenMeanOptimal_iff`), and convexity
   (`convex_setOf_isDataDrivenMeanFeasible`, `convexOn_meanCost`).

## Main declarations

- `hankelMatrix`, `hankelMatrix₁`, `IsPersistentlyExciting`, `HasFullRowRankData`,
  `IsGainParameterized`, `data_sub_noise_eq_fromCols_mul_fromRows`, `fromCols_mul_fromRows_one`
- `relaxedCovCost`, `ddcsLMI₁`, `ddcsLMI₁_def`, `ddcsLMI₂`, `ddcsLMI₂_def`, `ddcsEq₁`,
  `ddcsEq₁_def`, `ddcsEq₁_smul_add`, `ddcsEq₂`, `ddcsEq₂_def`, `IsRelaxedDDCSFeasible`,
  `IsRelaxedDDCSOptimal`, `posSemidef_ddcsLMI₁_iff`, `posSemidef_ddcsLMI₂_iff`,
  `relaxed_ddcs_of_covSteering`, `covCost_le_relaxedCovCost_of_feasible`,
  `IsRelaxedDDCSFeasible.actualCovTraj_le`, `IsRelaxedDDCSFeasible.actualCovTraj_terminal_le`,
  `IsRelaxedDDCSFeasible.actualCovCost_le_relaxedCovCost`, `convex_setOf_isRelaxedDDCSFeasible`,
  `convexOn_relaxedCovCost`
- `meanDataMatrix`, `meanDataMatrixV`, `meanDataMatrixMu`,
  `HasFullRowRankData.meanNext_eq_data_pinv_mulVec`,
  `HasFullRowRankData.meanProblem_eqConstraint_iff`, `IsDataDrivenMeanFeasible`,
  `HasFullRowRankData.isDataDrivenMeanFeasible_iff`, `IsDataDrivenMeanOptimal`,
  `isDataDrivenMeanOptimal_def`, `HasFullRowRankData.isDataDrivenMeanOptimal_iff`,
  `convex_setOf_isDataDrivenMeanFeasible`, `convexOn_meanCost`,
  `exists_dataDrivenSteering_witness_fin_two`

## Source correspondence

- Section 3 and Appendix A: Definition 1,
  Definition 2, Assumption 1,
  Subsection 3.1, Appendix A, Theorem 1,
  Subsection 3.2, Theorem 2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2312_05833

section PrivateHelpers

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (x y : ι → ℝ) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hM.eq]

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {R M : Matrix ι ι ℝ} (hR : R.PosSemidef) (hM : M.PosSemidef) : 0 ≤ (R * M).trace := by
  classical
  rw [← hM.trace_sqrt_mul_mul_sqrt R]
  have hsqrt : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hpsd : (CFC.sqrt M * R * CFC.sqrt M).PosSemidef := by
    simpa only [hsqrt.eq] using hR.conjTranspose_mul_mul_same (CFC.sqrt M)
  exact hpsd.trace_nonneg

private lemma quad_convex_combination_le {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (x y : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • x + b • y) ⬝ᵥ S *ᵥ (a • x + b • y) ≤ a * (x ⬝ᵥ S *ᵥ x) + b * (y ⬝ᵥ S *ᵥ y) := by
  have hSymm : S.IsSymm := hS.isHermitian.isSymm
  have hNonneg : 0 ≤ (x - y) ⬝ᵥ S *ᵥ (x - y) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (x - y)
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
  have hDiff : a * (x ⬝ᵥ S *ᵥ x) + b * (y ⬝ᵥ S *ᵥ y) - (a • x + b • y) ⬝ᵥ S *ᵥ (a • x + b • y) =
      a * b * ((x - y) ⬝ᵥ S *ᵥ (x - y)) := by
    simp only [mulVec_add, mulVec_smul, mulVec_sub, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_symm hSymm y x, ha_eq]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) hNonneg]

end PrivateHelpers

/-! ### Section 3 & Appendix A: Data-Driven Parameterization and Convex Relaxations -/

section HankelAndExcitation
open PaperLib
variable {σ : Type*}
/-- Block Hankel matrix $Z_{i, \ell, j} \in \mathbb{R}^{(\ell \times \sigma) \times j}$. -/
def hankelMatrix (z : ℕ → σ → ℝ) (i ℓ j : ℕ) : Matrix (Fin ℓ × σ) (Fin j) ℝ :=
  Matrix.of fun (r, s) c ↦ z (i + r.1 + c.1) s
/-- Definitional expansion of `hankelMatrix`. -/
theorem hankelMatrix_def (z : ℕ → σ → ℝ) (i ℓ j : ℕ) :
    hankelMatrix z i ℓ j = Matrix.of fun (r, s) c ↦ z (i + r.1 + c.1) s := rfl
@[simp, grind =] theorem hankelMatrix_apply (z : ℕ → σ → ℝ) (i ℓ j : ℕ) (r : Fin ℓ) (s : σ)
    (c : Fin j) : hankelMatrix z i ℓ j (r, s) c = z (i + r.1 + c.1) s := rfl
/-- Depth-1 Hankel data matrix $Z_{i, j} \equiv Z_{i, 1, j} = [z_i \ \dots \ z_{i+j-1}]$. -/
def hankelMatrix₁ (z : ℕ → σ → ℝ) (i j : ℕ) : Matrix σ (Fin j) ℝ :=
  Matrix.of fun s c ↦ z (i + c.1) s
/-- Definitional expansion of `hankelMatrix₁`. -/
theorem hankelMatrix₁_def (z : ℕ → σ → ℝ) (i j : ℕ) :
    hankelMatrix₁ z i j = Matrix.of fun s c ↦ z (i + c.1) s := rfl
@[simp, grind =] theorem hankelMatrix₁_apply (z : ℕ → σ → ℝ) (i j : ℕ) (s : σ) (c : Fin j) :
    hankelMatrix₁ z i j s c = z (i + c.1) s := rfl
@[simp] theorem hankelMatrix_one_submatrix (z : ℕ → σ → ℝ) (i j : ℕ) :
    (hankelMatrix z i 1 j).submatrix (fun s : σ ↦ ((0 : Fin 1), s)) id = hankelMatrix₁ z i j := by
  ext s c; simp [hankelMatrix_apply, hankelMatrix₁_apply]
@[simp] theorem hankelMatrix₁_submatrix_snd (z : ℕ → σ → ℝ) (i j : ℕ) :
    (hankelMatrix₁ z i j).submatrix Prod.snd id = hankelMatrix z i 1 j := by
  ext ⟨r, s⟩ c; simp [hankelMatrix_apply, hankelMatrix₁_apply]
/-- Equivalence between `hankelMatrix z 0 ℓ (T - ℓ + 1)` and canonical
`Matrix.hankelMatrix ℓ hℓ (fun k : Fin T ↦ z k.1)` whenever `ℓ ≤ T`. -/
theorem hankelMatrix_eq_matrix_hankelMatrix (z : ℕ → σ → ℝ) {T ℓ : ℕ} (hℓ : ℓ ≤ T) :
    hankelMatrix z 0 ℓ (T - ℓ + 1) = Matrix.hankelMatrix ℓ hℓ (fun k : Fin T ↦ z k.1) := by
  ext ⟨r, s⟩ c; simp [hankelMatrix_apply, Matrix.hankelMatrix_apply]
/-- A discrete-time signal `z : ℕ → σ → ℝ` over horizon `T` is *persistently exciting* of order
`ℓ` if `ℓ ≤ T` and its Hankel matrix $Z_{0, \ell, T - \ell + 1}$ has full row rank $|\sigma| \cdot
\ell$ (delegating to canonical `Matrix.IsPersistentlyExciting`). -/
def IsPersistentlyExciting [Fintype σ] (z : ℕ → σ → ℝ) (T ℓ : ℕ) : Prop :=
  Matrix.IsPersistentlyExciting ℓ (fun k : Fin T ↦ z k.1)
/-- Definitional expansion of `IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def [Fintype σ] (z : ℕ → σ → ℝ) (T ℓ : ℕ) :
    IsPersistentlyExciting z T ℓ ↔ Matrix.IsPersistentlyExciting ℓ (fun k : Fin T ↦ z k.1) :=
  Iff.rfl
@[simp, grind =] theorem isPersistentlyExciting_iff [Fintype σ] {z : ℕ → σ → ℝ} {T ℓ : ℕ} :
    IsPersistentlyExciting z T ℓ ↔
      ℓ ≤ T ∧ (hankelMatrix z 0 ℓ (T - ℓ + 1)).rank = Fintype.card σ * ℓ := by
  rw [isPersistentlyExciting_def, Matrix.isPersistentlyExciting_iff]
  constructor
  · rintro ⟨hℓ, hr⟩
    refine ⟨hℓ, ?_⟩
    rw [hankelMatrix_eq_matrix_hankelMatrix z hℓ, hr, mul_comm]
  · rintro ⟨hℓ, hr⟩
    refine ⟨hℓ, ?_⟩
    rw [← hankelMatrix_eq_matrix_hankelMatrix z hℓ, hr, mul_comm]
/-- `IsPersistentlyExciting z T ℓ` implies `ℓ ≤ T`. -/
theorem IsPersistentlyExciting.le [Fintype σ] {z : ℕ → σ → ℝ} {T ℓ : ℕ}
    (h : IsPersistentlyExciting z T ℓ) : ℓ ≤ T := Matrix.IsPersistentlyExciting.le h
/-- `IsPersistentlyExciting z T ℓ` is equivalent to `ℓ ≤ T` and rank equal to
`Fintype.card (Fin ℓ × σ)`. -/
theorem isPersistentlyExciting_iff_rank_eq_card [Fintype σ] (z : ℕ → σ → ℝ) (T ℓ : ℕ) :
    IsPersistentlyExciting z T ℓ ↔
      ℓ ≤ T ∧ (hankelMatrix z 0 ℓ (T - ℓ + 1)).rank = Fintype.card (Fin ℓ × σ) := by
  rw [isPersistentlyExciting_iff, Fintype.card_prod, Fintype.card_fin, mul_comm]
/-- If `z` is persistently exciting of order `ℓ` on horizon `T`, then
`Fintype.card σ * ℓ ≤ T - ℓ + 1`. -/
theorem IsPersistentlyExciting.card_mul_le [Fintype σ] {z : ℕ → σ → ℝ} {T ℓ : ℕ}
    (h : IsPersistentlyExciting z T ℓ) : Fintype.card σ * ℓ ≤ T - ℓ + 1 := by
  calc Fintype.card σ * ℓ = (hankelMatrix z 0 ℓ (T - ℓ + 1)).rank :=
        (isPersistentlyExciting_iff.mp h).2.symm
    _ ≤ Fintype.card (Fin (T - ℓ + 1)) := (hankelMatrix z 0 ℓ (T - ℓ + 1)).rank_le_card_width
    _ = T - ℓ + 1 := Fintype.card_fin (T - ℓ + 1)
/-- Minimum horizon length inequality `(Fintype.card σ + 1) * ℓ ≤ T + 1`. -/
theorem IsPersistentlyExciting.add_one_mul_le [Fintype σ] {z : ℕ → σ → ℝ} {T ℓ : ℕ}
    (h : IsPersistentlyExciting z T ℓ) : (Fintype.card σ + 1) * ℓ ≤ T + 1 :=
  Matrix.IsPersistentlyExciting.length_bound h
end HankelAndExcitation

section FullRowRankData
variable {n m : Type*} [Fintype n] [Fintype m]
/-- Full row rank condition $\mathrm{rank}[U_{0,T}; X_{0,T}] = n + m$. -/
def HasFullRowRankData {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) : Prop :=
  (Matrix.fromRows U₀ X₀).rank = Fintype.card n + Fintype.card m
/-- Definitional expansion of `HasFullRowRankData`. -/
theorem hasFullRowRankData_def {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    HasFullRowRankData U₀ X₀ ↔
      (Matrix.fromRows U₀ X₀).rank = Fintype.card n + Fintype.card m := Iff.rfl
@[simp, grind =] theorem hasFullRowRankData_iff {T : ℕ} {U₀ : Matrix m (Fin T) ℝ}
    {X₀ : Matrix n (Fin T) ℝ} :
    HasFullRowRankData U₀ X₀ ↔
      (Matrix.fromRows U₀ X₀).rank = Fintype.card n + Fintype.card m := Iff.rfl
/-- `HasFullRowRankData U₀ X₀` is equivalent to
`(Matrix.fromRows U₀ X₀).rank = Fintype.card (m ⊕ n)`. -/
theorem hasFullRowRankData_iff_rank_eq_card {T : ℕ}
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    HasFullRowRankData U₀ X₀ ↔ (Matrix.fromRows U₀ X₀).rank = Fintype.card (m ⊕ n) := by
  rw [hasFullRowRankData_iff, Fintype.card_sum, add_comm]
/-- Under `HasFullRowRankData U₀ X₀`, the data horizon `T` is at least `n + m`. -/
theorem HasFullRowRankData.card_add_card_le {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ} (h : HasFullRowRankData U₀ X₀) :
    Fintype.card n + Fintype.card m ≤ T := by
  calc Fintype.card n + Fintype.card m = (Matrix.fromRows U₀ X₀).rank := h.symm
    _ ≤ Fintype.card (Fin T) := (Matrix.fromRows U₀ X₀).rank_le_card_width
    _ = T := Fintype.card_fin T
/-- `HasFullRowRankData U₀ X₀` is equivalent to injectivity of `(Matrix.fromRows U₀ X₀).vecMul`. -/
theorem hasFullRowRankData_iff_vecMul_injective {T : ℕ}
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    HasFullRowRankData U₀ X₀ ↔ Function.Injective (Matrix.fromRows U₀ X₀).vecMul := by
  classical
  rw [hasFullRowRankData_iff_rank_eq_card,
    ← Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card,
    Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective]
/-- Under `HasFullRowRankData U₀ X₀`, the dual Gram matrix of `Matrix.fromRows U₀ X₀` is a unit. -/
theorem HasFullRowRankData.isUnit_mul_transpose [DecidableEq n] [DecidableEq m] {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ} (h : HasFullRowRankData U₀ X₀) :
    IsUnit (Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᵀ) := by
  rw [← conjTranspose_eq_transpose_of_trivial,
    Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card]
  exact (hasFullRowRankData_iff_rank_eq_card U₀ X₀).mp h
/-- Closed-form Moore–Penrose pseudoinverse formula `W.pinv = Wᵀ * (W * Wᵀ)⁻¹` for
`W = Matrix.fromRows U₀ X₀`. -/
theorem HasFullRowRankData.pinv_eq [DecidableEq n] [DecidableEq m] {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ} (h : HasFullRowRankData U₀ X₀) :
    (Matrix.fromRows U₀ X₀).pinv =
      (Matrix.fromRows U₀ X₀)ᵀ * (Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᵀ)⁻¹ := by
  have hInj := (hasFullRowRankData_iff_vecMul_injective U₀ X₀).mp h
  simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_eq_of_vecMul_injective hInj
/-- **Moore–Penrose right-inverse identity**: under `HasFullRowRankData U₀ X₀`,
`Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀).pinv = 1`. -/
theorem HasFullRowRankData.fromRows_mul_pinv [DecidableEq n] [DecidableEq m] {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ} (h : HasFullRowRankData U₀ X₀) :
    Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀).pinv = 1 := by
  have hDet : IsUnit (Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_mul_transpose
  rw [h.pinv_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDet]
end FullRowRankData

/-! ### Subsection 3.1 & Appendix A: Direct Data-Driven Covariance Steering -/

section DirectDataDrivenCS
variable {n m d : Type*}
/-- Data-driven feedback gain parameterization
$\begin{bmatrix} K \\ I_n \end{bmatrix} = \begin{bmatrix} U_{0,T} \\ X_{0,T} \end{bmatrix} G$. -/
def IsGainParameterized [DecidableEq n] {T : ℕ} (U₀ : Matrix m (Fin T) ℝ)
    (X₀ : Matrix n (Fin T) ℝ) (K : Matrix m n ℝ) (G : Matrix (Fin T) n ℝ) : Prop :=
  Matrix.fromRows K 1 = Matrix.fromRows U₀ X₀ * G
/-- Definitional expansion of `IsGainParameterized`. -/
theorem isGainParameterized_def [DecidableEq n] {T : ℕ} (U₀ : Matrix m (Fin T) ℝ)
    (X₀ : Matrix n (Fin T) ℝ) (K : Matrix m n ℝ) (G : Matrix (Fin T) n ℝ) :
    IsGainParameterized U₀ X₀ K G ↔ Matrix.fromRows K 1 = Matrix.fromRows U₀ X₀ * G := Iff.rfl
@[simp, grind =] theorem isGainParameterized_iff [DecidableEq n] {T : ℕ} {U₀ : Matrix m (Fin T) ℝ}
    {X₀ : Matrix n (Fin T) ℝ} {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ} :
    IsGainParameterized U₀ X₀ K G ↔ K = U₀ * G ∧ (1 : Matrix n n ℝ) = X₀ * G := by
  rw [IsGainParameterized, Matrix.fromRows_mul]
  refine ⟨fun h ↦ ⟨by ext i j; exact congrFun (congrFun h (Sum.inl i)) j,
    by ext i j; exact congrFun (congrFun h (Sum.inr i)) j⟩, ?_⟩
  rintro ⟨hK, hX⟩; ext (i | i) j
  · exact congrFun (congrFun hK i) j
  · exact congrFun (congrFun hX i) j
/-- Extracts `K = U₀ * G` from `IsGainParameterized U₀ X₀ K G`. -/
theorem IsGainParameterized.eq_mul [DecidableEq n] {T : ℕ} {U₀ : Matrix m (Fin T) ℝ}
    {X₀ : Matrix n (Fin T) ℝ} {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ}
    (h : IsGainParameterized U₀ X₀ K G) : K = U₀ * G := (isGainParameterized_iff.mp h).1
/-- Extracts `X₀ * G = 1` from `IsGainParameterized U₀ X₀ K G`. -/
theorem IsGainParameterized.mul_eq_one [DecidableEq n] {T : ℕ} {U₀ : Matrix m (Fin T) ℝ}
    {X₀ : Matrix n (Fin T) ℝ} {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ}
    (h : IsGainParameterized U₀ X₀ K G) : X₀ * G = 1 := (isGainParameterized_iff.mp h).2.symm
/-- Under `HasFullRowRankData U₀ X₀`, `(Matrix.fromRows U₀ X₀).pinv * Matrix.fromRows K 1`
parameterizes `K`. -/
theorem HasFullRowRankData.isGainParameterized_pinv_mul [Fintype n] [DecidableEq n] [Fintype m]
    {T : ℕ} {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (h : HasFullRowRankData U₀ X₀) (K : Matrix m n ℝ) :
    IsGainParameterized U₀ X₀ K ((Matrix.fromRows U₀ X₀).pinv * Matrix.fromRows K 1) := by
  classical
  rw [IsGainParameterized, ← Matrix.mul_assoc, h.fromRows_mul_pinv, Matrix.one_mul]
/-- Under `HasFullRowRankData U₀ X₀`, every feedback gain `K` admits a parameterizing matrix `G`. -/
theorem HasFullRowRankData.exists_isGainParameterized [Fintype n] [DecidableEq n] [Fintype m]
    {T : ℕ} {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (h : HasFullRowRankData U₀ X₀) (K : Matrix m n ℝ) :
    ∃ G : Matrix (Fin T) n ℝ, IsGainParameterized U₀ X₀ K G :=
  ⟨(Matrix.fromRows U₀ X₀).pinv * Matrix.fromRows K 1, h.isGainParameterized_pinv_mul K⟩
/-- Block factorization $X_{1,T} - \Xi_{0,T} = [B \ \ A] [U_{0,T}; X_{0,T}]$. -/
theorem data_sub_noise_eq_fromCols_mul_fromRows [Fintype n] [Fintype m] {T : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) :
    X₁ - Ξ₀ = Matrix.fromCols B A * Matrix.fromRows U₀ X₀ := by
  rw [hX₁, add_sub_cancel_right, Matrix.fromCols_mul_fromRows, add_comm]
/-- Block factorization $[B \ \ A] \begin{bmatrix} K \\ I_n \end{bmatrix} = A + B K$. -/
theorem fromCols_mul_fromRows_one [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) :
    Matrix.fromCols B A * Matrix.fromRows K 1 = A + B * K := by
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, add_comm]
/-- Under `IsGainParameterized U₀ X₀ K G` and $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$,
$A + B K = (X_{1,T} - \Xi_{0,T}) G$. -/
theorem IsGainParameterized.closedLoop_eq_data_mul [Fintype n] [DecidableEq n] [Fintype m] {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ} (hG : IsGainParameterized U₀ X₀ K G)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) : A + B * K = (X₁ - Ξ₀) * G := by
  rw [← fromCols_mul_fromRows_one A B K, hG, ← Matrix.mul_assoc,
    ← data_sub_noise_eq_fromCols_mul_fromRows A B U₀ X₀ X₁ Ξ₀ hX₁]
/-- **Appendix A covariance dynamics in `G` variables**:
$\Sigma_{k+1} = (X_{1,T} - \Xi_{0,T}) G \Sigma G^\top (X_{1,T} - \Xi_{0,T})^\top + D D^\top$. -/
theorem IsGainParameterized.covNext_eq_Gvars [Fintype n] [DecidableEq n] [Fintype m] [Fintype d]
    {T : ℕ} {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ} (hG : IsGainParameterized U₀ X₀ K G)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) (Sig : Matrix n n ℝ) :
    covNext A B D Sig K = (X₁ - Ξ₀) * G * Sig * Gᵀ * (X₁ - Ξ₀)ᵀ + noiseCov D := by
  rw [covNext_def, hG.closedLoop_eq_data_mul A B X₁ Ξ₀ hX₁, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
/-- **Appendix A control covariance cost in `G` variables**:
$\mathrm{tr}(R K \Sigma K^\top) = \mathrm{tr}(R U_{0,T} G \Sigma G^\top U_{0,T}^\top)$. -/
theorem IsGainParameterized.trace_control_cov_eq_Gvars [Fintype n] [DecidableEq n] [Fintype m]
    {T : ℕ} {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ} (hG : IsGainParameterized U₀ X₀ K G)
    (R : Matrix m m ℝ) (Sig : Matrix n n ℝ) :
    (R * K * Sig * Kᵀ).trace = (R * U₀ * G * Sig * Gᵀ * U₀ᵀ).trace := by
  rw [hG.eq_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
/-- For positive definite `Sig` and $S = G \Sigma$, $S \Sigma^{-1} S^\top = G \Sigma G^\top$. -/
theorem mul_inv_mul_transpose_of_posDef [Fintype n] [DecidableEq n] {T : ℕ}
    (G : Matrix (Fin T) n ℝ) {Sig : Matrix n n ℝ} (hSig : Sig.PosDef) :
    (G * Sig) * Sig⁻¹ * (G * Sig)ᵀ = G * Sig * Gᵀ := by
  have hSymm : Sigᵀ = Sig := hSig.isHermitian.isSymm.eq
  have hDet : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det _).mp hSig.isUnit
  rw [Matrix.transpose_mul, hSymm]
  calc G * Sig * Sig⁻¹ * (Sig * Gᵀ)
      = G * (Sig * Sig⁻¹) * (Sig * Gᵀ) := by simp only [Matrix.mul_assoc]
    _ = G * Sig * Gᵀ := by rw [Matrix.mul_nonsing_inv _ hDet, Matrix.mul_one, Matrix.mul_assoc]
/-- **Appendix A covariance dynamics in `S = G * Sig` variables**. -/
theorem IsGainParameterized.covNext_eq_Svars [Fintype n] [DecidableEq n] [Fintype m] [Fintype d]
    {T : ℕ} {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ} (hG : IsGainParameterized U₀ X₀ K G)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    {Sig : Matrix n n ℝ} (hSig : Sig.PosDef) :
    covNext A B D Sig K =
      (X₁ - Ξ₀) * (G * Sig) * Sig⁻¹ * (G * Sig)ᵀ * (X₁ - Ξ₀)ᵀ + noiseCov D := by
  have hS := mul_inv_mul_transpose_of_posDef G hSig
  rw [hG.covNext_eq_Gvars A B D X₁ Ξ₀ hX₁ Sig]
  have hmul : (X₁ - Ξ₀) * ((G * Sig) * Sig⁻¹ * (G * Sig)ᵀ) * (X₁ - Ξ₀)ᵀ =
      (X₁ - Ξ₀) * (G * Sig) * Sig⁻¹ * (G * Sig)ᵀ * (X₁ - Ξ₀)ᵀ := by simp only [Matrix.mul_assoc]
  rw [← hmul, hS]; simp only [Matrix.mul_assoc]
/-- **Appendix A control covariance cost in `S = G * Sig` variables**: for positive definite `Sig`,
$\mathrm{tr}(R K \Sigma K^\top) = \mathrm{tr}(R U_{0,T} S \Sigma^{-1} S^\top U_{0,T}^\top)$. -/
theorem IsGainParameterized.trace_control_cov_eq_Svars [Fintype n] [DecidableEq n] [Fintype m]
    {T : ℕ} {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    {K : Matrix m n ℝ} {G : Matrix (Fin T) n ℝ} (hG : IsGainParameterized U₀ X₀ K G)
    (R : Matrix m m ℝ) {Sig : Matrix n n ℝ} (hSig : Sig.PosDef) :
    (R * K * Sig * Kᵀ).trace = (R * U₀ * (G * Sig) * Sig⁻¹ * (G * Sig)ᵀ * U₀ᵀ).trace := by
  have hS := mul_inv_mul_transpose_of_posDef G hSig
  rw [hG.trace_control_cov_eq_Gvars R Sig]
  have hmul : R * U₀ * ((G * Sig) * Sig⁻¹ * (G * Sig)ᵀ) * U₀ᵀ =
      R * U₀ * (G * Sig) * Sig⁻¹ * (G * Sig)ᵀ * U₀ᵀ := by simp only [Matrix.mul_assoc]
  rw [← hmul, hS]; simp only [Matrix.mul_assoc]
/-- Relaxed covariance steering objective
$\bar{J}_\Sigma = \sum_{k=0}^{N-1} (\mathrm{tr}(Q_k \Sigma_k) +
\mathrm{tr}(R_k U_{0,T} Y_k U_{0,T}^\top))$. -/
def relaxedCovCost [Fintype n] [Fintype m] {T : ℕ} (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ) (U₀ : Matrix m (Fin T) ℝ)
    (Sig : ℕ → Matrix n n ℝ) (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ∑ k : Fin N, ((Q k * Sig k.1).trace + (R k * U₀ * Y k * U₀ᵀ).trace)
/-- Definitional expansion of `relaxedCovCost`. -/
theorem relaxedCovCost_def [Fintype n] [Fintype m] {T : ℕ} (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ) (U₀ : Matrix m (Fin T) ℝ)
    (Sig : ℕ → Matrix n n ℝ) (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) :
    relaxedCovCost N Q R U₀ Sig Y =
      ∑ k : Fin N, ((Q k * Sig k.1).trace + (R k * U₀ * Y k * U₀ᵀ).trace) := rfl
/-- First block LMI matrix
$C_k^{(1)} = \begin{bmatrix} \Sigma_k & S_k^\top \\ S_k & Y_k \end{bmatrix}$. -/
def ddcsLMI₁ {T : ℕ} (Sig_k : Matrix n n ℝ) (S_k : Matrix (Fin T) n ℝ)
    (Y_k : Matrix (Fin T) (Fin T) ℝ) : Matrix (n ⊕ Fin T) (n ⊕ Fin T) ℝ :=
  Matrix.fromBlocks Sig_k S_kᵀ S_k Y_k
/-- Definitional expansion of `ddcsLMI₁`. -/
theorem ddcsLMI₁_def {T : ℕ} (Sig_k : Matrix n n ℝ) (S_k : Matrix (Fin T) n ℝ)
    (Y_k : Matrix (Fin T) (Fin T) ℝ) :
    ddcsLMI₁ Sig_k S_k Y_k = Matrix.fromBlocks Sig_k S_kᵀ S_k Y_k := rfl
/-- Second block LMI matrix $C_k^{(2)}$. -/
def ddcsLMI₂ {T : ℕ} (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (Sig_next - Sig_ξ) ((X₁ - Ξ₀) * S_k) (S_kᵀ * (X₁ - Ξ₀)ᵀ) Sig_k
/-- Definitional expansion of `ddcsLMI₂`. -/
theorem ddcsLMI₂_def {T : ℕ} (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) :
    ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k =
      Matrix.fromBlocks (Sig_next - Sig_ξ) ((X₁ - Ξ₀) * S_k) (S_kᵀ * (X₁ - Ξ₀)ᵀ) Sig_k := rfl
/-- First linear equality constraint residual $G_k^{(1)} = \Sigma_k - X_{0,T} S_k$. -/
def ddcsEq₁ {T : ℕ} (Sig_k : Matrix n n ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) : Matrix n n ℝ := Sig_k - X₀ * S_k
/-- Definitional expansion of `ddcsEq₁`. -/
theorem ddcsEq₁_def {T : ℕ} (Sig_k : Matrix n n ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) : ddcsEq₁ Sig_k X₀ S_k = Sig_k - X₀ * S_k := rfl
@[simp, grind =] theorem ddcsEq₁_eq_zero_iff {T : ℕ} {Sig_k : Matrix n n ℝ}
    {X₀ : Matrix n (Fin T) ℝ} {S_k : Matrix (Fin T) n ℝ} :
    ddcsEq₁ Sig_k X₀ S_k = 0 ↔ Sig_k = X₀ * S_k := sub_eq_zero
/-- Terminal covariance equality constraint residual $G^{(2)} = \Sigma_N - \Sigma_f$. -/
def ddcsEq₂ (Sig_N Sig_f : Matrix n n ℝ) : Matrix n n ℝ := Sig_N - Sig_f
/-- Definitional expansion of `ddcsEq₂`. -/
theorem ddcsEq₂_def (Sig_N Sig_f : Matrix n n ℝ) : ddcsEq₂ Sig_N Sig_f = Sig_N - Sig_f := rfl
@[simp, grind =] theorem ddcsEq₂_eq_zero_iff {Sig_N Sig_f : Matrix n n ℝ} :
    ddcsEq₂ Sig_N Sig_f = 0 ↔ Sig_N = Sig_f := sub_eq_zero
/-- Feasibility predicate for the relaxed data-driven covariance steering convex program. -/
def IsRelaxedDDCSFeasible {T : ℕ} (N : ℕ) (Sig_i Sig_f Sig_ξ : Matrix n n ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) : Prop :=
  Sig 0 = Sig_i ∧ ddcsEq₂ (Sig N) Sig_f = 0 ∧
    ∀ k : Fin N,
      (ddcsLMI₁ (Sig k.1) (S k) (Y k)).PosSemidef ∧
        (ddcsLMI₂ (Sig (k.1 + 1)) Sig_ξ X₁ Ξ₀ (S k) (Sig k.1)).PosSemidef ∧
        ddcsEq₁ (Sig k.1) X₀ (S k) = 0
/-- Definitional expansion of `IsRelaxedDDCSFeasible`. -/
theorem isRelaxedDDCSFeasible_def {T : ℕ} (N : ℕ) (Sig_i Sig_f Sig_ξ : Matrix n n ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) :
    IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ₀ Sig S Y ↔
      Sig 0 = Sig_i ∧ ddcsEq₂ (Sig N) Sig_f = 0 ∧
        ∀ k : Fin N,
          (ddcsLMI₁ (Sig k.1) (S k) (Y k)).PosSemidef ∧
            (ddcsLMI₂ (Sig (k.1 + 1)) Sig_ξ X₁ Ξ₀ (S k) (Sig k.1)).PosSemidef ∧
            ddcsEq₁ (Sig k.1) X₀ (S k) = 0 := Iff.rfl
/-- Optimality predicate for the relaxed data-driven covariance steering SDP. -/
def IsRelaxedDDCSOptimal [Fintype n] [Fintype m] {T : ℕ} (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) : Prop :=
  IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ₀ Sig S Y ∧
    ∀ (Sig' : ℕ → Matrix n n ℝ) (S' : Fin N → Matrix (Fin T) n ℝ)
      (Y' : Fin N → Matrix (Fin T) (Fin T) ℝ),
      IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ₀ Sig' S' Y' →
        relaxedCovCost N Q R U₀ Sig Y ≤ relaxedCovCost N Q R U₀ Sig' Y'
/-- Definitional expansion of `IsRelaxedDDCSOptimal`. -/
theorem isRelaxedDDCSOptimal_def [Fintype n] [Fintype m] {T : ℕ} (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) :
    IsRelaxedDDCSOptimal N Q R Sig_i Sig_f Sig_ξ U₀ X₀ X₁ Ξ₀ Sig S Y ↔
      IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ₀ Sig S Y ∧
        ∀ (Sig' : ℕ → Matrix n n ℝ) (S' : Fin N → Matrix (Fin T) n ℝ)
          (Y' : Fin N → Matrix (Fin T) (Fin T) ℝ),
          IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ₀ Sig' S' Y' →
            relaxedCovCost N Q R U₀ Sig Y ≤ relaxedCovCost N Q R U₀ Sig' Y' := Iff.rfl
/-- **Schur-complement equivalence for `ddcsLMI₁`**: for positive definite `Sig_k`,
$C_k^{(1)} \succeq 0 \iff S_k \Sigma_k^{-1} S_k^\top \preceq Y_k$. -/
theorem posSemidef_ddcsLMI₁_iff [Fintype n] [DecidableEq n] {T : ℕ}
    {Sig_k : Matrix n n ℝ} (hSig : Sig_k.PosDef)
    (S_k : Matrix (Fin T) n ℝ) (Y_k : Matrix (Fin T) (Fin T) ℝ) :
    (ddcsLMI₁ Sig_k S_k Y_k).PosSemidef ↔ S_k * Sig_k⁻¹ * S_kᵀ ≤ Y_k := by
  have hblock : ddcsLMI₁ Sig_k S_k Y_k = Matrix.fromBlocks Sig_k S_kᵀ (S_kᵀ)ᴴ Y_k := by
    rw [ddcsLMI₁_def, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [hblock, hSig.posSemidef_fromBlocks_iff_quadOverLin_le, quadOverLin_def,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose]
/-- **Schur-complement equivalence for `ddcsLMI₂`**: for positive definite `Sig_k`,
$C_k^{(2)} \succeq 0 \iff
(X_{1,T} - \Xi_{0,T}) S_k \Sigma_k^{-1} S_k^\top (X_{1,T} - \Xi_{0,T})^\top
\preceq \Sigma_{k+1} - \Sigma_\xi$. -/
theorem posSemidef_ddcsLMI₂_iff [Fintype n] [DecidableEq n] {T : ℕ}
    (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) {Sig_k : Matrix n n ℝ} (hSig : Sig_k.PosDef) :
    (ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k).PosSemidef ↔
      (X₁ - Ξ₀) * S_k * Sig_k⁻¹ * S_kᵀ * (X₁ - Ξ₀)ᵀ ≤ Sig_next - Sig_ξ := by
  let _ : Invertible Sig_k := hSig.isUnit.invertible
  have hconj : ((X₁ - Ξ₀) * S_k)ᴴ = S_kᵀ * (X₁ - Ξ₀)ᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul]
  have hblock : ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k =
      Matrix.fromBlocks (Sig_next - Sig_ξ) ((X₁ - Ξ₀) * S_k) ((X₁ - Ξ₀) * S_k)ᴴ Sig_k := by
    rw [ddcsLMI₂_def, hconj]
  rw [hblock, hSig.fromBlocks₂₂, hconj, Matrix.le_iff]; simp only [Matrix.mul_assoc]
/-- **Relaxation soundness**: every exact model-based covariance steering solution `(Sig, K)` with
positive definite `Sig k.1` and data-parameterized gains `IsGainParameterized U₀ X₀ (K k) (G k)`
induces a feasible point of the relaxed SDP with `relaxedCovCost = covCost`. -/
theorem relaxed_ddcs_of_covSteering [Fintype n] [DecidableEq n] [Fintype m] [Fintype d] {T : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    {Sig_i Sig_f : Matrix n n ℝ} {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    {Sig : ℕ → Matrix n n ℝ} {K : Fin N → Matrix m n ℝ} {G : Fin N → Matrix (Fin T) n ℝ}
    (hFeas : IsCovSteeringFeasible A B D N Sig_i Sig_f Sig K)
    (hSig : ∀ k : Fin N, (Sig k.1).PosDef)
    (hG : ∀ k : Fin N, IsGainParameterized U₀ X₀ (K k) (G k)) :
    let S : Fin N → Matrix (Fin T) n ℝ := fun k ↦ G k * Sig k.1
    let Y : Fin N → Matrix (Fin T) (Fin T) ℝ := fun k ↦ S k * (Sig k.1)⁻¹ * (S k)ᵀ
    IsRelaxedDDCSFeasible N Sig_i Sig_f (noiseCov D) X₀ X₁ Ξ₀ Sig S Y ∧
      relaxedCovCost N Q R U₀ Sig Y = covCost N Q R Sig K := by
  intro S Y
  refine ⟨⟨hFeas.2.1, ddcsEq₂_eq_zero_iff.mpr hFeas.2.2, fun k ↦ ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · exact (posSemidef_ddcsLMI₁_iff (hSig k) (S k) (Y k)).mpr le_rfl
  · rw [posSemidef_ddcsLMI₂_iff _ _ _ _ _ (hSig k), hFeas.1 k,
      (hG k).covNext_eq_Svars A B D X₁ Ξ₀ hX₁ (hSig k), add_sub_cancel_right]
  · rw [ddcsEq₁_eq_zero_iff]; dsimp only [S]
    rw [← Matrix.mul_assoc, (hG k).mul_eq_one, Matrix.one_mul]
  · rw [relaxedCovCost_def, covCost_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    simpa only [S, Y, Matrix.mul_assoc] using
      ((hG k).trace_control_cov_eq_Svars (R k) (hSig k)).symm
/-- **Recovered gain parameterization, covariance upper bound, and cost lower bound**: for any
feasible point `(Sig, S, Y)` of `IsRelaxedDDCSFeasible` with positive definite `Sig k.1` and
positive semidefinite `R k`, the recovered gains `K k = U₀ * S k * (Sig k.1)⁻¹` and
`G k = S k * (Sig k.1)⁻¹` satisfy `IsGainParameterized U₀ X₀ (K k) (G k)`,
`covNext A B D (Sig k.1) (K k) ≤ Sig (k.1 + 1)`, and
`covCost N Q R Sig K ≤ relaxedCovCost N Q R U₀ Sig Y`. -/
theorem covCost_le_relaxedCovCost_of_feasible [Fintype n] [DecidableEq n] [Fintype m] [Fintype d]
    {T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    {Sig_i Sig_f : Matrix n n ℝ} {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : IsRelaxedDDCSFeasible N Sig_i Sig_f (noiseCov D) X₀ X₁ Ξ₀ Sig S Y)
    (hSig : ∀ k : Fin N, (Sig k.1).PosDef) (hR : ∀ k : Fin N, (R k).PosSemidef) :
    let G : Fin N → Matrix (Fin T) n ℝ := fun k ↦ S k * (Sig k.1)⁻¹
    let K : Fin N → Matrix m n ℝ := fun k ↦ U₀ * G k
    (∀ k : Fin N, IsGainParameterized U₀ X₀ (K k) (G k)) ∧
      (∀ k : Fin N, covNext A B D (Sig k.1) (K k) ≤ Sig (k.1 + 1)) ∧
      covCost N Q R Sig K ≤ relaxedCovCost N Q R U₀ Sig Y := by
  intro G K
  have hS_eq : ∀ k : Fin N, G k * Sig k.1 = S k := fun k ↦ by
    have hDet : IsUnit (Sig k.1).det := (Matrix.isUnit_iff_isUnit_det _).mp (hSig k).isUnit
    dsimp only [G]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDet, Matrix.mul_one]
  have hG : ∀ k : Fin N, IsGainParameterized U₀ X₀ (K k) (G k) := fun k ↦ by
    rw [isGainParameterized_iff]; refine ⟨rfl, ?_⟩
    have hEq₁ : Sig k.1 = X₀ * S k := ddcsEq₁_eq_zero_iff.mp (hFeas.2.2 k).2.2
    have hDet : IsUnit (Sig k.1).det := (Matrix.isUnit_iff_isUnit_det _).mp (hSig k).isUnit
    dsimp only [G]; rw [← Matrix.mul_assoc, ← hEq₁, Matrix.mul_nonsing_inv _ hDet]
  refine ⟨hG, fun k ↦ ?_, ?_⟩
  · have hLMI₂ := (posSemidef_ddcsLMI₂_iff _ _ _ _ _ (hSig k)).mp (hFeas.2.2 k).2.1
    rw [(hG k).covNext_eq_Svars A B D X₁ Ξ₀ hX₁ (hSig k), hS_eq k]
    exact le_sub_iff_add_le.mp hLMI₂
  · rw [covCost_def, relaxedCovCost_def]
    refine Finset.sum_le_sum fun k _ ↦ add_le_add_right ?_ _
    rw [(hG k).trace_control_cov_eq_Svars (R k) (hSig k), hS_eq k]
    have hLMI₁ : (Y k - S k * (Sig k.1)⁻¹ * (S k)ᵀ).PosSemidef :=
      Matrix.le_iff.mp ((posSemidef_ddcsLMI₁_iff (hSig k) (S k) (Y k)).mp (hFeas.2.2 k).1)
    have hU : (U₀ * (Y k - S k * (Sig k.1)⁻¹ * (S k)ᵀ) * U₀ᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hLMI₁.mul_mul_conjTranspose_same U₀
    have hTrNonneg := trace_mul_nonneg_of_posSemidef (hR k) hU
    have hSub : R k * (U₀ * (Y k - S k * (Sig k.1)⁻¹ * (S k)ᵀ) * U₀ᵀ) =
        R k * U₀ * Y k * U₀ᵀ - R k * U₀ * S k * (Sig k.1)⁻¹ * (S k)ᵀ * U₀ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hSub, Matrix.trace_sub] at hTrNonneg; linarith
/-- **Multi-step closed-loop covariance domination**: for any feasible solution `(Sig, S, Y)` of
`IsRelaxedDDCSFeasible` with positive definite `Sig k.1` and true data dynamics
$X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$, the actual closed-loop covariance trajectory
propagated under the recovered gains `K k = U₀ * (S k * (Sig k.1)⁻¹)` is bounded above in the
Loewner order by `Sig k` at every step `k ≤ N`. -/
theorem IsRelaxedDDCSFeasible.actualCovTraj_le [Fintype n] [DecidableEq n] [Fintype m] [Fintype d]
    {T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    {Sig_i Sig_f : Matrix n n ℝ} {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : IsRelaxedDDCSFeasible N Sig_i Sig_f (noiseCov D) X₀ X₁ Ξ₀ Sig S Y)
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) (hSig : ∀ k : Fin N, (Sig k.1).PosDef) :
    ∀ k ≤ N, actualCovTraj A B D N Sig_i (fun j ↦ U₀ * (S j * (Sig j.1)⁻¹)) k ≤ Sig k := by
  have hStep : ∀ k : Fin N,
      covNext A B D (Sig k.1) (U₀ * (S k * (Sig k.1)⁻¹)) ≤ Sig (k.1 + 1) :=
    (covCost_le_relaxedCovCost_of_feasible (fun _ ↦ (0 : Matrix n n ℝ))
      (fun _ ↦ (0 : Matrix m m ℝ)) hX₁ hFeas hSig (fun _ ↦ Matrix.PosSemidef.zero)).2.1
  intro k hk
  exact actualCovTraj_le_of_step_le (le_of_eq hFeas.1.symm) hStep hk
/-- **Terminal closed-loop covariance upper bound**: for any feasible solution `(Sig, S, Y)` of
`IsRelaxedDDCSFeasible` with positive definite `Sig k.1` and true data dynamics
$X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$, the terminal actual closed-loop covariance under
the recovered gains `K k = U₀ * (S k * (Sig k.1)⁻¹)` satisfies
`actualCovTraj A B D N Sig_i K N ≤ Sig_f`. -/
theorem IsRelaxedDDCSFeasible.actualCovTraj_terminal_le [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype d] {T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    {Sig_i Sig_f : Matrix n n ℝ} {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : IsRelaxedDDCSFeasible N Sig_i Sig_f (noiseCov D) X₀ X₁ Ξ₀ Sig S Y)
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) (hSig : ∀ k : Fin N, (Sig k.1).PosDef) :
    actualCovTraj A B D N Sig_i (fun k ↦ U₀ * (S k * (Sig k.1)⁻¹)) N ≤ Sig_f := by
  rw [← ddcsEq₂_eq_zero_iff.mp hFeas.2.1]
  exact hFeas.actualCovTraj_le hX₁ hSig N le_rfl
/-- **Actual closed-loop covariance cost upper bound**: for any feasible solution `(Sig, S, Y)` of
`IsRelaxedDDCSFeasible` with positive definite `Sig k.1`, positive semidefinite stage weights
`Q k` and `R k`, and true data dynamics $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$, the actual
closed-loop covariance cost under the recovered gains `K k = U₀ * (S k * (Sig k.1)⁻¹)` is
bounded above by `relaxedCovCost N Q R U₀ Sig Y`. -/
theorem IsRelaxedDDCSFeasible.actualCovCost_le_relaxedCovCost [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype d] {T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ}
    {N : ℕ} {Q : Fin N → Matrix n n ℝ} {R : Fin N → Matrix m m ℝ}
    {Sig_i Sig_f : Matrix n n ℝ} {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : IsRelaxedDDCSFeasible N Sig_i Sig_f (noiseCov D) X₀ X₁ Ξ₀ Sig S Y)
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) (hSig : ∀ k : Fin N, (Sig k.1).PosDef)
    (hQ : ∀ k : Fin N, (Q k).PosSemidef) (hR : ∀ k : Fin N, (R k).PosSemidef) :
    covCost N Q R (actualCovTraj A B D N Sig_i (fun k ↦ U₀ * (S k * (Sig k.1)⁻¹)))
        (fun k ↦ U₀ * (S k * (Sig k.1)⁻¹)) ≤
      relaxedCovCost N Q R U₀ Sig Y := by
  have hTraj := hFeas.actualCovTraj_le hX₁ hSig
  have hCost := (covCost_le_relaxedCovCost_of_feasible Q R hX₁ hFeas hSig hR).2.2
  exact le_trans (covCost_mono_sig hQ hR (fun k ↦ hTraj k.1 (le_of_lt k.2)) _) hCost
/-- Linearity of `ddcsLMI₁` in `(Sig_k, S_k, Y_k)`. -/
theorem ddcsLMI₁_smul_add {T : ℕ} (a b : ℝ) (Sig₁ Sig₂ : Matrix n n ℝ)
    (S₁ S₂ : Matrix (Fin T) n ℝ) (Y₁ Y₂ : Matrix (Fin T) (Fin T) ℝ) :
    ddcsLMI₁ (a • Sig₁ + b • Sig₂) (a • S₁ + b • S₂) (a • Y₁ + b • Y₂) =
      a • ddcsLMI₁ Sig₁ S₁ Y₁ + b • ddcsLMI₁ Sig₂ S₂ Y₂ := by
  ext (i | i) (j | j) <;> simp [ddcsLMI₁_def]
/-- Linearity of `ddcsLMI₂` in `(Sig_next, S_k, Sig_k)` for affine combinations `a + b = 1`. -/
theorem ddcsLMI₂_smul_add {T : ℕ} {a b : ℝ} (hab : a + b = 1)
    (Sig_next₁ Sig_next₂ Sig_ξ : Matrix n n ℝ) (X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S₁ S₂ : Matrix (Fin T) n ℝ) (Sig₁ Sig₂ : Matrix n n ℝ) :
    ddcsLMI₂ (a • Sig_next₁ + b • Sig_next₂) Sig_ξ X₁ Ξ₀ (a • S₁ + b • S₂) (a • Sig₁ + b • Sig₂) =
      a • ddcsLMI₂ Sig_next₁ Sig_ξ X₁ Ξ₀ S₁ Sig₁ + b • ddcsLMI₂ Sig_next₂ Sig_ξ X₁ Ξ₀ S₂ Sig₂ := by
  have hξ : Sig_ξ = a • Sig_ξ + b • Sig_ξ := by rw [← add_smul, hab, one_smul]
  have h11 : a • Sig_next₁ + b • Sig_next₂ - Sig_ξ =
      a • (Sig_next₁ - Sig_ξ) + b • (Sig_next₂ - Sig_ξ) := by
    nth_rw 1 [hξ]; simp only [smul_sub]; abel
  ext (i | i) (j | j)
  · simpa [ddcsLMI₂_def] using congrFun (congrFun h11 i) j
  · simp [ddcsLMI₂_def, Matrix.mul_add, Matrix.mul_smul]
  · simp [ddcsLMI₂_def, Matrix.add_mul, Matrix.smul_mul]
  · simp [ddcsLMI₂_def]
/-- Linearity of `ddcsEq₁` in `(Sig_k, S_k)`. -/
theorem ddcsEq₁_smul_add {T : ℕ} (a b : ℝ) (Sig₁ Sig₂ : Matrix n n ℝ)
    (X₀ : Matrix n (Fin T) ℝ) (S₁ S₂ : Matrix (Fin T) n ℝ) :
    ddcsEq₁ (a • Sig₁ + b • Sig₂) X₀ (a • S₁ + b • S₂) =
      a • ddcsEq₁ Sig₁ X₀ S₁ + b • ddcsEq₁ Sig₂ X₀ S₂ := by
  simp only [ddcsEq₁_def, Matrix.mul_add, Matrix.mul_smul, smul_sub]; abel
/-- The feasible set of the relaxed data-driven covariance steering SDP is convex. -/
theorem convex_setOf_isRelaxedDDCSFeasible {T : ℕ} (N : ℕ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    Convex ℝ {p : (ℕ → Matrix n n ℝ) × (Fin N → Matrix (Fin T) n ℝ) ×
        (Fin N → Matrix (Fin T) (Fin T) ℝ) |
      IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ₀ p.1 p.2.1 p.2.2} := by
  rintro ⟨Sig₁, S₁, Y₁⟩ ⟨h1_0, h1_N, h1_k⟩ ⟨Sig₂, S₂, Y₂⟩ ⟨h2_0, h2_N, h2_k⟩ a b ha hb hab
  dsimp only at h1_0 h1_N h1_k h2_0 h2_N h2_k
  refine ⟨?_, ?_, fun k ↦ ⟨?_, ?_, ?_⟩⟩
  · change a • Sig₁ 0 + b • Sig₂ 0 = Sig_i; rw [h1_0, h2_0, ← add_smul, hab, one_smul]
  · rw [ddcsEq₂_eq_zero_iff]; change a • Sig₁ N + b • Sig₂ N = Sig_f
    rw [ddcsEq₂_eq_zero_iff.mp h1_N, ddcsEq₂_eq_zero_iff.mp h2_N, ← add_smul, hab, one_smul]
  · change (ddcsLMI₁ (a • Sig₁ k.1 + b • Sig₂ k.1) (a • S₁ k + b • S₂ k)
      (a • Y₁ k + b • Y₂ k)).PosSemidef
    rw [ddcsLMI₁_smul_add]; exact ((h1_k k).1.smul ha).add ((h2_k k).1.smul hb)
  · change (ddcsLMI₂ (a • Sig₁ (k.1 + 1) + b • Sig₂ (k.1 + 1)) Sig_ξ X₁ Ξ₀
      (a • S₁ k + b • S₂ k) (a • Sig₁ k.1 + b • Sig₂ k.1)).PosSemidef
    rw [ddcsLMI₂_smul_add hab]; exact ((h1_k k).2.1.smul ha).add ((h2_k k).2.1.smul hb)
  · change ddcsEq₁ (a • Sig₁ k.1 + b • Sig₂ k.1) X₀ (a • S₁ k + b • S₂ k) = 0
    rw [ddcsEq₁_smul_add, (h1_k k).2.2, (h2_k k).2.2, smul_zero, smul_zero, add_zero]
/-- Linearity of `relaxedCovCost` in `(Sig, Y)`. -/
theorem relaxedCovCost_smul_add [Fintype n] [Fintype m] {T : ℕ} (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ) (U₀ : Matrix m (Fin T) ℝ) (a b : ℝ)
    (Sig₁ Sig₂ : ℕ → Matrix n n ℝ) (Y₁ Y₂ : Fin N → Matrix (Fin T) (Fin T) ℝ) :
    relaxedCovCost N Q R U₀ (a • Sig₁ + b • Sig₂) (a • Y₁ + b • Y₂) =
      a * relaxedCovCost N Q R U₀ Sig₁ Y₁ + b * relaxedCovCost N Q R U₀ Sig₂ Y₂ := by
  simp only [relaxedCovCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (Q k * (a • Sig₁ k.1 + b • Sig₂ k.1)).trace +
      (R k * U₀ * (a • Y₁ k + b • Y₂ k) * U₀ᵀ).trace = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
/-- The relaxed SDP cost `relaxedCovCost` is convex on `(Sig, Y)`. -/
theorem convexOn_relaxedCovCost [Fintype n] [Fintype m] {T : ℕ} (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ) (U₀ : Matrix m (Fin T) ℝ) :
    ConvexOn ℝ Set.univ
      (fun p : (ℕ → Matrix n n ℝ) × (Fin N → Matrix (Fin T) (Fin T) ℝ) ↦
        relaxedCovCost N Q R U₀ p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨Sig₁, Y₁⟩ - ⟨Sig₂, Y₂⟩ - a b _ _ _
  exact le_of_eq (relaxedCovCost_smul_add N Q R U₀ a b Sig₁ Sig₂ Y₁ Y₂)
end DirectDataDrivenCS

/-! ### Subsection 3.2: Indirect Data-Driven Mean Steering -/

section IndirectDataDrivenMS
variable {n m : Type*} [Fintype n] [Fintype m]
/-- Data-driven open-loop system matrix
$F(\Xi_{0,T}) = (X_{1,T} - \Xi_{0,T}) \begin{bmatrix} U_{0,T} \\ X_{0,T} \end{bmatrix}^\dagger$. -/
def meanDataMatrix {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    Matrix n (m ⊕ n) ℝ := (X₁ - Ξ₀) * (Matrix.fromRows U₀ X₀).pinv
/-- Definitional expansion of `meanDataMatrix`. -/
theorem meanDataMatrix_def {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    meanDataMatrix U₀ X₀ X₁ Ξ₀ = (X₁ - Ξ₀) * (Matrix.fromRows U₀ X₀).pinv := rfl
/-- Left block $F_v(\Xi_{0,T}) \in \mathbb{R}^{n \times m}$ of `meanDataMatrix`. -/
def meanDataMatrixV {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    Matrix n m ℝ := (meanDataMatrix U₀ X₀ X₁ Ξ₀).submatrix id Sum.inl
/-- Definitional expansion of `meanDataMatrixV`. -/
theorem meanDataMatrixV_def {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    meanDataMatrixV U₀ X₀ X₁ Ξ₀ = (meanDataMatrix U₀ X₀ X₁ Ξ₀).submatrix id Sum.inl := rfl
@[simp, grind =] theorem meanDataMatrixV_apply {T : ℕ} (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (i : n) (j : m) :
    meanDataMatrixV U₀ X₀ X₁ Ξ₀ i j = meanDataMatrix U₀ X₀ X₁ Ξ₀ i (Sum.inl j) := rfl
/-- Right block $F_\mu(\Xi_{0,T}) \in \mathbb{R}^{n \times n}$ of `meanDataMatrix`. -/
def meanDataMatrixMu {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    Matrix n n ℝ := (meanDataMatrix U₀ X₀ X₁ Ξ₀).submatrix id Sum.inr
/-- Definitional expansion of `meanDataMatrixMu`. -/
theorem meanDataMatrixMu_def {T : ℕ} (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    meanDataMatrixMu U₀ X₀ X₁ Ξ₀ = (meanDataMatrix U₀ X₀ X₁ Ξ₀).submatrix id Sum.inr := rfl
@[simp, grind =] theorem meanDataMatrixMu_apply {T : ℕ} (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (i j : n) :
    meanDataMatrixMu U₀ X₀ X₁ Ξ₀ i j = meanDataMatrix U₀ X₀ X₁ Ξ₀ i (Sum.inr j) := rfl
/-- Column-partition decomposition $F = [F_v(\Xi_{0,T}) \ \ F_\mu(\Xi_{0,T})]$. -/
theorem meanDataMatrix_eq_fromCols {T : ℕ}
    (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    meanDataMatrix U₀ X₀ X₁ Ξ₀ =
      Matrix.fromCols (meanDataMatrixV U₀ X₀ X₁ Ξ₀) (meanDataMatrixMu U₀ X₀ X₁ Ξ₀) := by
  ext i (j | j) <;> rfl
/-- Matrix-vector product of `Matrix.fromCols B A` with `Sum.elim v_k mean_k`. -/
theorem fromCols_mulVec_sumElim (B : Matrix n m ℝ) (A : Matrix n n ℝ)
    (v_k : m → ℝ) (mean_k : n → ℝ) :
    Matrix.fromCols B A *ᵥ Sum.elim v_k mean_k = A *ᵥ mean_k + B *ᵥ v_k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, add_comm]
/-- Action of `meanDataMatrix` on `Sum.elim v_k mean_k`. -/
theorem meanDataMatrix_mulVec_sumElim {T : ℕ}
    (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (v_k : m → ℝ) (mean_k : n → ℝ) :
    meanDataMatrix U₀ X₀ X₁ Ξ₀ *ᵥ Sum.elim v_k mean_k =
      meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ mean_k + meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ v_k := by
  rw [meanDataMatrix_eq_fromCols, fromCols_mulVec_sumElim]
/-- Under `HasFullRowRankData U₀ X₀` and $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$,
`meanDataMatrix U₀ X₀ X₁ Ξ₀ = Matrix.fromCols B A`. -/
theorem HasFullRowRankData.meanDataMatrix_eq_fromCols {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) :
    meanDataMatrix U₀ X₀ X₁ Ξ₀ = Matrix.fromCols B A := by
  classical rw [meanDataMatrix_def, data_sub_noise_eq_fromCols_mul_fromRows A B U₀ X₀ X₁ Ξ₀ hX₁,
    Matrix.mul_assoc, hRank.fromRows_mul_pinv, Matrix.mul_one]
/-- Under `HasFullRowRankData U₀ X₀` and $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$,
`meanDataMatrixV U₀ X₀ X₁ Ξ₀ = B`. -/
theorem HasFullRowRankData.meanDataMatrixV_eq {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) :
    meanDataMatrixV U₀ X₀ X₁ Ξ₀ = B := by
  ext i j; rw [meanDataMatrixV_apply, hRank.meanDataMatrix_eq_fromCols A B X₁ Ξ₀ hX₁,
    Matrix.fromCols_apply_inl]
/-- Under `HasFullRowRankData U₀ X₀` and $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$,
`meanDataMatrixMu U₀ X₀ X₁ Ξ₀ = A`. -/
theorem HasFullRowRankData.meanDataMatrixMu_eq {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀) :
    meanDataMatrixMu U₀ X₀ X₁ Ξ₀ = A := by
  ext i j; rw [meanDataMatrixMu_apply, hRank.meanDataMatrix_eq_fromCols A B X₁ Ξ₀ hX₁,
    Matrix.fromCols_apply_inr]
/-- **Data-driven representation of the open-loop mean dynamics**: under `HasFullRowRankData U₀ X₀`
and $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$,
$A \mu_k + B v_k = (X_{1,T} - \Xi_{0,T}) \begin{bmatrix} U_{0,T} \\ X_{0,T} \end{bmatrix}^\dagger
\begin{bmatrix} v_k \\ \mu_k \end{bmatrix}$. -/
theorem HasFullRowRankData.meanNext_eq_data_pinv_mulVec {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    (mean_k : n → ℝ) (v_k : m → ℝ) :
    meanNext A B mean_k v_k =
      ((X₁ - Ξ₀) * (Matrix.fromRows U₀ X₀).pinv) *ᵥ Sum.elim v_k mean_k := by
  rw [← meanDataMatrix_def, hRank.meanDataMatrix_eq_fromCols A B X₁ Ξ₀ hX₁,
    fromCols_mulVec_sumElim, meanNext_def]
/-- Equivalence between $\mu_{k+1} = A \mu_k + B v_k$ and the data-driven pseudoinverse formula. -/
theorem HasFullRowRankData.mean_step_iff_data_pinv_mulVec {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    (mean_next mean_k : n → ℝ) (v_k : m → ℝ) :
    mean_next = meanNext A B mean_k v_k ↔
      mean_next = ((X₁ - Ξ₀) * (Matrix.fromRows U₀ X₀).pinv) *ᵥ Sum.elim v_k mean_k := by
  rw [hRank.meanNext_eq_data_pinv_mulVec A B X₁ Ξ₀ hX₁ mean_k v_k]
/-- Equivalence between $F_\mu(\Xi_{0,T}) \mu_k + F_v(\Xi_{0,T}) v_k - \mu_{k+1} = 0$ and
$\mu_{k+1} = A \mu_k + B v_k$. -/
theorem HasFullRowRankData.meanProblem_eqConstraint_iff {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    (mean_next mean_k : n → ℝ) (v_k : m → ℝ) :
    meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ mean_k +
        meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ v_k - mean_next = 0 ↔
      mean_next = meanNext A B mean_k v_k := by
  rw [hRank.meanDataMatrixMu_eq A B X₁ Ξ₀ hX₁, hRank.meanDataMatrixV_eq A B X₁ Ξ₀ hX₁,
    sub_eq_zero, eq_comm, meanNext_def]
/-- Feasibility predicate for the indirect data-driven mean steering convex program. -/
def IsDataDrivenMeanFeasible {T : ℕ} (N : ℕ) (μ_i μ_f : n → ℝ)
    (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) : Prop :=
  mean 0 = μ_i ∧ mean N - μ_f = 0 ∧
    ∀ k : Fin N,
      meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ mean k.1 +
        meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ v k - mean (k.1 + 1) = 0
/-- Definitional expansion of `IsDataDrivenMeanFeasible`. -/
theorem isDataDrivenMeanFeasible_def {T : ℕ} (N : ℕ) (μ_i μ_f : n → ℝ)
    (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    IsDataDrivenMeanFeasible N μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v ↔
      mean 0 = μ_i ∧ mean N - μ_f = 0 ∧
        ∀ k : Fin N,
          meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ mean k.1 +
            meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ v k - mean (k.1 + 1) = 0 := Iff.rfl
/-- Under `HasFullRowRankData U₀ X₀` and $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$,
`IsDataDrivenMeanFeasible` is equivalent to `IsMeanSteeringFeasible A B N μ_i μ_f mean v`. -/
theorem HasFullRowRankData.isDataDrivenMeanFeasible_iff {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    (N : ℕ) (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    IsDataDrivenMeanFeasible N μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v ↔
      IsMeanSteeringFeasible A B N μ_i μ_f mean v := by
  rw [isDataDrivenMeanFeasible_def, isMeanSteeringFeasible_iff, isMeanTrajectory_iff,
    isMeanBoundary_iff, sub_eq_zero]
  simp_rw [hRank.meanProblem_eqConstraint_iff A B X₁ Ξ₀ hX₁]; tauto
/-- Optimality predicate for the indirect data-driven mean steering convex program. -/
def IsDataDrivenMeanOptimal {T : ℕ} (N : ℕ) (Q : Fin N → Matrix n n ℝ)
    (R : Fin N → Matrix m m ℝ) (μ_i μ_f : n → ℝ) (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) : Prop :=
  IsDataDrivenMeanFeasible N μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v ∧
    ∀ (mean' : ℕ → n → ℝ) (v' : Fin N → m → ℝ),
      IsDataDrivenMeanFeasible N μ_i μ_f U₀ X₀ X₁ Ξ₀ mean' v' →
        meanCost N Q R mean v ≤ meanCost N Q R mean' v'
/-- Definitional expansion of `IsDataDrivenMeanOptimal`. -/
theorem isDataDrivenMeanOptimal_def {T : ℕ} (N : ℕ) (Q : Fin N → Matrix n n ℝ)
    (R : Fin N → Matrix m m ℝ) (μ_i μ_f : n → ℝ) (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    IsDataDrivenMeanOptimal N Q R μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v ↔
      IsDataDrivenMeanFeasible N μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v ∧
        ∀ (mean' : ℕ → n → ℝ) (v' : Fin N → m → ℝ),
          IsDataDrivenMeanFeasible N μ_i μ_f U₀ X₀ X₁ Ξ₀ mean' v' →
            meanCost N Q R mean v ≤ meanCost N Q R mean' v' := Iff.rfl
/-- **Global optimality equivalence for indirect data-driven mean steering**: under
`HasFullRowRankData U₀ X₀` and $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$, a pair `(mean, v)`
is globally optimal for the indirect data-driven mean steering convex program if and only if it
is globally optimal for the model-based mean steering problem `IsMeanSteeringOptimal`. -/
theorem HasFullRowRankData.isDataDrivenMeanOptimal_iff {T : ℕ}
    {U₀ : Matrix m (Fin T) ℝ} {X₀ : Matrix n (Fin T) ℝ}
    (hRank : HasFullRowRankData U₀ X₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X₁ Ξ₀ : Matrix n (Fin T) ℝ) (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    (N : ℕ) (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    IsDataDrivenMeanOptimal N Q R μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v ↔
      IsMeanSteeringOptimal A B N Q R μ_i μ_f mean v := by
  rw [isDataDrivenMeanOptimal_def, isMeanSteeringOptimal_def]
  simp_rw [hRank.isDataDrivenMeanFeasible_iff A B X₁ Ξ₀ hX₁]
/-- The feasible set of the indirect data-driven mean steering problem is convex. -/
theorem convex_setOf_isDataDrivenMeanFeasible {T : ℕ} (N : ℕ) (μ_i μ_f : n → ℝ)
    (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    Convex ℝ {p : (ℕ → n → ℝ) × (Fin N → m → ℝ) |
      IsDataDrivenMeanFeasible N μ_i μ_f U₀ X₀ X₁ Ξ₀ p.1 p.2} := by
  rintro ⟨mean₁, v₁⟩ ⟨h1_0, h1_N, h1_k⟩ ⟨mean₂, v₂⟩ ⟨h2_0, h2_N, h2_k⟩ a b _ _ hab
  dsimp only at h1_0 h1_N h1_k h2_0 h2_N h2_k
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · change a • mean₁ 0 + b • mean₂ 0 = μ_i; rw [h1_0, h2_0, ← add_smul, hab, one_smul]
  · rw [sub_eq_zero]; change a • mean₁ N + b • mean₂ N = μ_f
    rw [sub_eq_zero.mp h1_N, sub_eq_zero.mp h2_N, ← add_smul, hab, one_smul]
  · change meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ (a • mean₁ k.1 + b • mean₂ k.1) +
        meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ (a • v₁ k + b • v₂ k) -
        (a • mean₁ (k.1 + 1) + b • mean₂ (k.1 + 1)) = 0
    have hEq : meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ (a • mean₁ k.1 + b • mean₂ k.1) +
          meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ (a • v₁ k + b • v₂ k) -
          (a • mean₁ (k.1 + 1) + b • mean₂ (k.1 + 1)) =
        a • (meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ mean₁ k.1 +
          meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ v₁ k - mean₁ (k.1 + 1)) +
        b • (meanDataMatrixMu U₀ X₀ X₁ Ξ₀ *ᵥ mean₂ k.1 +
          meanDataMatrixV U₀ X₀ X₁ Ξ₀ *ᵥ v₂ k - mean₂ (k.1 + 1)) := by
      simp only [mulVec_add, mulVec_smul, smul_add, smul_sub]; abel
    rw [hEq, h1_k k, h2_k k, smul_zero, smul_zero, add_zero]
/-- When all `Q k` and `R k` are positive semidefinite, `meanCost N Q R` is jointly convex. -/
theorem convexOn_meanCost (N : ℕ) {Q : Fin N → Matrix n n ℝ} {R : Fin N → Matrix m m ℝ}
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun p : (ℕ → n → ℝ) × (Fin N → m → ℝ) ↦ meanCost N Q R p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩; rintro ⟨mean₁, v₁⟩ - ⟨mean₂, v₂⟩ - a b ha hb hab
  simp only [meanCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hQk := quad_convex_combination_le (hQ k) (mean₁ k.1) (mean₂ k.1) ha hb hab
  have hRk := quad_convex_combination_le (hR k) (v₁ k) (v₂ k) ha hb hab
  change (a • mean₁ k.1 + b • mean₂ k.1) ⬝ᵥ Q k *ᵥ (a • mean₁ k.1 + b • mean₂ k.1) +
      (a • v₁ k + b • v₂ k) ⬝ᵥ R k *ᵥ (a • v₁ k + b • v₂ k) ≤ _; linarith
end IndirectDataDrivenMS

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

section NonVacuityWitnesses
/-- Concrete `Fin 2` input-state data witness satisfying `HasFullRowRankData`,
`IsGainParameterized`, `IsCovSteeringFeasible`, `IsRelaxedDDCSFeasible`, and
`IsDataDrivenMeanFeasible` with positive definite state covariances. -/
theorem exists_dataDrivenSteering_witness_fin_two :
    ∃ (A B D : Matrix (Fin 2) (Fin 2) ℝ) (U₀ X₀ X₁ Ξ₀ : Matrix (Fin 2) (Fin 4) ℝ)
      (Sig : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (G S : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (Y : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ)
      (mean : ℕ → Fin 2 → ℝ) (v : Fin 1 → Fin 2 → ℝ),
      X₁ = A * X₀ + B * U₀ + Ξ₀ ∧ HasFullRowRankData U₀ X₀ ∧
      (∀ k : Fin 1, (Sig k.1).PosDef) ∧ (∀ k : Fin 1, IsGainParameterized U₀ X₀ (K k) (G k)) ∧
      IsCovSteeringFeasible A B D 1 1 2 Sig K ∧
      IsRelaxedDDCSFeasible 1 1 2 (noiseCov D) X₀ X₁ Ξ₀ Sig S Y ∧
      IsDataDrivenMeanFeasible 1 0 0 U₀ X₀ X₁ Ξ₀ mean v := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let U₀ : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) (e (Sum.inl i)) j
  let X₀ : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) (e (Sum.inr i)) j
  have hW : Matrix.fromRows U₀ X₀ = (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix e (Equiv.refl _) := by
    ext (i | i) j <;> rfl
  have hWH : ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix e (Equiv.refl _))ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix (Equiv.refl _) e := by
    rw [conjTranspose_eq_transpose_of_trivial]; ext i j; simp [Matrix.one_apply, eq_comm]
  have hGram : Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᴴ = 1 := by
    rw [hW, hWH, Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  have hUnit : IsUnit (Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᴴ) :=
    hGram.symm ▸ isUnit_one
  have hRank : HasFullRowRankData U₀ X₀ :=
    (hasFullRowRankData_iff_rank_eq_card U₀ X₀).mpr
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mp hUnit)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1; let Ξ₀ : Matrix (Fin 2) (Fin 4) ℝ := 0
  let X₁ : Matrix (Fin 2) (Fin 4) ℝ := A * X₀ + B * U₀ + Ξ₀
  let Sig : ℕ → Matrix (Fin 2) (Fin 2) ℝ | 0 => 1 | _ + 1 => 2
  let K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let G : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ :=
    fun k ↦ (Matrix.fromRows U₀ X₀).pinv * Matrix.fromRows (K k) 1
  have hG : ∀ k : Fin 1, IsGainParameterized U₀ X₀ (K k) (G k) :=
    fun k ↦ hRank.isGainParameterized_pinv_mul (K k)
  have hSig : ∀ k : Fin 1, (Sig k.1).PosDef := by
    intro ⟨k, hk⟩; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0; exact Matrix.PosDef.one
  have hCovFeas : IsCovSteeringFeasible A B D 1 1 2 Sig K := by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, ⟨rfl, rfl⟩⟩; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    change (2 : Matrix (Fin 2) (Fin 2) ℝ) = covNext 1 1 1 1 0
    simp [covNext_def, noiseCov_def, one_add_one_eq_two]
  have hRelaxed := (relaxed_ddcs_of_covSteering (fun _ ↦ 1) (fun _ ↦ 1)
    (rfl : X₁ = A * X₀ + B * U₀ + Ξ₀) hCovFeas hSig hG).1
  have hMeanFeas : IsDataDrivenMeanFeasible 1 0 0 U₀ X₀ X₁ Ξ₀ (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨rfl, sub_self 0, fun _ ↦ ?_⟩; simp only [mulVec_zero, add_zero, sub_zero]
  exact ⟨A, B, D, U₀, X₀, X₁, Ξ₀, Sig, K, G,
    fun k ↦ G k * Sig k.1, fun k ↦ (G k * Sig k.1) * (Sig k.1)⁻¹ * (G k * Sig k.1)ᵀ,
    fun _ ↦ 0, fun _ ↦ 0, rfl, hRank, hSig, hG, hCovFeas, hRelaxed, hMeanFeas⟩
end NonVacuityWitnesses
end Papers.arxiv_2312_05833
end
