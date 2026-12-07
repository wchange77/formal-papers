module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02777.RobustMeanSteering
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

/-!
# Perturbation Expansion, SLS Cost, and Tractable Convex SLS (`arXiv:2408.02777v1`)

This module formalizes the perturbation expansion, SLS quadratic cost reformulation, Appendix G
norm bounds, and tractable convex SLS sufficiency theorem of Joshua Pilipovsky and Panagiotis
Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"* (`arXiv:2408.02777v1`,
`main_revision_v2.tex`, lines 1324–1464 and 2626–2731) under
standard Lean axioms:

1. **Perturbation expansion and nilpotent Neumann series**: partition vanishing
   `slsRowZero_slsPerturbLambda`, strict block-lower triangularity and nilpotency
   (`pow_slsRowTail_mul_slsColTail_eq_zero`, `pow_slsColTail_mul_slsRowTail_eq_zero`), finite
   Neumann expansion (`one_sub_slsColTail_mul_slsRowTail_inv`), true-model perturbation identity
   (`sls_true_model_perturbation`), Woodbury identity (`sls_woodbury_expansion`), and closed-loop
   initial-mean expansion (`sls_closedLoop_expansion_initVec`).
2. **SLS quadratic cost reformulation**: `slsCostQ`, `slsCostR`, `slsCostM`, `slsReducedObjective`,
   `rddmsNominalCost_eq_sls_intermediate`, `rddmsNominalCost_eq_sls_cost`, and
   `slsFullObjective_le_iff_slsReducedObjective_le`.
3. **Appendix G and tractable convex SLS**: `sls_neumann_perturbation_eq`,
   `sls_row_perturbation_le`, `sls_hyperparameter_scaling_bounds`, `robust_control_sls_sum`,
   `robust_control_sls`, and `robust_control_sls_rddmsFeasible`.
4. **Non-vacuity witness**: `exists_robust_control_sls_fin_two_witness` on `Fin 2`.

## Main declarations

- `Papers.arxiv_2408_02777.slsRowZero_slsPerturbLambda`,
  `Papers.arxiv_2408_02777.mul_slsPerturbLambda_eq_tail`,
  `Papers.arxiv_2408_02777.isStrictBlockLowerTriangular_slsPerturbLambda_mul`,
  `Papers.arxiv_2408_02777.isStrictBlockLowerTriangular_slsRowTail_mul_slsColTail`,
  `Papers.arxiv_2408_02777.pow_slsRowTail_mul_slsColTail_eq_zero`,
  `Papers.arxiv_2408_02777.pow_slsColTail_mul_slsRowTail_eq_zero`,
  `Papers.arxiv_2408_02777.one_sub_slsColTail_mul_slsRowTail_inv`,
  `Papers.arxiv_2408_02777.sls_true_model_perturbation`,
  `Papers.arxiv_2408_02777.sls_woodbury_expansion`,
  `Papers.arxiv_2408_02777.sls_closedLoop_expansion_initVec`.
- `Papers.arxiv_2408_02777.slsCostQ`, `Papers.arxiv_2408_02777.slsCostR`,
  `Papers.arxiv_2408_02777.slsCostM`, `Papers.arxiv_2408_02777.slsReducedObjective`,
  `Papers.arxiv_2408_02777.rddmsNominalCost_eq_sls_intermediate`,
  `Papers.arxiv_2408_02777.rddmsNominalCost_eq_sls_cost`,
  `Papers.arxiv_2408_02777.slsFullObjective_le_iff_slsReducedObjective_le`.
- `Papers.arxiv_2408_02777.sls_neumann_perturbation_eq`,
  `Papers.arxiv_2408_02777.sls_row_perturbation_le`,
  `Papers.arxiv_2408_02777.sls_hyperparameter_scaling_bounds`,
  `Papers.arxiv_2408_02777.robust_control_sls_sum`,
  `Papers.arxiv_2408_02777.robust_control_sls`,
  `Papers.arxiv_2408_02777.robust_control_sls_rddmsFeasible`,
  `Papers.arxiv_2408_02777.exists_robust_control_sls_fin_two_witness`.

## Source correspondence

Corresponds to `main_revision_v2.tex`, Section 6.2 (lines
1324–1464) and Appendix `\label{AppG}` (lines 2626–2731):
- Perturbed system response and Woodbury identity (`\label{eq:SLS_expansion}`, lines 1324–1400):
  `sls_true_model_perturbation`, `sls_woodbury_expansion`, `sls_closedLoop_expansion_initVec`.
- Quadratic objective reformulation: `slsCostQ`, `slsCostR`, `slsCostM`, `slsReducedObjective`,
  `rddmsNominalCost_eq_sls_intermediate`, `rddmsNominalCost_eq_sls_cost`,
  `slsFullObjective_le_iff_slsReducedObjective_le`.
- Theorem `\label{thm:robust_control_SLS}`: `robust_control_sls_sum`, `robust_control_sls`,
  `robust_control_sls_rddmsFeasible`, `exists_robust_control_sls_fin_two_witness`.
- Appendix `\label{AppG}`: `slsRowZero_slsPerturbLambda`,
  `mul_slsPerturbLambda_eq_tail`, `isStrictBlockLowerTriangular_slsPerturbLambda_mul`,
  `isStrictBlockLowerTriangular_slsRowTail_mul_slsColTail`,
  `pow_slsRowTail_mul_slsColTail_eq_zero`, `pow_slsColTail_mul_slsRowTail_eq_zero`,
  `one_sub_slsColTail_mul_slsRowTail_inv`, `sls_neumann_perturbation_eq`,
  `sls_row_perturbation_le`, `sls_hyperparameter_scaling_bounds`.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### 3. Perturbation Expansion, SLS Cost, Appendix G, and Tractable Convex SLS -/

section
variable {n m N : ℕ}

/-- Row block $0$ of `slsPerturbLambda` vanishes: $\Lambda^0 = 0$. -/
@[simp] theorem slsRowZero_slsPerturbLambda (ΔA : Matrix (Fin n) (Fin n) ℝ)
    (ΔB : Matrix (Fin n) (Fin m) ℝ) : slsRowZero (slsPerturbLambda N ΔA ΔB) = 0 := by
  ext i (q | q) <;> simp [slsRowZero_apply, slsPerturbLambda_def]

/-- Partition simplification $\bar{\Phi} \Lambda = \bar{\Phi}^{\tilde{w}} \Lambda^{\tilde{w}}$. -/
theorem mul_slsPerturbLambda_eq_tail {R_idx : Type*}
    (Φbar : Matrix R_idx (Fin (N + 1) × Fin n) ℝ)
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ) :
    Φbar * slsPerturbLambda N ΔA ΔB = slsColTail Φbar * slsRowTail (slsPerturbLambda N ΔA ΔB) := by
  rw [slsCol_mul_slsRow_decomp, slsRowZero_slsPerturbLambda, Matrix.mul_zero, zero_add]

/-- Strictly block-lower triangularity of $\Lambda \bar{\Phi}$. -/
theorem isStrictBlockLowerTriangular_slsPerturbLambda_mul
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular) :
    (slsPerturbLambda N ΔA ΔB * Matrix.fromRows Φx Φu).IsStrictBlockLowerTriangular := by
  rw [slsPerturbLambda_def, Matrix.fromCols_mul_fromRows, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_add]
  exact (isStrictBlockLowerTriangular_slsDownshift N n).mul_left
    (((isBlockLowerTriangular_slsLiftState N ΔA).mul hΦx).add
      ((isBlockLowerTriangular_slsLiftInput N ΔB).mul hΦu))

private lemma isStrictBLT_slsRowTail_lift_mul_slsColTail {d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    {Φ : Matrix (Fin (N + 1) × Fin d) (Fin (N + 1) × Fin n) ℝ} (hΦ : Φ.IsBlockLowerTriangular) :
    (slsRowTail (slsDownshift N n * slsLiftInput N M) *
      slsColTail Φ).IsStrictBlockLowerTriangular := fun t τ i j hle ↦ by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  simp only [slsRowTail_apply, slsDownshift_mul_slsLiftInput_apply, Fin.val_succ,
    Nat.add_right_cancel_iff, slsColTail_apply]
  by_cases hts : t.val = s.val
  · rw [hΦ s τ.succ l j (Fin.lt_def.mpr (by rw [Fin.val_succ]; have := Fin.le_def.mp hle; omega)),
      mul_zero]
  · simp [hts]

/-- Strictly block-lower triangularity of $\Lambda^{\tilde{w}} \bar{\Phi}^{\tilde{w}}$ on
$\mathrm{Fin}\,N \times \mathrm{Fin}\,n$. -/
theorem isStrictBlockLowerTriangular_slsRowTail_mul_slsColTail
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular) :
    (slsRowTail (slsPerturbLambda N ΔA ΔB) *
      slsColTail (Matrix.fromRows Φx Φu)).IsStrictBlockLowerTriangular := by
  rw [show slsRowTail (slsPerturbLambda N ΔA ΔB) * slsColTail (Matrix.fromRows Φx Φu) =
      slsRowTail (slsDownshift N n * slsLiftState N ΔA) * slsColTail Φx +
        slsRowTail (slsDownshift N n * slsLiftInput N ΔB) * slsColTail Φu by
    ext p q; simp [slsPerturbLambda_def, Matrix.mul_apply, Fintype.sum_sum_type]]
  rw [slsLiftState_eq_slsLiftInput]
  exact (isStrictBLT_slsRowTail_lift_mul_slsColTail ΔA hΦx).add
    (isStrictBLT_slsRowTail_lift_mul_slsColTail ΔB hΦu)

/-- Nilpotency $(\Lambda^{\tilde{w}} \bar{\Phi}^{\tilde{w}})^N = 0$. -/
theorem pow_slsRowTail_mul_slsColTail_eq_zero
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular) :
    (slsRowTail (slsPerturbLambda N ΔA ΔB) * slsColTail (Matrix.fromRows Φx Φu)) ^ N = 0 :=
  (isStrictBlockLowerTriangular_slsRowTail_mul_slsColTail ΔA ΔB hΦx hΦu).pow_eq_zero

private lemma mul_pow_succ_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α β ℝ) (Y : Matrix β α ℝ) : ∀ k : ℕ, (X * Y) ^ (k + 1) = X * (Y * X) ^ k * Y
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ (X * Y) (k + 1), mul_pow_succ_eq X Y k, pow_succ (Y * X) k]
    simp only [Matrix.mul_assoc]

/-- Nilpotency $(\bar{\Phi}^{\tilde{w}} \Lambda^{\tilde{w}})^{N+1} = 0$. -/
theorem pow_slsColTail_mul_slsRowTail_eq_zero
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular) :
    (slsColTail (Matrix.fromRows Φx Φu) *
      slsRowTail (slsPerturbLambda N ΔA ΔB)) ^ (N + 1) = 0 := by
  rw [mul_pow_succ_eq, pow_slsRowTail_mul_slsColTail_eq_zero ΔA ΔB hΦx hΦu, Matrix.mul_zero,
    Matrix.zero_mul]

private lemma isUnit_and_inv_eq_of_mul_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (h : A * B = 1) : IsUnit A ∧ A⁻¹ = B := by
  have hdet : IsUnit A.det :=
    IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, h, Matrix.det_one])
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet,
    by rw [← Matrix.mul_one A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]⟩

/-- Exact finite Neumann series for $(I - \bar{\Phi}^{\tilde{w}} \Lambda^{\tilde{w}})^{-1}$ and
invertibility of $I - \bar{\Phi} \Lambda$. -/
theorem one_sub_slsColTail_mul_slsRowTail_inv
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular) :
    IsUnit (1 - Matrix.fromRows Φx Φu * slsPerturbLambda N ΔA ΔB) ∧
      IsUnit (1 - slsColTail (Matrix.fromRows Φx Φu) * slsRowTail (slsPerturbLambda N ΔA ΔB)) ∧
      (1 - slsColTail (Matrix.fromRows Φx Φu) * slsRowTail (slsPerturbLambda N ΔA ΔB))⁻¹ =
        ∑ k ∈ Finset.range (N + 1),
          (slsColTail (Matrix.fromRows Φx Φu) * slsRowTail (slsPerturbLambda N ΔA ΔB)) ^ k := by
  set M := slsColTail (Matrix.fromRows Φx Φu) * slsRowTail (slsPerturbLambda N ΔA ΔB)
  have htel : ∀ r : ℕ, (1 - M) * ∑ k ∈ Finset.range r, M ^ k = 1 - M ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
      abel
  have h := isUnit_and_inv_eq_of_mul_eq_one
    (by rw [htel (N + 1), pow_slsColTail_mul_slsRowTail_eq_zero ΔA ΔB hΦx hΦu, sub_zero])
  rw [mul_slsPerturbLambda_eq_tail]; exact ⟨h.1, h.1, h.2⟩

/-- True-model perturbation identity for $(\hat{A} + \Delta A, \hat{B} + \Delta B)$. -/
theorem sls_true_model_perturbation
    (Ahat ΔA : Matrix (Fin n) (Fin n) ℝ) (Bhat ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (hnom : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N Ahat)
      (-(slsDownshift N n * slsLiftInput N Bhat)) * Matrix.fromRows Φx Φu = 1) :
    Matrix.fromCols (1 - slsDownshift N n * slsLiftState N (Ahat + ΔA))
        (-(slsDownshift N n * slsLiftInput N (Bhat + ΔB))) * Matrix.fromRows Φx Φu =
      1 - slsPerturbLambda N ΔA ΔB * Matrix.fromRows Φx Φu ∧
      (∀ i : Fin (N + 1), slsBlock (slsPerturbLambda N ΔA ΔB * Matrix.fromRows Φx Φu) i i = 0) ∧
      Matrix.fromRows
        (slsNominalPhiX N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹))
        (slsNominalPhiU N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹)) =
        Matrix.fromRows Φx Φu * (1 - slsPerturbLambda N ΔA ΔB * Matrix.fromRows Φx Φu)⁻¹ := by
  have heq : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N (Ahat + ΔA))
      (-(slsDownshift N n * slsLiftInput N (Bhat + ΔB))) * Matrix.fromRows Φx Φu =
      1 - slsPerturbLambda N ΔA ΔB * Matrix.fromRows Φx Φu := by
    have hnom' : Φx - slsDownshift N n * slsLiftState N Ahat * Φx -
        slsDownshift N n * slsLiftInput N Bhat * Φu = 1 := by
      simpa [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul,
        ← sub_eq_add_neg] using hnom
    rw [Matrix.fromCols_mul_fromRows, slsPerturbLambda_def, Matrix.fromCols_mul_fromRows,
      Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, slsLiftState_add, slsLiftInput_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc (slsDownshift N n), ← hnom']
    simp only [Matrix.mul_assoc]; abel
  have hstrict := isStrictBlockLowerTriangular_slsPerturbLambda_mul ΔA ΔB hΦx hΦu
  have hdiag0 : ∀ i : Fin (N + 1),
      slsBlock (slsPerturbLambda N ΔA ΔB * Matrix.fromRows Φx Φu) i i = 0 :=
    fun i ↦ Matrix.ext fun r c ↦ by
      rw [slsBlock_apply, Matrix.zero_apply]; exact hstrict i i r c le_rfl
  have hu := system_response_uncertainty (Ahat + ΔA) (Bhat + ΔB)
    hstrict.isBlockLowerTriangular hΦx hΦu heq
    (fun i ↦ by rw [hdiag0 i, sub_zero]; exact isUnit_one)
  refine ⟨heq, hdiag0, ?_⟩
  rw [hu.2.2.2.2.2.1, hu.2.2.2.2.2.2]; ext (p | p) q <;> simp [Matrix.mul_apply]

/-- Push-through / Woodbury expansion
$\bar{\Phi} (I - \Lambda \bar{\Phi})^{-1} = \bar{\Phi} + \bar{\Phi} \Lambda
(I - \bar{\Phi} \Lambda)^{-1} \bar{\Phi}$. -/
theorem sls_woodbury_expansion (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular) :
    let Φbar := Matrix.fromRows Φx Φu
    let Λ := slsPerturbLambda N ΔA ΔB
    Φbar * (1 - Λ * Φbar)⁻¹ = Φbar + Φbar * Λ * (1 - Φbar * Λ)⁻¹ * Φbar := by
  intro Φbar Λ
  have hdetR : IsUnit (1 - Λ * Φbar).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isStrictBlockLowerTriangular_slsPerturbLambda_mul ΔA ΔB hΦx hΦu).isUnit_one_sub
  have hdetL : IsUnit (1 - Φbar * Λ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (one_sub_slsColTail_mul_slsRowTail_inv ΔA ΔB hΦx hΦu).1
  have hcomm : (1 - Φbar * Λ) * Φbar = Φbar * (1 - Λ * Φbar) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hpush : Φbar * (1 - Λ * Φbar)⁻¹ = (1 - Φbar * Λ)⁻¹ * Φbar := by
    rw [← Matrix.one_mul (Φbar * _)]
    nth_rw 1 [← Matrix.nonsing_inv_mul _ hdetL]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Φbar * Λ) Φbar, hcomm, Matrix.mul_assoc Φbar,
      Matrix.mul_nonsing_inv _ hdetR, Matrix.mul_one]
  have h1 : (1 - Φbar * Λ)⁻¹ = 1 + Φbar * Λ * (1 - Φbar * Λ)⁻¹ :=
    eq_add_of_sub_eq (by
      simpa [Matrix.sub_mul, Matrix.one_mul] using Matrix.mul_nonsing_inv (1 - Φbar * Λ) hdetL)
  rw [hpush]; conv_lhs => rw [h1]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (Φbar * Λ)]

/-- Closed-loop trajectory expansion on $\tilde{w} = [\mu_0; 0]$. -/
theorem sls_closedLoop_expansion_initVec
    (Ahat ΔA : Matrix (Fin n) (Fin n) ℝ) (Bhat ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (hnom : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N Ahat)
      (-(slsDownshift N n * slsLiftInput N Bhat)) * Matrix.fromRows Φx Φu = 1)
    (μ₀ : Fin n → ℝ) :
    let Φbar := Matrix.fromRows Φx Φu
    let Λ := slsPerturbLambda N ΔA ΔB
    Sum.elim
      (slsNominalPhiX N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀)
      (slsNominalPhiU N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀) =
      slsColZero Φbar *ᵥ μ₀ + (Φbar * Λ * (1 - Φbar * Λ)⁻¹) *ᵥ (slsColZero Φbar *ᵥ μ₀) := by
  intro Φbar Λ
  have hpert := sls_true_model_perturbation Ahat ΔA Bhat ΔB hΦx hΦu hnom
  have hsum : Sum.elim
      (slsNominalPhiX N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀)
      (slsNominalPhiU N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀) =
      Matrix.fromRows
        (slsNominalPhiX N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹))
        (slsNominalPhiU N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹)) *ᵥ slsInitVec N μ₀ := by
    ext (p | p) <;> rfl
  rw [hsum, hpert.2.2, sls_woodbury_expansion ΔA ΔB hΦx hΦu, Matrix.add_mulVec,
    mulVec_slsInitVec, ← Matrix.mulVec_mulVec, mulVec_slsInitVec]

/-- Concatenated state weight matrix $\mathcal{Q} = \mathrm{blkdiag}(Q_0, \dots, Q_N)$. -/
def slsCostQ (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ := Matrix.blockDiagMatrixSeq Q
/-- Definitional expansion of `slsCostQ`. -/
theorem slsCostQ_def (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) :
    slsCostQ Q = Matrix.blockDiagMatrixSeq Q := by rfl
/-- Concatenated input weight matrix $\mathcal{R} = \mathrm{blkdiag}(R_0, \dots, R_N)$. -/
def slsCostR (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin m) ℝ := Matrix.blockDiagMatrixSeq R
/-- Definitional expansion of `slsCostR`. -/
theorem slsCostR_def (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) :
    slsCostR R = Matrix.blockDiagMatrixSeq R := by rfl
/-- Joint SLS cost weight matrix $\mathcal{M} = \mathrm{blkdiag}(\mathcal{Q}, \mathcal{R})$. -/
def slsCostM (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) :
    Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m))
      ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) ℝ :=
  Matrix.fromBlocks (slsCostQ Q) 0 0 (slsCostR R)
/-- Definitional expansion of `slsCostM`. -/
theorem slsCostM_def (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) :
    slsCostM Q R = Matrix.fromBlocks (slsCostQ Q) 0 0 (slsCostR R) := by rfl
/-- Reduced SLS convex objective dropping the constant reference-norm term. -/
noncomputable def slsReducedObjective
    (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    (xr : Fin (N + 1) → Fin n → ℝ) (μ₀ : Fin n → ℝ)
    (Φbar : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) (Fin (N + 1) × Fin n) ℝ) : ℝ :=
  ‖WithLp.toLp 2 (CFC.sqrt (slsCostM Q R) *ᵥ (slsColZero Φbar *ᵥ μ₀))‖ ^ 2 -
    2 * (Sum.elim (slsCostQ Q *ᵥ Matrix.stackVec xr) 0 ⬝ᵥ (slsColZero Φbar *ᵥ μ₀))
/-- Definitional expansion of `slsReducedObjective`. -/
theorem slsReducedObjective_def
    (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    (xr : Fin (N + 1) → Fin n → ℝ) (μ₀ : Fin n → ℝ)
    (Φbar : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) (Fin (N + 1) × Fin n) ℝ) :
    slsReducedObjective Q R xr μ₀ Φbar =
      ‖WithLp.toLp 2 (CFC.sqrt (slsCostM Q R) *ᵥ (slsColZero Φbar *ᵥ μ₀))‖ ^ 2 -
        2 * (Sum.elim (slsCostQ Q *ᵥ Matrix.stackVec xr) 0 ⬝ᵥ (slsColZero Φbar *ᵥ μ₀)) := by
  rfl

private lemma dotProduct_blockDiagMatrixSeq_mulVec {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (z : Fin T × Fin d → ℝ) :
    z ⬝ᵥ (Matrix.blockDiagMatrixSeq S *ᵥ z) =
      ∑ k : Fin T, slsStage z k ⬝ᵥ (S k *ᵥ slsStage z k) := by
  conv_lhs => rw [← stackVec_slsStage z, Matrix.blockDiagMatrixSeq_mulVec_stackVec]
  simp [dotProduct, Fintype.sum_prod_type, slsStage_apply]

private lemma posSemidef_blockDiagMatrixSeq {T d : ℕ}
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ k, (S k).PosSemidef) :
    (Matrix.blockDiagMatrixSeq S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨t, i⟩ ⟨τ, j⟩
    by_cases ht : t = τ
    · subst ht; simpa [Matrix.blockDiagMatrixSeq_apply] using
        congrArg (fun X ↦ X i j) (hS t).isHermitian.eq
    · simp [Matrix.blockDiagMatrixSeq_apply, ht, Ne.symm ht]
  · rw [star_trivial, dotProduct_blockDiagMatrixSeq_mulVec]
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hS k)).2 (slsStage x k)

private lemma norm_sq_sqrt_mulVec {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (z : ι → ℝ) :
    let _ := Classical.decEq ι
    ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ z)‖ ^ 2 = z ⬝ᵥ (S *ᵥ z) := by
  intro _; classical
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  have htr : (CFC.sqrt S)ᵀ * CFC.sqrt S = S := by
    rw [show (CFC.sqrt S)ᵀ = CFC.sqrt S by
      simpa using (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  rw [show (∑ i, (CFC.sqrt S *ᵥ z) i ^ 2) = (CFC.sqrt S *ᵥ z) ⬝ᵥ (CFC.sqrt S *ᵥ z) by
      simp [dotProduct, sq],
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, htr, dotProduct_comm]

/-- Intermediate SLS cost identity in terms of $\mathcal{M}^{1/2} \bar{\Phi} \tilde{w}$ and
$\mathcal{Q}^{1/2} x^r$ for $Q_k \succeq 0$ and $R_k \succ 0$. -/
theorem rddmsNominalCost_eq_sls_intermediate
    {Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ} {R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef) (xr : Fin (N + 1) → Fin n → ℝ)
    (Φbar : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) (Fin (N + 1) × Fin n) ℝ)
    (wtilde μbar : Fin (N + 1) × Fin n → ℝ) (vbar : Fin (N + 1) × Fin m → ℝ)
    (hresp : Sum.elim μbar vbar = Φbar *ᵥ wtilde) :
    rddmsNominalCost N Q R xr μbar vbar =
      ‖WithLp.toLp 2 (CFC.sqrt (slsCostM Q R) *ᵥ (Φbar *ᵥ wtilde))‖ ^ 2 -
        2 * (Sum.elim (slsCostQ Q *ᵥ Matrix.stackVec xr) 0 ⬝ᵥ (Φbar *ᵥ wtilde)) +
        ‖WithLp.toLp 2 (CFC.sqrt (slsCostQ Q) *ᵥ Matrix.stackVec xr)‖ ^ 2 := by
  have hQp := posSemidef_blockDiagMatrixSeq hQ
  have hRp := posSemidef_blockDiagMatrixSeq (fun k ↦ (hR k).posSemidef)
  have hMp : (slsCostM Q R).PosSemidef := by
    rw [slsCostM_def, slsCostQ_def, slsCostR_def, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · ext (p | p) (q | q)
      · exact congrArg (fun X ↦ X p q) hQp.isHermitian.eq
      · rfl
      · rfl
      · exact congrArg (fun X ↦ X p q) hRp.isHermitian.eq
    · rw [show star z ⬝ᵥ (Matrix.fromBlocks (Matrix.blockDiagMatrixSeq Q) 0 0
          (Matrix.blockDiagMatrixSeq R) *ᵥ z) =
          star (fun i ↦ z (.inl i)) ⬝ᵥ (Matrix.blockDiagMatrixSeq Q *ᵥ (fun i ↦ z (.inl i))) +
          star (fun j ↦ z (.inr j)) ⬝ᵥ
            (Matrix.blockDiagMatrixSeq R *ᵥ (fun j ↦ z (.inr j))) by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]]
      exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hQp).2 _)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hRp).2 _)
  rw [← hresp, norm_sq_sqrt_mulVec hMp, slsCostQ_def, norm_sq_sqrt_mulVec hQp,
    rddmsNominalCost_def, slsCostM_def, slsCostQ_def, slsCostR_def]
  have h1 : Sum.elim μbar vbar ⬝ᵥ
      (Matrix.fromBlocks (Matrix.blockDiagMatrixSeq Q) 0 0 (Matrix.blockDiagMatrixSeq R) *ᵥ
        Sum.elim μbar vbar) =
      ∑ k : Fin (N + 1), (slsStage μbar k ⬝ᵥ (Q k *ᵥ slsStage μbar k) +
        slsStage vbar k ⬝ᵥ (R k *ᵥ slsStage vbar k)) := by
    rw [show Sum.elim μbar vbar ⬝ᵥ (Matrix.fromBlocks (Matrix.blockDiagMatrixSeq Q) 0 0
          (Matrix.blockDiagMatrixSeq R) *ᵥ Sum.elim μbar vbar) =
        μbar ⬝ᵥ (Matrix.blockDiagMatrixSeq Q *ᵥ μbar) +
          vbar ⬝ᵥ (Matrix.blockDiagMatrixSeq R *ᵥ vbar) by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type],
      dotProduct_blockDiagMatrixSeq_mulVec, dotProduct_blockDiagMatrixSeq_mulVec,
      ← Finset.sum_add_distrib]
  have h2 : Sum.elim (Matrix.blockDiagMatrixSeq Q *ᵥ Matrix.stackVec xr) 0 ⬝ᵥ Sum.elim μbar vbar =
      ∑ k : Fin (N + 1), (Q k *ᵥ xr k) ⬝ᵥ slsStage μbar k := by
    rw [Matrix.blockDiagMatrixSeq_mulVec_stackVec]
    simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, slsStage_apply]
  have h3 : Matrix.stackVec xr ⬝ᵥ (Matrix.blockDiagMatrixSeq Q *ᵥ Matrix.stackVec xr) =
      ∑ k : Fin (N + 1), xr k ⬝ᵥ (Q k *ᵥ xr k) := by
    rw [dotProduct_blockDiagMatrixSeq_mulVec]; simp [slsStage_stackVec]
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcross : xr k ⬝ᵥ (Q k *ᵥ slsStage μbar k) = (Q k *ᵥ xr k) ⬝ᵥ slsStage μbar k := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show (Q k)ᵀ = Q k by simpa using (hQ k).isHermitian.eq]
  rw [meanStageCost_def, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hcross, dotProduct_comm (slsStage μbar k) (Q k *ᵥ xr k)]; ring

/-- Simplified SLS cost identity on $\tilde{w} = [\mu_0; 0]$ in terms of $\bar{\Phi}^0 \mu_0$. -/
theorem rddmsNominalCost_eq_sls_cost
    {Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ} {R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (xr : Fin (N + 1) → Fin n → ℝ) (μ₀ : Fin n → ℝ)
    (Φbar : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) (Fin (N + 1) × Fin n) ℝ)
    (μbar : Fin (N + 1) × Fin n → ℝ) (vbar : Fin (N + 1) × Fin m → ℝ)
    (hresp : Sum.elim μbar vbar = Φbar *ᵥ slsInitVec N μ₀) :
    rddmsNominalCost N Q R xr μbar vbar =
      slsReducedObjective Q R xr μ₀ Φbar +
        ‖WithLp.toLp 2 (CFC.sqrt (slsCostQ Q) *ᵥ Matrix.stackVec xr)‖ ^ 2 := by
  rw [rddmsNominalCost_eq_sls_intermediate hQ hR xr Φbar (slsInitVec N μ₀) μbar vbar hresp,
    mulVec_slsInitVec, slsReducedObjective_def]

/-- Minimizing the full nominal SLS objective is equivalent to minimizing `slsReducedObjective`. -/
theorem slsFullObjective_le_iff_slsReducedObjective_le
    (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    (xr : Fin (N + 1) → Fin n → ℝ) (μ₀ : Fin n → ℝ)
    (Φbar₁ Φbar₂ :
      Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) (Fin (N + 1) × Fin n) ℝ) :
    slsReducedObjective Q R xr μ₀ Φbar₁ +
        ‖WithLp.toLp 2 (CFC.sqrt (slsCostQ Q) *ᵥ Matrix.stackVec xr)‖ ^ 2 ≤
      slsReducedObjective Q R xr μ₀ Φbar₂ +
        ‖WithLp.toLp 2 (CFC.sqrt (slsCostQ Q) *ᵥ Matrix.stackVec xr)‖ ^ 2 ↔
      slsReducedObjective Q R xr μ₀ Φbar₁ ≤ slsReducedObjective Q R xr μ₀ Φbar₂ :=
  add_le_add_iff_right _

/-- Exact Neumann perturbation identity for $\bar{\Phi}^{\tilde{w}} \Lambda^{\tilde{w}}
(I - \bar{\Phi}^{\tilde{w}} \Lambda^{\tilde{w}})^{-1}$. -/
theorem sls_neumann_perturbation_eq
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular) :
    let Φbarw := slsColTail (Matrix.fromRows Φx Φu)
    let Λw := slsRowTail (slsPerturbLambda N ΔA ΔB)
    Φbarw * Λw * (1 - Φbarw * Λw)⁻¹ =
      Φbarw * (∑ k ∈ Finset.range N, (Λw * Φbarw) ^ k) * Λw := by
  intro Φbarw Λw
  rw [(one_sub_slsColTail_mul_slsRowTail_inv ΔA ΔB hΦx hΦu).2.2, Matrix.mul_sum,
    show ∑ k ∈ Finset.range (N + 1), (Φbarw * Λw) * (Φbarw * Λw) ^ k =
      ∑ k ∈ Finset.range (N + 1), (Φbarw * Λw) ^ (k + 1) from
      Finset.sum_congr rfl fun k _ ↦ (pow_succ' _ k).symm,
    Finset.sum_range_succ, pow_slsColTail_mul_slsRowTail_eq_zero ΔA ΔB hΦx hΦu,
    add_zero, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_pow_succ_eq Φbarw Λw k

private lemma spectralNorm_sum_le {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (s : Finset γ) (A : γ → Matrix α β ℝ) :
    Matrix.spectralNorm (∑ k ∈ s, A k) ≤ ∑ k ∈ s, Matrix.spectralNorm (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [Matrix.spectralNorm_add_le (A a) (∑ k ∈ s, A k)]

private lemma spectralNorm_pow_le {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) : ∀ k : ℕ, Matrix.spectralNorm (B ^ k) ≤ Matrix.spectralNorm B ^ k
  | 0 => by rw [pow_zero, pow_zero, Matrix.spectralNorm_le_iff zero_le_one]; intro x; simp
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (spectralNorm_pow_le B k) (Matrix.spectralNorm_nonneg B))

/-- Elementwise submultiplicative upper bound on the SLS perturbation response. -/
theorem sls_row_perturbation_le (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (μ₀ : Fin n → ℝ) (f : (Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m) → ℝ) :
    let Φbar := Matrix.fromRows Φx Φu
    let Φbarw := slsColTail Φbar
    let Λw := slsRowTail (slsPerturbLambda N ΔA ΔB)
    f ⬝ᵥ ((Φbarw * Λw * (1 - Φbarw * Λw)⁻¹) *ᵥ (slsColZero Φbar *ᵥ μ₀)) ≤
      ‖WithLp.toLp 2 (Φbarwᵀ *ᵥ f)‖ *
        (∑ k ∈ Finset.range N, Matrix.spectralNorm (Λw * Φbarw) ^ k) *
        ‖WithLp.toLp 2 (Λw *ᵥ (slsColZero Φbar *ᵥ μ₀))‖ := by
  intro Φbar Φbarw Λw; rw [sls_neumann_perturbation_eq ΔA ΔB hΦx hΦu]
  set S := ∑ k ∈ Finset.range N, (Λw * Φbarw) ^ k
  set z := Λw *ᵥ (slsColZero Φbar *ᵥ μ₀)
  have h1 : f ⬝ᵥ ((Φbarw * S * Λw) *ᵥ (slsColZero Φbar *ᵥ μ₀)) = (Φbarwᵀ *ᵥ f) ⬝ᵥ (S *ᵥ z) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcs : (Φbarwᵀ *ᵥ f) ⬝ᵥ (S *ᵥ z) ≤
      ‖WithLp.toLp 2 (Φbarwᵀ *ᵥ f)‖ * ‖WithLp.toLp 2 (S *ᵥ z)‖ := by
    rw [← show ⟪WithLp.toLp 2 (Φbarwᵀ *ᵥ f), WithLp.toLp 2 (S *ᵥ z)⟫_ℝ =
        (Φbarwᵀ *ᵥ f) ⬝ᵥ (S *ᵥ z) by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
    exact real_inner_le_norm _ _
  have hop : ‖WithLp.toLp 2 (S *ᵥ z)‖ ≤ Matrix.spectralNorm S * ‖WithLp.toLp 2 z‖ := by
    simpa [Matrix.toLpLin_apply] using
      Matrix.norm_toEuclideanLin_le_spectralNorm S (WithLp.toLp 2 z)
  have hpow : Matrix.spectralNorm S ≤
      ∑ k ∈ Finset.range N, Matrix.spectralNorm (Λw * Φbarw) ^ k :=
    (spectralNorm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ spectralNorm_pow_le (Λw * Φbarw) k)
  rw [h1, mul_assoc]
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (hop.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))) (norm_nonneg _))

private lemma spectralNorm_fromCols_sq_le {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (A₁ : Matrix α β ℝ) (A₂ : Matrix α γ ℝ) :
    Matrix.spectralNorm (Matrix.fromCols A₁ A₂) ≤
      Real.sqrt (Matrix.spectralNorm A₁ ^ 2 + Matrix.spectralNorm A₂ ^ 2) := by
  rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]; intro z
  let z₁ : EuclideanSpace ℝ β := WithLp.toLp 2 (fun i ↦ z.ofLp (.inl i))
  let z₂ : EuclideanSpace ℝ γ := WithLp.toLp 2 (fun j ↦ z.ofLp (.inr j))
  have hnorm_split : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = ‖z‖ ^ 2 := by
    simp [z₁, z₂, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have htri : ‖(Matrix.fromCols A₁ A₂).toEuclideanLin z‖ ≤
      Matrix.spectralNorm A₁ * ‖z₁‖ + Matrix.spectralNorm A₂ * ‖z₂‖ := by
    rw [show (Matrix.fromCols A₁ A₂).toEuclideanLin z = A₁.toEuclideanLin z₁ + A₂.toEuclideanLin z₂
      by ext r; simp [z₁, z₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
    exact (norm_add_le _ _).trans (add_le_add (Matrix.norm_toEuclideanLin_le_spectralNorm A₁ z₁)
      (Matrix.norm_toEuclideanLin_le_spectralNorm A₂ z₂))
  have hsq : (Matrix.spectralNorm A₁ * ‖z₁‖ + Matrix.spectralNorm A₂ * ‖z₂‖) ^ 2 ≤
      (Real.sqrt (Matrix.spectralNorm A₁ ^ 2 + Matrix.spectralNorm A₂ ^ 2) * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hnorm_split]
    nlinarith [sq_nonneg (Matrix.spectralNorm A₁ * ‖z₂‖ - Matrix.spectralNorm A₂ * ‖z₁‖)]
  exact htri.trans (by
    nlinarith [sq_nonneg (Matrix.spectralNorm A₁ * ‖z₁‖ + Matrix.spectralNorm A₂ * ‖z₂‖ -
      Real.sqrt (Matrix.spectralNorm A₁ ^ 2 + Matrix.spectralNorm A₂ ^ 2) * ‖z‖),
      mul_nonneg (Real.sqrt_nonneg (Matrix.spectralNorm A₁ ^ 2 + Matrix.spectralNorm A₂ ^ 2))
        (norm_nonneg z)])

private lemma spectralNorm_slsRowTail_lift_le {d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    Matrix.spectralNorm (slsRowTail (slsDownshift N n * slsLiftInput N M)) ≤
      Matrix.spectralNorm M := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg M)]; intro x
  set Lmat := slsRowTail (slsDownshift N n * slsLiftInput N M)
  have hstage : ∀ k : Fin N, WithLp.toLp 2 (slsStage (Lmat.toEuclideanLin x).ofLp k) =
      M.toEuclideanLin (WithLp.toLp 2 (slsStage x.ofLp k.castSucc)) := fun k ↦ by
    ext i
    simp only [Lmat, Matrix.toLpLin_apply, WithLp.ofLp_toLp, slsStage_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, slsRowTail_apply, slsDownshift_mul_slsLiftInput_apply,
      Fin.val_succ, ite_mul, zero_mul]
    rw [Finset.sum_eq_single k.castSucc (fun s _ hs ↦ by
        simp [show k.val ≠ s.val from fun hv ↦ hs (Fin.ext (by simpa using hv.symm))])
        (fun hk ↦ False.elim (hk (Finset.mem_univ _)))]; simp
  have hsq1 : ‖Lmat.toEuclideanLin x‖ ^ 2 ≤ Matrix.spectralNorm M ^ 2 *
      ∑ k : Fin N, ‖WithLp.toLp 2 (slsStage x.ofLp k.castSucc)‖ ^ 2 := by
    rw [show ‖Lmat.toEuclideanLin x‖ ^ 2 =
        ∑ k : Fin N, ‖WithLp.toLp 2 (slsStage (Lmat.toEuclideanLin x).ofLp k)‖ ^ 2 by
      simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, slsStage_apply], Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hstage k, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm _ _) 2
  have hsub : (∑ k : Fin N, ‖WithLp.toLp 2 (slsStage x.ofLp k.castSucc)‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    rw [show ‖x‖ ^ 2 = ∑ s : Fin (N + 1), ‖WithLp.toLp 2 (slsStage x.ofLp s)‖ ^ 2 by
      simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, slsStage_apply], Fin.sum_univ_castSucc]
    linarith [sq_nonneg ‖WithLp.toLp 2 (slsStage x.ofLp (Fin.last N))‖]
  have hsq : ‖Lmat.toEuclideanLin x‖ ^ 2 ≤ (Matrix.spectralNorm M * ‖x‖) ^ 2 := by
    rw [mul_pow]; exact hsq1.trans (mul_le_mul_of_nonneg_left hsub (sq_nonneg _))
  nlinarith [mul_nonneg (Matrix.spectralNorm_nonneg M) (norm_nonneg x)]

private lemma slsRowTail_perturbLambda_mul_fromRows {C_idx : Type*} {εA εB θ : ℝ}
    (hεA : εA ≠ 0) (hεB : εB ≠ 0) (hθ0 : θ ≠ 0) (h1θ : 1 - θ ≠ 0)
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
    (X₁ : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) (X₂ : Matrix (Fin (N + 1) × Fin m) C_idx ℝ) :
    slsRowTail (slsPerturbLambda N ΔA ΔB) * Matrix.fromRows X₁ X₂ =
      Matrix.fromCols ((θ / εA) • slsRowTail (slsDownshift N n * slsLiftState N ΔA))
        (((1 - θ) / εB) • slsRowTail (slsDownshift N n * slsLiftInput N ΔB)) *
        Matrix.fromRows ((εA / θ) • X₁) ((εB / (1 - θ)) • X₂) := by
  have htail : slsRowTail (slsPerturbLambda N ΔA ΔB) =
      Matrix.fromCols (slsRowTail (slsDownshift N n * slsLiftState N ΔA))
        (slsRowTail (slsDownshift N n * slsLiftInput N ΔB)) := by
    ext p (q | q) <;> simp [slsRowTail_apply, slsPerturbLambda_def]
  rw [htail, Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, div_mul_div_cancel₀ hεA, div_self hθ0, one_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_mul_div_cancel₀ hεB, div_self h1θ, one_smul]

/-- Hyperparameter scaling lemma implying $\|\Lambda^{\tilde{w}} \bar{\Phi}^{\tilde{w}}\| \le \tau$
and $\|\Lambda^{\tilde{w}} \bar{\Phi}^0 \mu_0\| \le \gamma$ across the uncertainty set. -/
theorem sls_hyperparameter_scaling_bounds {εA εB θ τ γ : ℝ} (hεA : 0 < εA) (hεB : 0 < εB)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (_hτ_pos : 0 < τ) (_hγ_pos : 0 < γ)
    (Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ)
    (Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (hτ : Matrix.spectralNorm
      (Matrix.fromRows ((εA / θ) • slsColTail Φx) ((εB / (1 - θ)) • slsColTail Φu)) ≤ τ)
    (hγ : ‖WithLp.toLp 2
      (Matrix.fromRows ((εA / θ) • slsColZero Φx) ((εB / (1 - θ)) • slsColZero Φu) *ᵥ μ₀)‖ ≤ γ)
    {ΔA : Matrix (Fin n) (Fin n) ℝ} {ΔB : Matrix (Fin n) (Fin m) ℝ}
    (hΔA : Matrix.spectralNorm ΔA ≤ εA) (hΔB : Matrix.spectralNorm ΔB ≤ εB) :
    Matrix.spectralNorm
      (slsRowTail (slsPerturbLambda N ΔA ΔB) * slsColTail (Matrix.fromRows Φx Φu)) ≤ τ ∧
      ‖WithLp.toLp 2
        (slsRowTail (slsPerturbLambda N ΔA ΔB) *ᵥ
          (slsColZero (Matrix.fromRows Φx Φu) *ᵥ μ₀))‖ ≤ γ := by
  have hθ0 : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  let ΛA := slsRowTail (slsDownshift N n * slsLiftState N ΔA)
  let ΛB := slsRowTail (slsDownshift N n * slsLiftInput N ΔB)
  let Msc := Matrix.fromCols ((θ / εA) • ΛA) (((1 - θ) / εB) • ΛB)
  have hA_sc : Matrix.spectralNorm ((θ / εA) • ΛA) ≤ θ := by
    rw [Matrix.spectralNorm_smul, abs_of_pos (div_pos hθ0 hεA)]
    have hΛA : Matrix.spectralNorm ΛA ≤ Matrix.spectralNorm ΔA := by
      dsimp [ΛA]; rw [slsLiftState_eq_slsLiftInput]; exact spectralNorm_slsRowTail_lift_le ΔA
    exact (mul_le_mul_of_nonneg_left (hΛA.trans hΔA)
      (div_nonneg hθ0.le hεA.le)).trans (div_mul_cancel₀ θ hεA.ne').le
  have hB_sc : Matrix.spectralNorm (((1 - θ) / εB) • ΛB) ≤ 1 - θ := by
    rw [Matrix.spectralNorm_smul, abs_of_pos (div_pos h1θ hεB)]
    exact (mul_le_mul_of_nonneg_left ((spectralNorm_slsRowTail_lift_le ΔB).trans hΔB)
      (div_nonneg h1θ.le hεB.le)).trans (div_mul_cancel₀ (1 - θ) hεB.ne').le
  have hMsc : Matrix.spectralNorm Msc ≤ 1 := by
    refine (spectralNorm_fromCols_sq_le _ _).trans ?_
    have h1 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hA_sc 2
    have h2 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hB_sc 2
    simpa using Real.sqrt_le_sqrt (by nlinarith :
      Matrix.spectralNorm ((θ / εA) • ΛA) ^ 2 +
        Matrix.spectralNorm (((1 - θ) / εB) • ΛB) ^ 2 ≤ 1)
  refine ⟨?_, ?_⟩
  · rw [slsColTail_fromRows, slsRowTail_perturbLambda_mul_fromRows hεA.ne' hεB.ne' hθ0.ne' h1θ.ne'
      ΔA ΔB (slsColTail Φx) (slsColTail Φu)]
    exact (Matrix.spectralNorm_mul_le Msc _).trans
      ((mul_le_mul hMsc hτ (Matrix.spectralNorm_nonneg _) zero_le_one).trans (by linarith))
  · rw [slsColZero_fromRows, Matrix.mulVec_mulVec,
      slsRowTail_perturbLambda_mul_fromRows hεA.ne' hεB.ne' hθ0.ne' h1θ.ne' ΔA ΔB
        (slsColZero Φx) (slsColZero Φu), ← Matrix.mulVec_mulVec]
    let v := Matrix.fromRows ((εA / θ) • slsColZero Φx) ((εB / (1 - θ)) • slsColZero Φu) *ᵥ μ₀
    have hop : ‖WithLp.toLp 2 (Msc *ᵥ v)‖ ≤ Matrix.spectralNorm Msc * ‖WithLp.toLp 2 v‖ := by
      simpa [Matrix.toLpLin_apply] using
        Matrix.norm_toEuclideanLin_le_spectralNorm Msc (WithLp.toLp 2 v)
    exact hop.trans ((mul_le_mul hMsc hγ (norm_nonneg _) zero_le_one).trans (by linarith))

/-- Tractable convex SLS sufficiency theorem in finite-sum form (valid for all $\tau > 0$). -/
theorem robust_control_sls_sum {J : Type*} {εA εB θ τ γ : ℝ} (hεA : 0 < εA) (hεB : 0 < εB)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hτ_pos : 0 < τ) (hγ_pos : 0 < γ)
    (Ahat : Matrix (Fin n) (Fin n) ℝ) (Bhat : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ)
    (F : Matrix J ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) ℝ) (b : J → ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (hnom : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N Ahat)
      (-(slsDownshift N n * slsLiftInput N Bhat)) * Matrix.fromRows Φx Φu = 1)
    (hlin : ∀ j : J, F j ⬝ᵥ (slsColZero (Matrix.fromRows Φx Φu) *ᵥ μ₀) +
      ‖WithLp.toLp 2 ((slsColTail (Matrix.fromRows Φx Φu))ᵀ *ᵥ F j)‖ *
        (∑ k ∈ Finset.range N, τ ^ k) * γ ≤ b j)
    (hτ : Matrix.spectralNorm
      (Matrix.fromRows ((εA / θ) • slsColTail Φx) ((εB / (1 - θ)) • slsColTail Φu)) ≤ τ)
    (hγ : ‖WithLp.toLp 2
      (Matrix.fromRows ((εA / θ) • slsColZero Φx) ((εB / (1 - θ)) • slsColZero Φu) *ᵥ μ₀)‖ ≤ γ) :
    IsUnit Φx ∧ (Φu * Φx⁻¹).IsBlockLowerTriangular ∧
      ∀ (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ),
        Matrix.spectralNorm ΔA ≤ εA → Matrix.spectralNorm ΔB ≤ εB →
        F *ᵥ Sum.elim
          (slsNominalPhiX N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀)
          (slsNominalPhiU N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀) ≤ b := by
  have hconv := system_response_converse Ahat Bhat hΦx hΦu
    (by simpa [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, ← sub_eq_add_neg] using hnom)
  refine ⟨hconv.1, hconv.2.2.1, fun ΔA ΔB hΔA hΔB j ↦ ?_⟩
  rw [sls_closedLoop_expansion_initVec Ahat ΔA Bhat ΔB hΦx hΦu hnom μ₀, Matrix.mulVec,
    dotProduct_add, mul_slsPerturbLambda_eq_tail]
  set Φbar := Matrix.fromRows Φx Φu
  have hrow := sls_row_perturbation_le ΔA ΔB hΦx hΦu μ₀ (F j)
  obtain ⟨hb1, hb2⟩ :=
    sls_hyperparameter_scaling_bounds hεA hεB hθ hτ_pos hγ_pos Φx Φu μ₀ hτ hγ hΔA hΔB
  have hprod_le : ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ F j)‖ *
      (∑ k ∈ Finset.range N,
        Matrix.spectralNorm (slsRowTail (slsPerturbLambda N ΔA ΔB) * slsColTail Φbar) ^ k) *
      ‖WithLp.toLp 2 (slsRowTail (slsPerturbLambda N ΔA ΔB) *ᵥ (slsColZero Φbar *ᵥ μ₀))‖ ≤
      ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ F j)‖ * (∑ k ∈ Finset.range N, τ ^ k) * γ := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hb1 k)
      hb2 (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ pow_nonneg hτ_pos.le k)) (norm_nonneg _)
  linarith [hlin j]

/-- Tractable convex SLS approximation theorem in closed geometric-series form ($\tau \ne 1$). -/
theorem robust_control_sls {J : Type*} {εA εB θ τ γ : ℝ} (hεA : 0 < εA) (hεB : 0 < εB)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hτ_pos : 0 < τ) (hτ_ne : τ ≠ 1) (hγ_pos : 0 < γ)
    (Ahat : Matrix (Fin n) (Fin n) ℝ) (Bhat : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ)
    (F : Matrix J ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) ℝ) (b : J → ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (hnom : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N Ahat)
      (-(slsDownshift N n * slsLiftInput N Bhat)) * Matrix.fromRows Φx Φu = 1)
    (hlin : ∀ j : J, F j ⬝ᵥ (slsColZero (Matrix.fromRows Φx Φu) *ᵥ μ₀) +
      ‖WithLp.toLp 2 ((slsColTail (Matrix.fromRows Φx Φu))ᵀ *ᵥ F j)‖ *
        ((1 - τ ^ N) / (1 - τ)) * γ ≤ b j)
    (hτ : Matrix.spectralNorm
      (Matrix.fromRows ((εA / θ) • slsColTail Φx) ((εB / (1 - θ)) • slsColTail Φu)) ≤ τ)
    (hγ : ‖WithLp.toLp 2
      (Matrix.fromRows ((εA / θ) • slsColZero Φx) ((εB / (1 - θ)) • slsColZero Φu) *ᵥ μ₀)‖ ≤ γ) :
    IsUnit Φx ∧ (Φu * Φx⁻¹).IsBlockLowerTriangular ∧
      ∀ (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ),
        Matrix.spectralNorm ΔA ≤ εA → Matrix.spectralNorm ΔB ≤ εB →
        F *ᵥ Sum.elim
          (slsNominalPhiX N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀)
          (slsNominalPhiU N (Ahat + ΔA) (Bhat + ΔB) (Φu * Φx⁻¹) *ᵥ slsInitVec N μ₀) ≤ b := by
  have hgeom : ∑ k ∈ Finset.range N, τ ^ k = (1 - τ ^ N) / (1 - τ) := by
    rw [geom_sum_eq hτ_ne N]
    have : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ_ne
    have : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ_ne.symm
    field_simp; ring
  exact robust_control_sls_sum hεA hεB hθ hτ_pos hγ_pos Ahat Bhat μ₀ F b hΦx hΦu hnom
    (fun j ↦ by simpa [hgeom] using hlin j) hτ hγ

/-- Specialization of `robust_control_sls` yielding an `IsRDDMSFeasible` controller. -/
theorem robust_control_sls_rddmsFeasible {qx qxN qu : ℕ} {εA εB θ τ γ : ℝ} (hεA : 0 < εA)
    (hεB : 0 < εB) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hτ_pos : 0 < τ) (hτ_ne : τ ≠ 1) (hγ_pos : 0 < γ)
    (Ahat : Matrix (Fin n) (Fin n) ℝ) (Bhat : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ)
    (Fx : Matrix (Fin qx) (Fin n) ℝ) (bx : Fin qx → ℝ)
    (FxN : Matrix (Fin qxN) (Fin n) ℝ) (bxN : Fin qxN → ℝ)
    (Fu : Matrix (Fin qu) (Fin m) ℝ) (bu : Fin qu → ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (hnom : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N Ahat)
      (-(slsDownshift N n * slsLiftInput N Bhat)) * Matrix.fromRows Φx Φu = 1)
    (hlin : ∀ j,
      rddmsConstraintMatrix N Fx FxN Fu j ⬝ᵥ (slsColZero (Matrix.fromRows Φx Φu) *ᵥ μ₀) +
        ‖WithLp.toLp 2
          ((slsColTail (Matrix.fromRows Φx Φu))ᵀ *ᵥ rddmsConstraintMatrix N Fx FxN Fu j)‖ *
          ((1 - τ ^ N) / (1 - τ)) * γ ≤ rddmsConstraintRHS N bx bxN bu j)
    (hτ : Matrix.spectralNorm
      (Matrix.fromRows ((εA / θ) • slsColTail Φx) ((εB / (1 - θ)) • slsColTail Φu)) ≤ τ)
    (hγ : ‖WithLp.toLp 2
      (Matrix.fromRows ((εA / θ) • slsColZero Φx) ((εB / (1 - θ)) • slsColZero Φu) *ᵥ μ₀)‖ ≤ γ) :
    IsRDDMSFeasible N Ahat Bhat μ₀ εA εB Fx bx FxN bxN Fu bu (Φu * Φx⁻¹) := by
  have hsls := robust_control_sls hεA hεB hθ hτ_pos hτ_ne hγ_pos Ahat Bhat μ₀
    (rddmsConstraintMatrix N Fx FxN Fu) (rddmsConstraintRHS N bx bxN bu) hΦx hΦu hnom hlin hτ hγ
  rw [isRDDMSFeasible_iff]
  refine ⟨hsls.2.1, fun ΔA ΔB μ v hΔA hΔB h0 hdyn hv ↦ ?_⟩
  obtain ⟨hμ_eq, hv_eq⟩ :=
    (sls_closedLoop_response_iff (Ahat + ΔA) (Bhat + ΔB) hsls.2.1 (slsInitVec N μ₀) μ v).mp
      ⟨(sls_compact_rollout_iff _ _ _ _ _).mpr
        ⟨h0.trans (slsStage_slsInitVec_zero N μ₀).symm, fun k ↦ by
          rw [hdyn k, hv, meanStep_def, slsStage_slsInitVec_succ, add_zero]⟩, hv⟩
  rw [← rddmsConstraintMatrix_mulVec_le_iff, hμ_eq, hv_eq]; exact hsls.2.2 ΔA ΔB hΔA hΔB

end

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witness -/

/-- Concrete `Fin 2` non-vacuity witness (`n = 2`, `m = 2`, `N = 1`) with nonzero `Ahat, Bhat`,
`θ = 1 / 2`, `τ = 1 / 2 ≠ 1`, `γ = 1`, and a nonempty bounded terminal polytope, simultaneously
satisfying all hypotheses of `robust_control_sls` and `robust_control_sls_rddmsFeasible`. -/
theorem exists_robust_control_sls_fin_two_witness :
    ∃ (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ) (μ₀ : Fin 2 → ℝ) (εA εB τ γ : ℝ)
      (Fx : Matrix (Fin 4) (Fin 2) ℝ) (bx : Fin 4 → ℝ)
      (FxN : Matrix (Fin 4) (Fin 2) ℝ) (bxN : Fin 4 → ℝ)
      (Fu : Matrix (Fin 4) (Fin 2) ℝ) (bu : Fin 4 → ℝ)
      (Φx Φu : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      Ahat ≠ 0 ∧ Bhat ≠ 0 ∧ μ₀ ≠ 0 ∧
      0 < εA ∧ 0 < εB ∧ 0 < τ ∧ τ ≠ 1 ∧ 0 < γ ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Matrix.matrixPolyhedron FxN bxN).Nonempty ∧
      Bornology.IsBounded (Matrix.matrixPolyhedron FxN bxN) ∧
      Φx.IsBlockLowerTriangular ∧ Φu.IsBlockLowerTriangular ∧
      Matrix.fromCols (1 - slsDownshift 1 2 * slsLiftState 1 Ahat)
        (-(slsDownshift 1 2 * slsLiftInput 1 Bhat)) * Matrix.fromRows Φx Φu = 1 ∧
      (∀ j,
        rddmsConstraintMatrix 1 Fx FxN Fu j ⬝ᵥ (slsColZero (Matrix.fromRows Φx Φu) *ᵥ μ₀) +
          ‖WithLp.toLp 2
            ((slsColTail (Matrix.fromRows Φx Φu))ᵀ *ᵥ rddmsConstraintMatrix 1 Fx FxN Fu j)‖ *
            ((1 - τ ^ 1) / (1 - τ)) * γ ≤ rddmsConstraintRHS 1 bx bxN bu j) ∧
      Matrix.spectralNorm
        (Matrix.fromRows ((εA / (1 / 2 : ℝ)) • slsColTail Φx)
          ((εB / (1 - (1 / 2 : ℝ))) • slsColTail Φu)) ≤ τ ∧
      ‖WithLp.toLp 2
        (Matrix.fromRows ((εA / (1 / 2 : ℝ)) • slsColZero Φx)
          ((εB / (1 - (1 / 2 : ℝ))) • slsColZero Φu) *ᵥ μ₀)‖ ≤ γ ∧
      IsRDDMSFeasible 1 Ahat Bhat μ₀ εA εB Fx bx FxN bxN Fu bu (Φu * Φx⁻¹) := by
  let Ahat : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Bhat : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ₀ : Fin 2 → ℝ := ![1, 0]
  let boxMat : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; 0, -1]
  let boxRHS : Fin 4 → ℝ := ![4, 4, 4, 4]
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2 then -1 else 0
  let Φx1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  let Φbar := Matrix.fromRows Φx1 L
  have hL : L.IsBlockLowerTriangular := fun t τ i j hlt ↦ by
    simp [L, show ¬ (t = 0 ∧ τ = 0 ∧ i = j) by rintro ⟨rfl, rfl, -⟩; exact lt_irrefl 0 hlt]
  have hop0 : slsLiftState 1 Ahat + slsLiftInput 1 Bhat * L = 0 := by
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [Ahat, Bhat, L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hPhiX_eq : slsNominalPhiX 1 Ahat Bhat L = Φx1 := by
    rw [slsNominalPhiX_def, hop0, Matrix.mul_zero, sub_zero, inv_one]
  have hPhiU_eq : slsNominalPhiU 1 Ahat Bhat L = L := by
    rw [slsNominalPhiU_def, hPhiX_eq, Matrix.mul_one]
  have hnom := (system_response_forward Ahat Bhat hL).2.2.2
  rw [hPhiX_eq, hPhiU_eq] at hnom
  have hne : (Matrix.matrixPolyhedron boxMat boxRHS).Nonempty :=
    ⟨0, by rw [Matrix.zero_mem_matrixPolyhedron_iff]; intro r; fin_cases r <;> norm_num [boxRHS]⟩
  have hbnd : Bornology.IsBounded (Matrix.matrixPolyhedron boxMat boxRHS) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨4, fun x hx ↦ ?_⟩
    rw [Matrix.mem_matrixPolyhedron_iff] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    norm_num [boxMat, boxRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i <;>
      simpa using abs_le.mpr ⟨by linarith, by linarith⟩
  let Tmat := Matrix.fromRows (((1 / 8 : ℝ) / (1 / 2 : ℝ)) • slsColTail Φx1)
    (((1 / 8 : ℝ) / (1 - (1 / 2 : ℝ))) • slsColTail L)
  have hτ : Matrix.spectralNorm Tmat ≤ (1 / 2 : ℝ) := by
    rw [Matrix.spectralNorm_le_iff (by positivity)]; intro z
    have hsq : ‖Tmat.toEuclideanLin z‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖z‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [Tmat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two, L, Φx1, Matrix.one_apply]
      norm_num; nlinarith [sq_nonneg (z.ofLp (0, 0)), sq_nonneg (z.ofLp (0, 1))]
    nlinarith [norm_nonneg z, norm_nonneg (Tmat.toEuclideanLin z)]
  let Gvec := Matrix.fromRows (((1 / 8 : ℝ) / (1 / 2 : ℝ)) • slsColZero Φx1)
    (((1 / 8 : ℝ) / (1 - (1 / 2 : ℝ))) • slsColZero L) *ᵥ μ₀
  have hγ : ‖WithLp.toLp 2 Gvec‖ ≤ (1 : ℝ) := by
    have hsq : ‖WithLp.toLp 2 Gvec‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Gvec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec,
        dotProduct, L, Φx1, μ₀, Matrix.one_apply]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 Gvec)]
  let Fmat := rddmsConstraintMatrix 1 boxMat boxMat boxMat
  let bvec := rddmsConstraintRHS 1 boxRHS boxRHS boxRHS
  have hlin : ∀ j, Fmat j ⬝ᵥ (slsColZero Φbar *ᵥ μ₀) +
      ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ Fmat j)‖ *
        ((1 - (1 / 2 : ℝ) ^ 1) / (1 - (1 / 2 : ℝ))) * 1 ≤ bvec j := fun j ↦ by
    have hcases : ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ Fmat j)‖ ^ 2 ≤ 1 ∧
        Fmat j ⬝ᵥ (slsColZero Φbar *ᵥ μ₀) ≤ 1 ∧ bvec j = 4 := by
      rcases j with ((⟨k, r⟩ | r) | ⟨k, r⟩)
      · fin_cases k; fin_cases r <;>
          simp [Fmat, bvec, Φbar, Φx1, L, boxMat, boxRHS, μ₀, PiLp.norm_sq_eq_of_L2,
            Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
            Fin.sum_univ_two, rddmsConstraintMatrix_def, rddmsConstraintRHS_def,
            Matrix.one_apply, Fin.eq_zero]
      · refine ⟨?_, ?_, by fin_cases r <;> simp [bvec, rddmsConstraintRHS_def, boxRHS]⟩
        · rw [PiLp.norm_sq_eq_of_L2]
          simp only [Fmat, Φbar, Φx1, L, Fintype.sum_prod_type, Fin.sum_univ_one,
            Fin.sum_univ_two, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
            Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs, slsColTail_apply,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, rddmsConstraintMatrix_def,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            Matrix.of_apply, Matrix.one_apply, Fin.succ_zero_eq_one]
          fin_cases r <;> simp [boxMat, Fin.last]
        · simp only [Fmat, Φbar, Φx1, L, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
            Fin.sum_univ_two, Matrix.mulVec, rddmsConstraintMatrix_def, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Matrix.fromRows_apply_inr,
            Matrix.of_apply, slsColZero_apply, Matrix.fromRows_apply_inl, Matrix.one_apply]
          fin_cases r <;> norm_num [boxMat, μ₀, Fin.last]
      · fin_cases k <;> fin_cases r <;>
          simp [Fmat, bvec, Φbar, Φx1, L, boxMat, boxRHS, μ₀, PiLp.norm_sq_eq_of_L2,
            Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
            Fin.sum_univ_two, rddmsConstraintMatrix_def, rddmsConstraintRHS_def,
            Matrix.one_apply, Matrix.blockDiagRepeat_apply]
    have hnorm : ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ Fmat j)‖ ≤ 1 := by
      nlinarith [hcases.1, norm_nonneg (WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ Fmat j))]
    linarith [hcases.2.1, hcases.2.2]
  have hθ_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfeas := robust_control_sls_rddmsFeasible (by norm_num) (by norm_num) hθ_mem
    (by norm_num) (by norm_num) (by norm_num) Ahat Bhat μ₀ boxMat boxRHS boxMat boxRHS boxMat
    boxRHS Matrix.isBlockLowerTriangular_one hL hnom hlin hτ hγ
  exact ⟨Ahat, Bhat, μ₀, 1 / 8, 1 / 8, 1 / 2, 1, boxMat, boxRHS, boxMat, boxRHS, boxMat, boxRHS,
    Φx1, L, fun h ↦ by simpa [Ahat] using congrArg (fun X ↦ X 0 0) h,
    fun h ↦ by simpa [Bhat] using congrArg (fun X ↦ X 0 0) h,
    fun h ↦ by simpa [μ₀] using congrFun h 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hθ_mem, hne, hbnd, Matrix.isBlockLowerTriangular_one, hL, hnom, hlin, hτ, hγ,
    hfeas⟩

end Papers.arxiv_2408_02777
