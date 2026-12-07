module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Stotsky, "Performance Enhancement of the Recursive Least Squares Algorithms with Rank
Two Updates", arXiv:2507.11095 (v1), https://arxiv.org/abs/2507.11095. Original paper
copyright (c) 2025 Alexander Stotsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2507_11095.Defs
public import Papers.arxiv_2507_11095.RankTwoUpdate

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Richardson Refinement, Newton–Schulz Corrections, and Decomposed Parallel RLSR2

Formalizes Section 3 and the signature-scaling determinant property from Section 2
of Alexander Stotsky, *Performance Enhancement of the Recursive Least Squares Algorithms with Rank
Two Updates* (`arXiv:2507.11095v1`, `Lambda_2_Arxiv1.tex`).

## Main declarations

- **Scaled vs. unscaled signature conditioning (Section 2, lines 236–240)**:
  - `Papers.arxiv_2507_11095.rankTwoSignMatrix_det`,
    `Papers.arxiv_2507_11095.tendsto_det_unscaledSignMatrix_atTop`.
- **Nonrecursive Richardson power-series refinement (Eq. (8))**:
  - `Papers.arxiv_2507_11095.richardsonPartialSum_sub_of_mulVec_eq`,
    `Papers.arxiv_2507_11095.richardsonPartialSum_sub_inv_mulVec`,
    `Papers.arxiv_2507_11095.richardsonPartialSum_sub_of_init_eq`,
    `Papers.arxiv_2507_11095.sum_pow_invError_mul_sub_inv`,
    `Papers.arxiv_2507_11095.isUnit_of_linfty_opNorm_invError_lt_one`,
    `Papers.arxiv_2507_11095.linfty_opNorm_richardsonPartialSum_sub_le`,
    `Papers.arxiv_2507_11095.tendsto_richardsonPartialSum_of_linfty_opNorm_lt_one`,
    `Papers.arxiv_2507_11095.linfty_opNorm_richardsonPartialSum_sub_le_four_fifths`,
    `Papers.arxiv_2507_11095.isUnit_of_l2_opNorm_invError_lt_one`,
    `Papers.arxiv_2507_11095.l2_norm_richardsonPartialSum_sub_le`,
    `Papers.arxiv_2507_11095.tendsto_richardsonPartialSum_of_l2_opNorm_lt_one`.
- **Newton–Schulz inverse correction (Figure 1, lines 322, 339–341)**:
  - `Papers.arxiv_2507_11095.newtonSchulzStep_eq_benIsraelStep`,
    `Papers.arxiv_2507_11095.invError_newtonSchulzStep`,
    `Papers.arxiv_2507_11095.invError_iterate_newtonSchulzStep`,
    `Papers.arxiv_2507_11095.linfty_opNorm_invError_newtonSchulzStep_le`,
    `Papers.arxiv_2507_11095.linfty_opNorm_invError_newtonSchulzStep_le_of_le`,
    `Papers.arxiv_2507_11095.l2_opNorm_invError_newtonSchulzStep_le`,
    `Papers.arxiv_2507_11095.tendsto_iterate_newtonSchulzStep_linfty`.
- **Decomposed parallel RLSR2 and SDD capacitance matrix (Eq. (9))**:
  - `Papers.arxiv_2507_11095.capacitanceMatrix_apply_zero_zero`,
    `Papers.arxiv_2507_11095.capacitanceMatrix_apply_zero_one`,
    `Papers.arxiv_2507_11095.capacitanceMatrix_apply_one_zero`,
    `Papers.arxiv_2507_11095.capacitanceMatrix_apply_one_one`,
    `Papers.arxiv_2507_11095.isUnit_diagonal_diag_capacitanceMatrix_iff`,
    `Papers.arxiv_2507_11095.rlsr2GainStep_diagonal_capacitance_eq`,
    `Papers.arxiv_2507_11095.rlsr2GainStep_sub_rlsr2DecomposedGainStep`,
    `Papers.arxiv_2507_11095.isStrictlyDiagDominant_capacitanceMatrix_of_lt`,
    `Papers.arxiv_2507_11095.eventually_isStrictlyDiagDominant_capacitance_atTop`,
    `Papers.arxiv_2507_11095.eventually_isStrictlyDiagDominant_capacitance_infoMatrix`,
    `Papers.arxiv_2507_11095.rlsr2DecomposedGainStep_zero`,
    `Papers.arxiv_2507_11095.tendsto_rlsr2DecomposedGainStep_atTop`.

## Source correspondence

- Section 2 (lines 236–240): `rankTwoSignMatrix_det`, `tendsto_det_unscaledSignMatrix_atTop`.
- Section 3, Eq. (8):
  `richardsonPartialSum_sub_of_mulVec_eq`, `richardsonPartialSum_sub_inv_mulVec`,
  `richardsonPartialSum_sub_of_init_eq`, `sum_pow_invError_mul_sub_inv`,
  `linfty_opNorm_richardsonPartialSum_sub_le`,
  `tendsto_richardsonPartialSum_of_linfty_opNorm_lt_one`,
  `linfty_opNorm_richardsonPartialSum_sub_le_four_fifths`.
- Section 3, Figure 1 & Newton–Schulz correction (lines 322, 339–341):
  `newtonSchulzStep_eq_benIsraelStep`, `invError_newtonSchulzStep`,
  `invError_iterate_newtonSchulzStep`, `linfty_opNorm_invError_newtonSchulzStep_le`,
  `linfty_opNorm_invError_newtonSchulzStep_le_of_le`,
  `tendsto_iterate_newtonSchulzStep_linfty`.
- Section 3, SDD capacitance matrix & Eq. (9):
  `rlsr2GainStep_diagonal_capacitance_eq`, `rlsr2GainStep_sub_rlsr2DecomposedGainStep`,
  `isStrictlyDiagDominant_capacitanceMatrix_of_lt`,
  `eventually_isStrictlyDiagDominant_capacitance_atTop`,
  `eventually_isStrictlyDiagDominant_capacitance_infoMatrix`, `rlsr2DecomposedGainStep_zero`,
  `tendsto_rlsr2DecomposedGainStep_atTop`.

## Formalization Notes

Eq. (9) in `arXiv:2507.11095v1` carries an extra transpose superscript on the trailing regressor
`φ̃_{k-w}` in its downdate denominator; `rlsr2DecomposedGainStep` uses the dimensionally consistent
quadratic form `φ̃_{k-w}ᵀ Γ_{k-1} φ̃_{k-w}`.
-/

public section

namespace Papers.arxiv_2507_11095

open scoped Matrix

/-! ### Scaled vs. unscaled signature conditioning (Section 2, lines 236–240) -/

section SignConditioning

/-- Determinant of `rankTwoSignMatrix` is identically `-1`, independent of `λ` and `w`. -/
@[simp, grind =]
theorem rankTwoSignMatrix_det : rankTwoSignMatrix.det = -1 := by
  rw [rankTwoSignMatrix_def, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

/-- By contrast, placing `-λ ^ w` into the unscaled signature `diag(1, -λ ^ w)` yields determinant
`-λ ^ w`, which vanishes as `w → ∞` for `0 ≤ λ < 1`. -/
theorem tendsto_det_unscaledSignMatrix_atTop {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (∀ w : ℕ, (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else -lam ^ w)).det =
        -lam ^ w) ∧
      Filter.Tendsto
        (fun w : ℕ ↦ (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else -lam ^ w)).det)
        Filter.atTop (nhds 0) := by
  have hdet : ∀ w : ℕ,
      (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else -lam ^ w)).det =
        -lam ^ w := fun w ↦ by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  refine ⟨hdet, ?_⟩
  simp_rw [hdet]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).neg

end SignConditioning

/-! ### Nonrecursive Richardson power-series parameter refinement (Eq. (8)) -/

section Richardson

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sum_range_pow_mul_one_sub {R : Type*} [Ring R] (x : R) (m : ℕ) :
    (∑ j ∈ Finset.range m, x ^ j) * (1 - x) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

/-- **Exact algebraic error identity for the Richardson partial sum** (Eq. (8)):
for any solution `A *ᵥ θ_star = b`,
`richardsonPartialSum G₀ A b θ₀ i_star - θ_star =
(invError G₀ A) ^ (i_star + 1) *ᵥ (θ₀ - θ_star)`. -/
theorem richardsonPartialSum_sub_of_mulVec_eq (G₀ A : Matrix n n ℝ) (b θ₀ θ_star : n → ℝ)
    (i_star : ℕ) (hsol : A *ᵥ θ_star = b) :
    richardsonPartialSum G₀ A b θ₀ i_star - θ_star =
      (invError G₀ A) ^ (i_star + 1) *ᵥ (θ₀ - θ_star) := by
  rw [richardsonPartialSum_def]
  have hres : G₀ *ᵥ (A *ᵥ θ₀ - b) = (1 - invError G₀ A) *ᵥ (θ₀ - θ_star) := by
    rw [invError_def, sub_sub_cancel, ← hsol, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hres, Matrix.mulVec_mulVec, ← invError_def,
    sum_range_pow_mul_one_sub (invError G₀ A) (i_star + 1), Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply]
  ring

/-- **Exact Richardson error relative to `A⁻¹ *ᵥ b`** whenever `IsUnit A`. -/
theorem richardsonPartialSum_sub_inv_mulVec (G₀ A : Matrix n n ℝ) (b θ₀ : n → ℝ) (i_star : ℕ)
    (hA : IsUnit A) :
    richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b =
      (invError G₀ A) ^ (i_star + 1) *ᵥ (θ₀ - A⁻¹ *ᵥ b) := by
  refine richardsonPartialSum_sub_of_mulVec_eq G₀ A b θ₀ (A⁻¹ *ᵥ b) i_star ?_
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

/-- **Initialized Richardson error identity** (`θ₀ = G₀ *ᵥ b`, line 315):
for any solution `A *ᵥ θ_star = b`,
`richardsonPartialSum G₀ A b (G₀ *ᵥ b) i_star - θ_star =
-((invError G₀ A) ^ (i_star + 2) *ᵥ θ_star)`. -/
theorem richardsonPartialSum_sub_of_init_eq (G₀ A : Matrix n n ℝ) (b θ_star : n → ℝ)
    (i_star : ℕ) (hsol : A *ᵥ θ_star = b) :
    richardsonPartialSum G₀ A b (G₀ *ᵥ b) i_star - θ_star =
      -((invError G₀ A) ^ (i_star + 2) *ᵥ θ_star) := by
  rw [richardsonPartialSum_sub_of_mulVec_eq G₀ A b (G₀ *ᵥ b) θ_star i_star hsol]
  have hinit : G₀ *ᵥ b - θ_star = -(invError G₀ A *ᵥ θ_star) := by
    rw [← hsol, Matrix.mulVec_mulVec, invError_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  rw [hinit, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← pow_succ]

/-- **Neumann partial-inverse residual** underlying Eq. (8):
if `IsUnit A`, then `(∑ j ∈ range (i_star + 1), (invError G₀ A) ^ j) * G₀ - A⁻¹ =
-((invError G₀ A) ^ (i_star + 1) * A⁻¹)`. -/
theorem sum_pow_invError_mul_sub_inv (G₀ A : Matrix n n ℝ) (i_star : ℕ) (hA : IsUnit A) :
    (∑ j ∈ Finset.range (i_star + 1), (invError G₀ A) ^ j) * G₀ - A⁻¹ =
      -((invError G₀ A) ^ (i_star + 1) * A⁻¹) := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hid :
      ((∑ j ∈ Finset.range (i_star + 1), (invError G₀ A) ^ j) * G₀) * A =
        1 - (invError G₀ A) ^ (i_star + 1) := by
    rw [Matrix.mul_assoc, show G₀ * A = 1 - invError G₀ A by rw [invError_def, sub_sub_cancel],
      sum_range_pow_mul_one_sub]
  calc
    (∑ j ∈ Finset.range (i_star + 1), (invError G₀ A) ^ j) * G₀ - A⁻¹
        = ((∑ j ∈ Finset.range (i_star + 1), (invError G₀ A) ^ j) * G₀) * (A * A⁻¹) -
            A⁻¹ := by rw [Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
    _ = ((∑ j ∈ Finset.range (i_star + 1), (invError G₀ A) ^ j) * G₀ * A) * A⁻¹ - A⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (1 - (invError G₀ A) ^ (i_star + 1)) * A⁻¹ - A⁻¹ := by rw [hid]
    _ = -((invError G₀ A) ^ (i_star + 1) * A⁻¹) := by
          rw [Matrix.sub_mul, Matrix.one_mul]; abel

private lemma isUnit_factors_of_isUnit_mul {G₀ A : Matrix n n ℝ} (hGA : IsUnit (G₀ * A)) :
    IsUnit G₀ ∧ IsUnit A := by
  have hdet : IsUnit (G₀.det * A.det) := by
    rw [← Matrix.det_mul]
    exact (Matrix.isUnit_iff_isUnit_det (G₀ * A)).mp hGA
  rw [isUnit_iff_ne_zero, mul_ne_zero_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det G₀).mpr (isUnit_iff_ne_zero.mpr hdet.1),
    (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet.2)⟩

section LinftyRichardson

open scoped Matrix.Norms.Operator

/-- In the matrix `ℓ_∞` operator norm, `‖invError G₀ A‖ < 1` guarantees invertibility of `G₀ * A`,
`G₀`, and `A`. -/
theorem isUnit_of_linfty_opNorm_invError_lt_one {G₀ A : Matrix n n ℝ}
    (hF : ‖invError G₀ A‖ < 1) : IsUnit (G₀ * A) ∧ IsUnit G₀ ∧ IsUnit A := by
  have hinj : Function.Injective (G₀ * A).mulVec := by
    intro u w huw
    have hv : (G₀ * A) *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
    by_contra hne
    have hv0 : u - w ≠ 0 := sub_ne_zero.mpr hne
    have hv_pos : 0 < ‖u - w‖ := norm_pos_iff.mpr hv0
    have hv_eq : u - w = invError G₀ A *ᵥ (u - w) := by
      rw [invError_def, Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
    have hle : ‖u - w‖ ≤ ‖invError G₀ A‖ * ‖u - w‖ := by
      conv_lhs => rw [hv_eq]
      exact Matrix.linfty_opNorm_mulVec _ _
    have hlt : ‖invError G₀ A‖ * ‖u - w‖ < 1 * ‖u - w‖ := mul_lt_mul_of_pos_right hF hv_pos
    linarith
  have hGA : IsUnit (G₀ * A) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨hGA, isUnit_factors_of_isUnit_mul hGA⟩

/-- **Quantitative `ℓ_∞` error bound for Richardson iteration** (Eq. (8)):
if `‖invError G₀ A‖ < 1`, then `IsUnit A` and
`‖richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b‖ ≤
‖invError G₀ A‖ ^ (i_star + 1) * ‖θ₀ - A⁻¹ *ᵥ b‖`. -/
theorem linfty_opNorm_richardsonPartialSum_sub_le (G₀ A : Matrix n n ℝ) (b θ₀ : n → ℝ)
    (i_star : ℕ) (hF : ‖invError G₀ A‖ < 1) :
    IsUnit A ∧
      ‖richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b‖ ≤
        ‖invError G₀ A‖ ^ (i_star + 1) * ‖θ₀ - A⁻¹ *ᵥ b‖ := by
  have hA := (isUnit_of_linfty_opNorm_invError_lt_one hF).2.2
  refine ⟨hA, ?_⟩
  rw [richardsonPartialSum_sub_inv_mulVec G₀ A b θ₀ i_star hA]
  refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
  gcongr
  exact norm_pow_le' _ (Nat.succ_pos i_star)

/-- **Convergence of nonrecursive Richardson iteration** (Eq. (8)) in the `ℓ_∞` operator norm:
whenever `‖invError G₀ A‖ < 1`, both `richardsonPartialSum G₀ A b θ₀ i_star → A⁻¹ *ᵥ b` and
`(∑ j ∈ range (i_star + 1), (invError G₀ A) ^ j) * G₀ → A⁻¹` as `i_star → ∞`. -/
theorem tendsto_richardsonPartialSum_of_linfty_opNorm_lt_one (G₀ A : Matrix n n ℝ)
    (b θ₀ : n → ℝ) (hF : ‖invError G₀ A‖ < 1) :
    Filter.Tendsto (richardsonPartialSum G₀ A b θ₀) Filter.atTop (nhds (A⁻¹ *ᵥ b)) ∧
      Filter.Tendsto
        (fun i_star : ℕ ↦ (∑ j ∈ Finset.range (i_star + 1), (invError G₀ A) ^ j) * G₀)
        Filter.atTop (nhds A⁻¹) := by
  have hA := (isUnit_of_linfty_opNorm_invError_lt_one hF).2.2
  have hpow : Filter.Tendsto (fun i_star : ℕ ↦ ‖invError G₀ A‖ ^ (i_star + 1)) Filter.atTop
      (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hF).comp (Filter.tendsto_add_atTop_nat 1)
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i_star ↦ (linfty_opNorm_richardsonPartialSum_sub_le G₀ A b θ₀ i_star hF).2) ?_
    simpa using hpow.mul_const ‖θ₀ - A⁻¹ *ᵥ b‖
  · change Filter.Tendsto
        (fun i_star i j ↦ ((∑ k ∈ Finset.range (i_star + 1), (invError G₀ A) ^ k) * G₀) i j)
        Filter.atTop (nhds fun i j ↦ A⁻¹ i j)
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have hnorm : ∀ i_star : ℕ,
        ‖((∑ k ∈ Finset.range (i_star + 1), (invError G₀ A) ^ k) * G₀) i j - A⁻¹ i j‖ ≤
          ‖invError G₀ A‖ ^ (i_star + 1) * ‖A⁻¹‖ := fun i_star ↦ by
      have h1 := Matrix.norm_apply_le_linfty_opNorm
        ((∑ k ∈ Finset.range (i_star + 1), (invError G₀ A) ^ k) * G₀ - A⁻¹) i j
      rw [Matrix.sub_apply, sum_pow_invError_mul_sub_inv G₀ A i_star hA, norm_neg] at h1
      exact h1.trans ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos i_star)) (norm_nonneg _)))
    have hsub : Filter.Tendsto
        (fun i_star ↦ ((∑ k ∈ Finset.range (i_star + 1), (invError G₀ A) ^ k) * G₀) i j - A⁻¹ i j)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
      simpa using hpow.mul_const ‖A⁻¹‖
    simpa using hsub.add_const (A⁻¹ i j)

/-- **Guaranteed Richardson contraction under the Figure 1 threshold `‖F₀‖_∞ ≤ 0.8`** (line 340):
if `‖invError G₀ A‖ ≤ 4 / 5`, then `IsUnit A`,
`‖richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b‖ ≤ (4 / 5) ^ (i_star + 1) * ‖θ₀ - A⁻¹ *ᵥ b‖`,
and `richardsonPartialSum G₀ A b θ₀ → A⁻¹ *ᵥ b`. -/
theorem linfty_opNorm_richardsonPartialSum_sub_le_four_fifths (G₀ A : Matrix n n ℝ)
    (b θ₀ : n → ℝ) (hF : ‖invError G₀ A‖ ≤ (4 / 5 : ℝ)) :
    IsUnit A ∧
      (∀ i_star : ℕ,
        ‖richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b‖ ≤
          (4 / 5 : ℝ) ^ (i_star + 1) * ‖θ₀ - A⁻¹ *ᵥ b‖) ∧
      Filter.Tendsto (richardsonPartialSum G₀ A b θ₀) Filter.atTop (nhds (A⁻¹ *ᵥ b)) := by
  have hFlt : ‖invError G₀ A‖ < 1 := hF.trans_lt (by norm_num)
  refine ⟨(isUnit_of_linfty_opNorm_invError_lt_one hFlt).2.2, fun i_star ↦ ?_,
    (tendsto_richardsonPartialSum_of_linfty_opNorm_lt_one G₀ A b θ₀ hFlt).1⟩
  refine (linfty_opNorm_richardsonPartialSum_sub_le G₀ A b θ₀ i_star hFlt).2.trans ?_
  gcongr

end LinftyRichardson

section L2Richardson

open scoped Matrix.Norms.L2Operator

/-- In the Euclidean spectral (`L2Operator`) matrix norm, `‖invError G₀ A‖ < 1` guarantees
invertibility of `G₀ * A`, `G₀`, and `A`. -/
theorem isUnit_of_l2_opNorm_invError_lt_one {G₀ A : Matrix n n ℝ} (hF : ‖invError G₀ A‖ < 1) :
    IsUnit (G₀ * A) ∧ IsUnit G₀ ∧ IsUnit A := by
  have hinj : Function.Injective (G₀ * A).mulVec := by
    intro u w huw
    have hv : (G₀ * A) *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
    by_contra hne
    have hv0 : u - w ≠ 0 := sub_ne_zero.mpr hne
    set v₂ : EuclideanSpace ℝ n := WithLp.toLp 2 (u - w)
    have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hv0 (congrArg WithLp.ofLp h0)
    have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
    have hv_eq : v₂ = (invError G₀ A).toEuclideanLin v₂ := by
      apply WithLp.ofLp_injective 2
      change u - w = invError G₀ A *ᵥ (u - w)
      rw [invError_def, Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
    have hle : ‖v₂‖ ≤ ‖invError G₀ A‖ * ‖v₂‖ := by
      conv_lhs => rw [hv_eq]
      rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) (invError G₀ A)]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (invError G₀ A)).le_opNorm v₂
    have hlt : ‖invError G₀ A‖ * ‖v₂‖ < 1 * ‖v₂‖ := mul_lt_mul_of_pos_right hF hv₂_pos
    linarith
  have hGA : IsUnit (G₀ * A) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨hGA, isUnit_factors_of_isUnit_mul hGA⟩

/-- **Quantitative Euclidean error bound for Richardson iteration** (Eq. (8)):
if `‖invError G₀ A‖ < 1` in the `L2Operator` norm, then `IsUnit A` and
`‖WithLp.toLp 2 (richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b)‖ ≤
‖invError G₀ A‖ ^ (i_star + 1) * ‖WithLp.toLp 2 (θ₀ - A⁻¹ *ᵥ b)‖`. -/
theorem l2_norm_richardsonPartialSum_sub_le (G₀ A : Matrix n n ℝ) (b θ₀ : n → ℝ)
    (i_star : ℕ) (hF : ‖invError G₀ A‖ < 1) :
    IsUnit A ∧
      ‖WithLp.toLp 2 (richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b)‖ ≤
        ‖invError G₀ A‖ ^ (i_star + 1) * ‖WithLp.toLp 2 (θ₀ - A⁻¹ *ᵥ b)‖ := by
  have hA := (isUnit_of_l2_opNorm_invError_lt_one hF).2.2
  refine ⟨hA, ?_⟩
  have hdiff : WithLp.toLp 2 (richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((invError G₀ A) ^ (i_star + 1))
        (WithLp.toLp 2 (θ₀ - A⁻¹ *ᵥ b)) := by
    apply WithLp.ofLp_injective 2
    exact richardsonPartialSum_sub_inv_mulVec G₀ A b θ₀ i_star hA
  rw [hdiff]
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) ((invError G₀ A) ^ (i_star + 1))).le_opNorm
    (WithLp.toLp 2 (θ₀ - A⁻¹ *ᵥ b))
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
  refine hle.trans ?_
  gcongr
  exact norm_pow_le' _ (Nat.succ_pos i_star)

/-- **Convergence of Richardson iteration in the Euclidean spectral (`L2Operator`) norm**:
if `‖invError G₀ A‖ < 1`, then `richardsonPartialSum G₀ A b θ₀ → A⁻¹ *ᵥ b` as `i_star → ∞`. -/
theorem tendsto_richardsonPartialSum_of_l2_opNorm_lt_one (G₀ A : Matrix n n ℝ) (b θ₀ : n → ℝ)
    (hF : ‖invError G₀ A‖ < 1) :
    Filter.Tendsto (richardsonPartialSum G₀ A b θ₀) Filter.atTop (nhds (A⁻¹ *ᵥ b)) := by
  have hpow : Filter.Tendsto (fun i_star : ℕ ↦ ‖invError G₀ A‖ ^ (i_star + 1)) Filter.atTop
      (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hF).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto
      (fun i_star : ℕ ↦ WithLp.toLp 2 (richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i_star ↦ (l2_norm_richardsonPartialSum_sub_le G₀ A b θ₀ i_star hF).2) ?_
    simpa using hpow.mul_const ‖WithLp.toLp 2 (θ₀ - A⁻¹ *ᵥ b)‖
  rw [tendsto_pi_nhds]
  intro i
  have hcoord : Filter.Tendsto
      (fun i_star : ℕ ↦ richardsonPartialSum G₀ A b θ₀ i_star i - (A⁻¹ *ᵥ b) i)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i_star ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp h2)
    simpa using PiLp.norm_apply_le
      (WithLp.toLp 2 (richardsonPartialSum G₀ A b θ₀ i_star - A⁻¹ *ᵥ b)) i
  simpa using hcoord.add_const ((A⁻¹ *ᵥ b) i)

end L2Richardson

end Richardson

/-! ### Newton–Schulz one-step and multi-step corrections (Section 3, Figure 1) -/

section NewtonSchulz

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Link between `newtonSchulzStep Γ A` and `Matrix.benIsraelStep A Γ`. -/
theorem newtonSchulzStep_eq_benIsraelStep (Γ A : Matrix n n ℝ) :
    newtonSchulzStep Γ A = Matrix.benIsraelStep A Γ := by
  rw [newtonSchulzStep_def, Matrix.benIsraelStep_eq_sub_mul, two_smul]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul]
  abel

/-- **Exact residual squaring law for one Newton–Schulz correction** (lines 322, 339):
`invError (newtonSchulzStep Γ A) A = (invError Γ A) ^ 2`. -/
theorem invError_newtonSchulzStep (Γ A : Matrix n n ℝ) :
    invError (newtonSchulzStep Γ A) A = (invError Γ A) ^ 2 := by
  rw [invError_def, invError_def, newtonSchulzStep_eq_benIsraelStep]
  exact Matrix.one_sub_benIsraelStep_mul A Γ

/-- **Doubly-exponential residual power law for iterated Newton–Schulz corrections**:
`invError ((fun X ↦ newtonSchulzStep X A)^[k] Γ) A = (invError Γ A) ^ (2 ^ k)`. -/
theorem invError_iterate_newtonSchulzStep (Γ A : Matrix n n ℝ) (k : ℕ) :
    invError ((fun X ↦ newtonSchulzStep X A)^[k] Γ) A = (invError Γ A) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', invError_newtonSchulzStep, ih, ← pow_mul, ← pow_succ]

section LinftyNewtonSchulz

open scoped Matrix.Norms.Operator

/-- **`ℓ_∞` quadratic error contraction for one Newton–Schulz correction** (lines 339–340):
`‖invError (newtonSchulzStep Γ A) A‖ ≤ ‖invError Γ A‖ ^ 2`. -/
theorem linfty_opNorm_invError_newtonSchulzStep_le (Γ A : Matrix n n ℝ) :
    ‖invError (newtonSchulzStep Γ A) A‖ ≤ ‖invError Γ A‖ ^ 2 := by
  rw [invError_newtonSchulzStep]
  exact norm_pow_le' _ (by decide : 0 < 2)

/-- **`ℓ_∞` threshold preservation** (Figure 1, `r = 0.8 = 4 / 5`, line 340):
if `‖invError Γ A‖ ≤ r` and `r ≤ 1`, then one Newton–Schulz correction satisfies
`‖invError (newtonSchulzStep Γ A) A‖ ≤ r ^ 2` and `≤ r`. -/
theorem linfty_opNorm_invError_newtonSchulzStep_le_of_le (Γ A : Matrix n n ℝ) {r : ℝ}
    (hr1 : r ≤ 1) (hF : ‖invError Γ A‖ ≤ r) :
    ‖invError (newtonSchulzStep Γ A) A‖ ≤ r ^ 2 ∧ ‖invError (newtonSchulzStep Γ A) A‖ ≤ r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hF
  have hsq : ‖invError (newtonSchulzStep Γ A) A‖ ≤ r ^ 2 :=
    (linfty_opNorm_invError_newtonSchulzStep_le Γ A).trans (pow_le_pow_left₀ (norm_nonneg _) hF 2)
  exact ⟨hsq, hsq.trans (by nlinarith)⟩

/-- **`ℓ_∞` quadratic convergence of iterated Newton–Schulz corrections to `A⁻¹`**:
if `‖invError Γ A‖ < 1`, then `IsUnit A`,
`‖(fun X ↦ newtonSchulzStep X A)^[k] Γ - A⁻¹‖ ≤ ‖invError Γ A‖ ^ (2 ^ k) * ‖A⁻¹‖`, and
`(fun k ↦ (fun X ↦ newtonSchulzStep X A)^[k] Γ) → A⁻¹` as `k → ∞`. -/
theorem tendsto_iterate_newtonSchulzStep_linfty (Γ A : Matrix n n ℝ)
    (hF : ‖invError Γ A‖ < 1) :
    IsUnit A ∧
      (∀ k : ℕ, ‖(fun X ↦ newtonSchulzStep X A)^[k] Γ - A⁻¹‖ ≤
        ‖invError Γ A‖ ^ (2 ^ k) * ‖A⁻¹‖) ∧
      Filter.Tendsto (fun k : ℕ ↦ (fun X ↦ newtonSchulzStep X A)^[k] Γ)
        Filter.atTop (nhds A⁻¹) := by
  have hA := (isUnit_of_linfty_opNorm_invError_lt_one hF).2.2
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hbound : ∀ k : ℕ, ‖(fun X ↦ newtonSchulzStep X A)^[k] Γ - A⁻¹‖ ≤
      ‖invError Γ A‖ ^ (2 ^ k) * ‖A⁻¹‖ := fun k ↦ by
    have hdiff : (fun X ↦ newtonSchulzStep X A)^[k] Γ - A⁻¹ =
        -(invError ((fun X ↦ newtonSchulzStep X A)^[k] Γ) A * A⁻¹) := by
      rw [invError_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
      abel
    rw [hdiff, norm_neg, invError_iterate_newtonSchulzStep Γ A k]
    exact (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' _ (pow_pos (by decide : 0 < 2) k)) (norm_nonneg _))
  refine ⟨hA, hbound, ?_⟩
  change Filter.Tendsto
      (fun k i j ↦ ((fun X ↦ newtonSchulzStep X A)^[k] Γ) i j)
      Filter.atTop (nhds fun i j ↦ A⁻¹ i j)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ‖invError Γ A‖ ^ (2 ^ k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hF).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  have hsub : Filter.Tendsto
      (fun k : ℕ ↦ ((fun X ↦ newtonSchulzStep X A)^[k] Γ) i j - A⁻¹ i j)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hpow.mul_const ‖A⁻¹‖)
    have h1 := Matrix.norm_apply_le_linfty_opNorm
      ((fun X ↦ newtonSchulzStep X A)^[k] Γ - A⁻¹) i j
    rw [Matrix.sub_apply] at h1
    exact h1.trans (hbound k)
  simpa using hsub.add_const (A⁻¹ i j)

end LinftyNewtonSchulz

section L2NewtonSchulz

open scoped Matrix.Norms.L2Operator

/-- **Euclidean spectral (`L2Operator`) quadratic error contraction** for one Newton–Schulz
correction: `‖invError (newtonSchulzStep Γ A) A‖ ≤ ‖invError Γ A‖ ^ 2`. -/
theorem l2_opNorm_invError_newtonSchulzStep_le (Γ A : Matrix n n ℝ) :
    ‖invError (newtonSchulzStep Γ A) A‖ ≤ ‖invError Γ A‖ ^ 2 := by
  rw [invError_newtonSchulzStep]
  exact norm_pow_le' _ (by decide : 0 < 2)

end L2NewtonSchulz

end NewtonSchulz

/-! ### Decomposed parallel RLSR2 and SDD capacitance matrix (Eq. (9)) -/

section DecomposedParallelAndSDD

variable {n : Type*} [Fintype n]

private lemma col_dotProduct_mulVec_col (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (a b : Fin 2) :
    (Qᵀ * Γ * Q) a b = Q.col a ⬝ᵥ (Γ *ᵥ Q.col b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec_apply_eq_sum,
    Matrix.col_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Entry `(0, 0)` of `capacitanceMatrix Γ Q lam` equals `lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0)`. -/
@[simp, grind =]
theorem capacitanceMatrix_apply_zero_zero (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    capacitanceMatrix Γ Q lam 0 0 = lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0) := by
  rw [capacitanceMatrix_def, Matrix.add_apply, Matrix.smul_apply, rankTwoSignMatrix_apply]
  simp [col_dotProduct_mulVec_col]

/-- Entry `(0, 1)` of `capacitanceMatrix Γ Q lam` equals `Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 1)`. -/
@[simp, grind =]
theorem capacitanceMatrix_apply_zero_one (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    capacitanceMatrix Γ Q lam 0 1 = Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 1) := by
  rw [capacitanceMatrix_def, Matrix.add_apply, Matrix.smul_apply, rankTwoSignMatrix_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [h01, col_dotProduct_mulVec_col]

/-- Entry `(1, 0)` of `capacitanceMatrix Γ Q lam` equals `Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 0)`. -/
@[simp, grind =]
theorem capacitanceMatrix_apply_one_zero (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    capacitanceMatrix Γ Q lam 1 0 = Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 0) := by
  rw [capacitanceMatrix_def, Matrix.add_apply, Matrix.smul_apply, rankTwoSignMatrix_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [h10, col_dotProduct_mulVec_col]

/-- Entry `(1, 1)` of `capacitanceMatrix Γ Q lam` equals `-lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1)`. -/
@[simp, grind =]
theorem capacitanceMatrix_apply_one_one (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    capacitanceMatrix Γ Q lam 1 1 = -lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1) := by
  rw [capacitanceMatrix_def, Matrix.add_apply, Matrix.smul_apply, rankTwoSignMatrix_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [h10, col_dotProduct_mulVec_col]

omit [Fintype n] in
private lemma col_mulVec_diagonal_mul_transpose (Q : Matrix n (Fin 2) ℝ) (d : Fin 2 → ℝ) :
    Q * Matrix.diagonal d * Qᵀ =
      d 0 • Matrix.vecMulVec (Q.col 0) (Q.col 0) +
        d 1 • Matrix.vecMulVec (Q.col 1) (Q.col 1) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply, smul_eq_mul]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01, h10, ↓reduceIte, mul_zero, add_zero, zero_add]
  ring

private lemma mul_vecMulVec_self_mul (Γ : Matrix n n ℝ) (u : n → ℝ) :
    Γ * Matrix.vecMulVec u u * Γ = Matrix.vecMulVec (Γ *ᵥ u) (u ᵥ* Γ) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec_apply_eq_sum, Matrix.vecMul,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The diagonal part `Matrix.diagonal (Matrix.diag (capacitanceMatrix Γ Q lam))` is invertible iff
both diagonal capacitance entries `lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0)` and
`-lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1)` are nonzero. -/
theorem isUnit_diagonal_diag_capacitanceMatrix_iff (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (lam : ℝ) :
    IsUnit (Matrix.diagonal (Matrix.diag (capacitanceMatrix Γ Q lam))) ↔
      lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0) ≠ 0 ∧ -lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero,
    mul_ne_zero_iff]
  simp only [Matrix.diag_apply, capacitanceMatrix_apply_zero_zero,
    capacitanceMatrix_apply_one_one]

/-- **Derivation of decomposed parallel RLSR2** (Eq. (9)):
replacing `capacitanceMatrix Γ Q lam` in `rlsr2GainStep` with its diagonal part yields
`rlsr2DecomposedGainStep Γ (Q.col 0) (Q.col 1) lam` whenever both diagonal entries are nonzero. -/
theorem rlsr2GainStep_diagonal_capacitance_eq (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (lam : ℝ) (h0 : lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0) ≠ 0)
    (h1 : -lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1) ≠ 0) :
    lam⁻¹ • (Γ - Γ * Q * (Matrix.diagonal (Matrix.diag (capacitanceMatrix Γ Q lam)))⁻¹ * Qᵀ * Γ) =
      rlsr2DecomposedGainStep Γ (Q.col 0) (Q.col 1) lam := by
  set D_S := Matrix.diagonal (Matrix.diag (capacitanceMatrix Γ Q lam))
  set d₀ : ℝ := lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0)
  set d₁ : ℝ := -lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1)
  have hDinv : D_S⁻¹ = Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then d₀⁻¹ else d₁⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d₀, d₁, mul_inv_cancel₀ h0, mul_inv_cancel₀ h1]
  have hmid :
      Γ * Q * D_S⁻¹ * Qᵀ * Γ =
        d₀⁻¹ • Matrix.vecMulVec (Γ *ᵥ Q.col 0) (Q.col 0 ᵥ* Γ) +
          d₁⁻¹ • Matrix.vecMulVec (Γ *ᵥ Q.col 1) (Q.col 1 ᵥ* Γ) := by
    calc
      Γ * Q * D_S⁻¹ * Qᵀ * Γ = Γ * (Q * D_S⁻¹ * Qᵀ) * Γ := by simp only [Matrix.mul_assoc]
      _ = Γ * (d₀⁻¹ • Matrix.vecMulVec (Q.col 0) (Q.col 0) +
            d₁⁻¹ • Matrix.vecMulVec (Q.col 1) (Q.col 1)) * Γ := by
          rw [hDinv, col_mulVec_diagonal_mul_transpose]
          simp
      _ = d₀⁻¹ • (Γ * Matrix.vecMulVec (Q.col 0) (Q.col 0) * Γ) +
            d₁⁻¹ • (Γ * Matrix.vecMulVec (Q.col 1) (Q.col 1) * Γ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = d₀⁻¹ • Matrix.vecMulVec (Γ *ᵥ Q.col 0) (Q.col 0 ᵥ* Γ) +
            d₁⁻¹ • Matrix.vecMulVec (Γ *ᵥ Q.col 1) (Q.col 1 ᵥ* Γ) := by
          rw [mul_vecMulVec_self_mul, mul_vecMulVec_self_mul]
  rw [hmid, rlsr2DecomposedGainStep_def]
  congr 1
  simp only [d₀, d₁]
  abel

/-- **Exact difference between full RLSR2 (Eq. (4)) and decomposed parallel RLSR2 (Eq. (9))**,
controlled by the off-diagonal capacitance matrix `S - diag(S)`. -/
theorem rlsr2GainStep_sub_rlsr2DecomposedGainStep (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (lam : ℝ) (hS : IsUnit (capacitanceMatrix Γ Q lam))
    (h0 : lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0) ≠ 0)
    (h1 : -lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1) ≠ 0) :
    rlsr2GainStep Γ Q lam - rlsr2DecomposedGainStep Γ (Q.col 0) (Q.col 1) lam =
      lam⁻¹ •
        (Γ * Q *
          ((capacitanceMatrix Γ Q lam)⁻¹ *
            (capacitanceMatrix Γ Q lam -
              Matrix.diagonal (Matrix.diag (capacitanceMatrix Γ Q lam))) *
            (Matrix.diagonal (Matrix.diag (capacitanceMatrix Γ Q lam)))⁻¹) *
          Qᵀ * Γ) := by
  set S := capacitanceMatrix Γ Q lam
  set D_S := Matrix.diagonal (Matrix.diag S)
  have hD : IsUnit D_S := (isUnit_diagonal_diag_capacitanceMatrix_iff Γ Q lam).mpr ⟨h0, h1⟩
  have hres : D_S⁻¹ - S⁻¹ = S⁻¹ * (S - D_S) * D_S⁻¹ := by
    simpa [Matrix.mul_assoc] using (Matrix.inv_sub_inv_eq_right hS hD)
  rw [← rlsr2GainStep_diagonal_capacitance_eq Γ Q lam h0 h1, rlsr2GainStep_def, ← smul_sub]
  congr 1
  calc
    Γ - Γ * Q * S⁻¹ * Qᵀ * Γ - (Γ - Γ * Q * D_S⁻¹ * Qᵀ * Γ)
        = Γ * Q * D_S⁻¹ * Qᵀ * Γ - Γ * Q * S⁻¹ * Qᵀ * Γ := by abel
    _ = Γ * Q * (D_S⁻¹ - S⁻¹) * Qᵀ * Γ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Γ * Q * (S⁻¹ * (S - D_S) * D_S⁻¹) * Qᵀ * Γ := by rw [hres]

/-- Explicit SDD sufficient threshold for `capacitanceMatrix Γ Q lam`. -/
theorem isStrictlyDiagDominant_capacitanceMatrix_of_lt (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (lam : ℝ)
    (h01 : |Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 1)| < |lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0)|)
    (h02 : |Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 0)| < |lam + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0)|)
    (h10 : |Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 0)| < |-lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1)|)
    (h12 : |Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 1)| < |-lam + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1)|) :
    (capacitanceMatrix Γ Q lam).IsStrictlyRowDiagDominant ∧
      (capacitanceMatrix Γ Q lam).IsStrictlyColDiagDominant ∧
      IsUnit (capacitanceMatrix Γ Q lam) := by
  set S := capacitanceMatrix Γ Q lam
  have hrow : S.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    fin_cases i
    · simpa [S, Matrix.offDiagRowSum_def, Fin.sum_univ_two, Real.norm_eq_abs] using h01
    · simpa [S, Matrix.offDiagRowSum_def, Fin.sum_univ_two, Real.norm_eq_abs] using h10
  have hcol : S.IsStrictlyColDiagDominant := by
    rw [Matrix.isStrictlyColDiagDominant_iff]
    intro j
    fin_cases j
    · simpa [S, Matrix.offDiagColSum_def, Fin.sum_univ_two, Real.norm_eq_abs] using h02
    · simpa [S, Matrix.offDiagColSum_def, Fin.sum_univ_two, Real.norm_eq_abs] using h12
  exact ⟨hrow, hcol, hrow.isUnit⟩

private lemma tendsto_dotProduct_mulVec_of_tendsto_zero {u : ℕ → n → ℝ} (Γ : Matrix n n ℝ)
    (v : n → ℝ) (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun w ↦ v ⬝ᵥ (Γ *ᵥ u w)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun w ↦ u w ⬝ᵥ (Γ *ᵥ v)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun w ↦ u w ⬝ᵥ (Γ *ᵥ u w)) Filter.atTop (nhds 0) := by
  have hdot : ∀ a : ℕ → n → ℝ, ∀ b : ℕ → n → ℝ,
      Filter.Tendsto a Filter.atTop (nhds 0) →
      Filter.Tendsto b Filter.atTop (nhds 0) →
      Filter.Tendsto (fun w ↦ a w ⬝ᵥ (Γ *ᵥ b w)) Filter.atTop (nhds 0) := by
    intro a b ha hb
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum]
    have hterm : ∀ i j : n,
        Filter.Tendsto (fun w ↦ a w i * (Γ i j * b w j)) Filter.atTop (nhds 0) :=
      fun i j ↦ by
        simpa using (tendsto_pi_nhds.mp ha i).mul
          (tendsto_const_nhds.mul (tendsto_pi_nhds.mp hb j))
    have hinner : ∀ i : n,
        Filter.Tendsto (fun w ↦ ∑ j : n, a w i * (Γ i j * b w j)) Filter.atTop (nhds 0) := by
      intro i
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hinner i
    simpa [Finset.mul_sum] using hsum
  refine ⟨?_, ?_, hdot u u hu hu⟩
  · have h1 : Filter.Tendsto (fun w ↦ v ⬝ᵥ (Γ *ᵥ u w)) Filter.atTop (nhds 0) := by
      simp only [dotProduct, Matrix.mulVec_apply_eq_sum]
      have hterm : ∀ i j : n,
          Filter.Tendsto (fun w ↦ v i * (Γ i j * u w j)) Filter.atTop (nhds 0) := fun i j ↦ by
        simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_pi_nhds.mp hu j))
      have hinner : ∀ i : n,
          Filter.Tendsto (fun w ↦ ∑ j : n, v i * (Γ i j * u w j)) Filter.atTop (nhds 0) :=
        fun i ↦ by simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
      simpa [Finset.mul_sum] using tendsto_finsetSum Finset.univ fun i _ ↦ hinner i
    exact h1
  · have h2 : Filter.Tendsto (fun w ↦ u w ⬝ᵥ (Γ *ᵥ v)) Filter.atTop (nhds 0) := by
      simp only [dotProduct]
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        (tendsto_pi_nhds.mp hu i).mul_const ((Γ *ᵥ v) i)
    exact h2

/-- **SDD capacitance matrix for large window `w`** (Section 3, line 330, fixed `Γ`):
when `0 < lam < 1`, `φ` is bounded, and `0 ≤ φ k ⬝ᵥ (Γ *ᵥ φ k)` (for example `Γ.PosSemidef`),
`capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam` is eventually strictly row and column
diagonally dominant (hence invertible). -/
theorem eventually_isStrictlyDiagDominant_capacitance_atTop (Γ : Matrix n n ℝ)
    (φ : ℤ → n → ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℤ)
    (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C)
    (hpos : 0 ≤ φ k ⬝ᵥ (Γ *ᵥ φ k)) :
    ∀ᶠ w : ℕ in Filter.atTop,
      (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam).IsStrictlyRowDiagDominant ∧
        (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam).IsStrictlyColDiagDominant ∧
        IsUnit (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam) := by
  have hu := tendsto_scaledDowndateRegressor_atTop φ hlam0.le hlam1 k hφ
  obtain ⟨h01, h10, h11⟩ := tendsto_dotProduct_mulVec_of_tendsto_zero Γ (φ k) hu
  have hev01 : ∀ᶠ w : ℕ in Filter.atTop,
      |φ k ⬝ᵥ (Γ *ᵥ scaledDowndateRegressor φ w lam k)| < lam / 2 :=
    (Filter.Tendsto.abs h01).eventually (gt_mem_nhds (by linarith))
  have hev10 : ∀ᶠ w : ℕ in Filter.atTop,
      |scaledDowndateRegressor φ w lam k ⬝ᵥ (Γ *ᵥ φ k)| < lam / 2 :=
    (Filter.Tendsto.abs h10).eventually (gt_mem_nhds (by linarith))
  have hev11 : ∀ᶠ w : ℕ in Filter.atTop,
      |scaledDowndateRegressor φ w lam k ⬝ᵥ (Γ *ᵥ scaledDowndateRegressor φ w lam k)| < lam / 4 :=
    (Filter.Tendsto.abs h11).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev01, hev10, hev11] with w hw01 hw10 hw11
  have hd0 : lam / 2 < |lam + φ k ⬝ᵥ (Γ *ᵥ φ k)| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hd1 : lam / 2 < |-lam + scaledDowndateRegressor φ w lam k ⬝ᵥ
      (Γ *ᵥ scaledDowndateRegressor φ w lam k)| := by
    have hneg : -lam + scaledDowndateRegressor φ w lam k ⬝ᵥ
        (Γ *ᵥ scaledDowndateRegressor φ w lam k) < -lam / 2 := by
      linarith [(abs_lt.mp hw11).2]
    rw [abs_of_neg (by linarith)]
    linarith
  exact isStrictlyDiagDominant_capacitanceMatrix_of_lt Γ (rankTwoRegMatrix φ w lam k) lam
    (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw01.trans hd0)
    (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw10.trans hd0)
    (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw10.trans hd1)
    (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw01.trans hd1)

omit [Fintype n] in
private lemma infoMatrix_posSemidef_sub [Finite n] (φ : ℤ → n → ℝ) {w₀ w : ℕ} (hw : w₀ ≤ w)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℤ) :
    (infoMatrix φ w lam k - infoMatrix φ w₀ lam k).PosSemidef := by
  have := Fintype.ofFinite n
  rw [infoMatrix_eq_sum_range, infoMatrix_eq_sum_range, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive (fun m ↦ lam ^ m • Matrix.vecMulVec (φ (k - (m : ℤ)))
      (φ (k - (m : ℤ)))) (Nat.zero_le w₀) hw,
    add_sub_cancel_left]
  refine Matrix.posSemidef_sum _ fun m _ ↦ ?_
  have hvec : (Matrix.vecMulVec (φ (k - (m : ℤ))) (φ (k - (m : ℤ)))).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (φ (k - (m : ℤ)))
  exact hvec.smul (pow_nonneg hlam m)

omit [Fintype n] in
private lemma infoMatrix_mono_posDef [Finite n] (φ : ℤ → n → ℝ) {w₀ w : ℕ} (hw : w₀ ≤ w)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℤ) (hA₀ : (infoMatrix φ w₀ lam k).PosDef) :
    (infoMatrix φ w lam k).PosDef := by
  have heq : infoMatrix φ w lam k =
      infoMatrix φ w₀ lam k + (infoMatrix φ w lam k - infoMatrix φ w₀ lam k) := by
    abel
  rw [heq]
  exact hA₀.add_posSemidef (infoMatrix_posSemidef_sub φ hw hlam k)

section DynamicSDD

open scoped Matrix.Norms.L2Operator

private lemma entry_abs_le_opNorm_inv [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) (i j : n) :
    |A⁻¹ i j| ≤ c⁻¹ := by
  have : Nonempty n := ⟨i⟩
  have hH : A.IsHermitian := hA.isHermitian
  have hAc : c ≤ hH.minEigenvalue := by
    have hv := hH.mulVec_eigenvectorBasis
    obtain ⟨idx, heig⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    set x := (hH.eigenvectorBasis idx).ofLp
    have hx_norm : x ⬝ᵥ x = 1 := by
      have h1 := hH.eigenvectorBasis.norm_eq_one idx
      have hsq : ‖hH.eigenvectorBasis idx‖ ^ 2 = x ⬝ᵥ x := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, x, Real.norm_eq_abs, sq]
      rw [h1, one_pow] at hsq
      exact hsq.symm
    have hx_eig : A *ᵥ x = hH.minEigenvalue • x := by
      rw [← heig]
      simpa [x] using hv idx
    have hq := hlow x
    rw [hx_eig, dotProduct_smul, hx_norm, smul_eq_mul, mul_one, mul_one] at hq
    exact hq
  have hnorm_inv : ‖A⁻¹‖ ≤ c⁻¹ := by
    rw [hA.l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ hc hAc
  have he : |A⁻¹ i j| ≤ ‖A⁻¹‖ := by
    set ej : n → ℝ := Pi.single j 1
    have hej_norm : ‖WithLp.toLp 2 ej‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [ej, Real.norm_eq_abs, Pi.single_apply]
    have hmul : (A⁻¹ *ᵥ ej) i = A⁻¹ i j := by
      simp [ej, Matrix.mulVec_single]
    have hi_le : |A⁻¹ i j| ≤ ‖WithLp.toLp 2 (A⁻¹ *ᵥ ej)‖ := by
      rw [← hmul]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (A⁻¹ *ᵥ ej)) i
    have hop : ‖WithLp.toLp 2 (A⁻¹ *ᵥ ej)‖ ≤ ‖A⁻¹‖ := by
      have hlin : WithLp.toLp 2 (A⁻¹ *ᵥ ej) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (WithLp.toLp 2 ej) := rfl
      rw [hlin]
      simpa [hej_norm, Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm (WithLp.toLp 2 ej)
    exact hi_le.trans hop
  exact he.trans hnorm_inv

end DynamicSDD

/-- **SDD capacitance matrix for large window `w` along the actual RLSR2 sequence
`Γ_w = (infoMatrix φ w lam (k - 1))⁻¹`** (Section 3, line 330):
if `0 < lam < 1`, `φ` is bounded, and `infoMatrix φ w₀ lam (k - 1)` is positive definite at some
baseline window `w₀`, then
`capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k) lam`
is eventually strictly row and column diagonally dominant (hence invertible) as `w → ∞`. -/
theorem eventually_isStrictlyDiagDominant_capacitance_infoMatrix [DecidableEq n]
    (φ : ℤ → n → ℝ) {w₀ : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℤ)
    (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C)
    (hA₀ : (infoMatrix φ w₀ lam (k - 1)).PosDef) :
    ∀ᶠ w : ℕ in Filter.atTop,
      (capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹
          (rankTwoRegMatrix φ w lam k) lam).IsStrictlyRowDiagDominant ∧
        (capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹
          (rankTwoRegMatrix φ w lam k) lam).IsStrictlyColDiagDominant ∧
        IsUnit (capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹
          (rankTwoRegMatrix φ w lam k) lam) := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    have h01 : (rankTwoRegMatrix φ w lam k).col 0 ⬝ᵥ
        ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ (rankTwoRegMatrix φ w lam k).col 1) = 0 := by
      simp [dotProduct]
    have h10 : (rankTwoRegMatrix φ w lam k).col 1 ⬝ᵥ
        ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ (rankTwoRegMatrix φ w lam k).col 0) = 0 := by
      simp [dotProduct]
    have h00 : (rankTwoRegMatrix φ w lam k).col 0 ⬝ᵥ
        ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ (rankTwoRegMatrix φ w lam k).col 0) = 0 := by
      simp [dotProduct]
    have h11 : (rankTwoRegMatrix φ w lam k).col 1 ⬝ᵥ
        ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ (rankTwoRegMatrix φ w lam k).col 1) = 0 := by
      simp [dotProduct]
    refine isStrictlyDiagDominant_capacitanceMatrix_of_lt _ _ lam ?_ ?_ ?_ ?_
    · rw [h01, h00, add_zero, abs_zero, abs_of_pos hlam0]; exact hlam0
    · rw [h10, h00, add_zero, abs_zero, abs_of_pos hlam0]; exact hlam0
    · rw [h10, h11, add_zero, abs_zero, abs_neg, abs_of_pos hlam0]; exact hlam0
    · rw [h01, h11, add_zero, abs_zero, abs_neg, abs_of_pos hlam0]; exact hlam0
  · obtain ⟨C, hC⟩ := hφ
    have hC0 : 0 ≤ C := by
      obtain ⟨i₀⟩ := hNonempty
      exact (abs_nonneg _).trans (hC 0 i₀)
    set c : ℝ := hA₀.isHermitian.minEigenvalue
    have hc : 0 < c := hA₀.minEigenvalue_pos
    have hlow : ∀ w : ℕ, w₀ ≤ w → ∀ x : n → ℝ,
        c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (infoMatrix φ w lam (k - 1) *ᵥ x) := fun w hw x ↦ by
      have h0 := hA₀.isHermitian.minEigenvalue_mul_dotProduct_le x
      have hdiff := (infoMatrix_posSemidef_sub φ hw hlam0.le (k - 1)).dotProduct_mulVec_nonneg x
      have hdiff' :
          0 ≤ x ⬝ᵥ ((infoMatrix φ w lam (k - 1) - infoMatrix φ w₀ lam (k - 1)) *ᵥ x) := by
        simpa using hdiff
      have hsub : x ⬝ᵥ (infoMatrix φ w lam (k - 1) *ᵥ x) -
          x ⬝ᵥ (infoMatrix φ w₀ lam (k - 1) *ᵥ x) =
          x ⬝ᵥ ((infoMatrix φ w lam (k - 1) - infoMatrix φ w₀ lam (k - 1)) *ᵥ x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith
    set M : ℝ := ((Fintype.card n : ℝ) ^ 2) * c⁻¹ * C ^ 2
    have hbound : ∀ w : ℕ, w₀ ≤ w → ∀ u v : n → ℝ, (∀ i, |u i| ≤ C) → (∀ i, |v i| ≤ C) →
        |u ⬝ᵥ ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ v)| ≤ M := by
      intro w hw u v hu hv
      have hAw : (infoMatrix φ w lam (k - 1)).PosDef :=
        infoMatrix_mono_posDef φ hw hlam0.le (k - 1) hA₀
      have hentry : ∀ i j : n, |(infoMatrix φ w lam (k - 1))⁻¹ i j| ≤ c⁻¹ :=
        entry_abs_le_opNorm_inv hAw hc (hlow w hw)
      calc
        |u ⬝ᵥ ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ v)|
            = |∑ i : n, ∑ j : n, u i * ((infoMatrix φ w lam (k - 1))⁻¹ i j * v j)| := by
              simp [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
        _ ≤ ∑ i : n, ∑ j : n, |u i * ((infoMatrix φ w lam (k - 1))⁻¹ i j * v j)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : n, ∑ j : n, C * (c⁻¹ * C) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul (hu i)
                (mul_le_mul (hentry i j) (hv j) (abs_nonneg (v j)) (inv_nonneg.mpr hc.le))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0
        _ = M := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]
              ring
    have hsqrt : Filter.Tendsto (fun w : ℕ ↦ Real.sqrt (lam ^ w)) Filter.atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hp
    have hpow : Filter.Tendsto (fun w : ℕ ↦ lam ^ w) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
    have hev_sqrt : ∀ᶠ w : ℕ in Filter.atTop, Real.sqrt (lam ^ w) * M < lam / 2 :=
      (hsqrt.mul_const M).eventually (gt_mem_nhds (by linarith))
    have hev_pow : ∀ᶠ w : ℕ in Filter.atTop, lam ^ w * M < lam / 4 :=
      (hpow.mul_const M).eventually (gt_mem_nhds (by linarith))
    filter_upwards [Filter.eventually_ge_atTop w₀, hev_sqrt, hev_pow] with w hw hsw hpw
    have hAw : (infoMatrix φ w lam (k - 1)).PosDef :=
      infoMatrix_mono_posDef φ hw hlam0.le (k - 1) hA₀
    set Γw := (infoMatrix φ w lam (k - 1))⁻¹
    have hquad00 : 0 ≤ φ k ⬝ᵥ (Γw *ᵥ φ k) := hAw.inv.posSemidef.dotProduct_mulVec_nonneg (φ k)
    have h01 : |φ k ⬝ᵥ (Γw *ᵥ scaledDowndateRegressor φ w lam k)| ≤ Real.sqrt (lam ^ w) * M := by
      have hsc : φ k ⬝ᵥ (Γw *ᵥ scaledDowndateRegressor φ w lam k) =
          Real.sqrt (lam ^ w) * (φ k ⬝ᵥ (Γw *ᵥ φ (k - (w : ℤ)))) := by
        rw [scaledDowndateRegressor_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [hsc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hbound w hw _ _ (hC k) (hC _)) (Real.sqrt_nonneg _)
    have h10 : |scaledDowndateRegressor φ w lam k ⬝ᵥ (Γw *ᵥ φ k)| ≤ Real.sqrt (lam ^ w) * M := by
      have hsc : scaledDowndateRegressor φ w lam k ⬝ᵥ (Γw *ᵥ φ k) =
          Real.sqrt (lam ^ w) * (φ (k - (w : ℤ)) ⬝ᵥ (Γw *ᵥ φ k)) := by
        rw [scaledDowndateRegressor_def, smul_dotProduct, smul_eq_mul]
      rw [hsc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hbound w hw _ _ (hC _) (hC k)) (Real.sqrt_nonneg _)
    have h11 : |scaledDowndateRegressor φ w lam k ⬝ᵥ
        (Γw *ᵥ scaledDowndateRegressor φ w lam k)| ≤ lam ^ w * M := by
      have hsc : scaledDowndateRegressor φ w lam k ⬝ᵥ
            (Γw *ᵥ scaledDowndateRegressor φ w lam k) =
          lam ^ w * (φ (k - (w : ℤ)) ⬝ᵥ (Γw *ᵥ φ (k - (w : ℤ)))) := by
        rw [scaledDowndateRegressor_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc,
          Real.mul_self_sqrt (pow_nonneg hlam0.le w)]
      rw [hsc, abs_mul, abs_of_nonneg (pow_nonneg hlam0.le w)]
      exact mul_le_mul_of_nonneg_left (hbound w hw _ _ (hC _) (hC _)) (pow_nonneg hlam0.le w)
    have hw01_lt : |φ k ⬝ᵥ (Γw *ᵥ scaledDowndateRegressor φ w lam k)| < lam / 2 := h01.trans_lt hsw
    have hw10_lt : |scaledDowndateRegressor φ w lam k ⬝ᵥ (Γw *ᵥ φ k)| < lam / 2 := h10.trans_lt hsw
    have hw11_lt : |scaledDowndateRegressor φ w lam k ⬝ᵥ
        (Γw *ᵥ scaledDowndateRegressor φ w lam k)| < lam / 4 := h11.trans_lt hpw
    have hd0 : lam / 2 < |lam + φ k ⬝ᵥ (Γw *ᵥ φ k)| := by
      rw [abs_of_pos (by linarith)]
      linarith
    have hd1 : lam / 2 < |-lam + scaledDowndateRegressor φ w lam k ⬝ᵥ
        (Γw *ᵥ scaledDowndateRegressor φ w lam k)| := by
      have hneg : -lam + scaledDowndateRegressor φ w lam k ⬝ᵥ
          (Γw *ᵥ scaledDowndateRegressor φ w lam k) < -lam / 2 := by
        linarith [(abs_lt.mp hw11_lt).2]
      rw [abs_of_neg (by linarith)]
      linarith
    exact isStrictlyDiagDominant_capacitanceMatrix_of_lt Γw (rankTwoRegMatrix φ w lam k) lam
      (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw01_lt.trans hd0)
      (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw10_lt.trans hd0)
      (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw10_lt.trans hd1)
      (by simpa [rankTwoRegMatrix_col_zero, rankTwoRegMatrix_col_one] using hw01_lt.trans hd1)

/-- **Exact rank-one truncation of Eq. (9)** (`φ̃_{k-w} = 0`, lines 336–337):
`rlsr2DecomposedGainStep Γ φk 0 lam = rlsr1GainStep Γ φk lam`. -/
@[simp, grind =]
theorem rlsr2DecomposedGainStep_zero (Γ : Matrix n n ℝ) (φk : n → ℝ) (lam : ℝ) :
    rlsr2DecomposedGainStep Γ φk 0 lam = rlsr1GainStep Γ φk lam := by
  simp [rlsr2DecomposedGainStep_def, rlsr1GainStep_def]

/-- **Analytic rank-one limit of decomposed RLSR2 (Eq. (9)) as `w → ∞`** (`0 < lam < 1`,
lines 336–337): when `φ` is bounded, the downdating term vanishes and
`rlsr2DecomposedGainStep Γ (φ k) (scaledDowndateRegressor φ w lam k) lam →
rlsr1GainStep Γ (φ k) lam`. -/
theorem tendsto_rlsr2DecomposedGainStep_atTop (Γ : Matrix n n ℝ) (φ : ℤ → n → ℝ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℤ)
    (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C) :
    Filter.Tendsto
        (fun w : ℕ ↦ rlsr2DecomposedGainStep Γ (φ k) (scaledDowndateRegressor φ w lam k) lam)
        Filter.atTop (nhds (rlsr1GainStep Γ (φ k) lam)) := by
  have hu := tendsto_scaledDowndateRegressor_atTop φ hlam0.le hlam1 k hφ
  obtain ⟨_, _, h11⟩ := tendsto_dotProduct_mulVec_of_tendsto_zero Γ (φ k) hu
  have hden : Filter.Tendsto
      (fun w : ℕ ↦ (-lam + scaledDowndateRegressor φ w lam k ⬝ᵥ
          (Γ *ᵥ scaledDowndateRegressor φ w lam k))⁻¹)
      Filter.atTop (nhds (-lam)⁻¹) := by
    have hlim : Filter.Tendsto
        (fun w : ℕ ↦ -lam + scaledDowndateRegressor φ w lam k ⬝ᵥ
          (Γ *ᵥ scaledDowndateRegressor φ w lam k))
        Filter.atTop (nhds (-lam)) := by
      simpa using tendsto_const_nhds.add h11
    exact (continuousAt_inv₀ (neg_ne_zero.mpr hlam0.ne')).tendsto.comp hlim
  have hnum : Filter.Tendsto
      (fun w : ℕ ↦ Matrix.vecMulVec (Γ *ᵥ scaledDowndateRegressor φ w lam k)
        (scaledDowndateRegressor φ w lam k ᵥ* Γ))
      Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun w i j ↦
        Matrix.vecMulVec (Γ *ᵥ scaledDowndateRegressor φ w lam k)
          (scaledDowndateRegressor φ w lam k ᵥ* Γ) i j)
      Filter.atTop (nhds fun i j ↦ (0 : Matrix n n ℝ) i j)
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec_apply_eq_sum, Matrix.vecMul, dotProduct]
    have hL : Filter.Tendsto (fun w : ℕ ↦ ∑ r : n, Γ i r * scaledDowndateRegressor φ w lam k r)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun r _ ↦
        tendsto_const_nhds.mul (tendsto_pi_nhds.mp hu r)
    have hR : Filter.Tendsto (fun w : ℕ ↦ ∑ r : n, scaledDowndateRegressor φ w lam k r * Γ r j)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun r _ ↦
        (tendsto_pi_nhds.mp hu r).mul_const (Γ r j)
    simpa using hL.mul hR
  have hdown : Filter.Tendsto
      (fun w : ℕ ↦
        (-lam + scaledDowndateRegressor φ w lam k ⬝ᵥ
            (Γ *ᵥ scaledDowndateRegressor φ w lam k))⁻¹ •
          Matrix.vecMulVec (Γ *ᵥ scaledDowndateRegressor φ w lam k)
            (scaledDowndateRegressor φ w lam k ᵥ* Γ))
      Filter.atTop (nhds 0) := by
    simpa using hden.smul hnum
  simp only [rlsr2DecomposedGainStep_def, rlsr1GainStep_def]
  simpa using Filter.Tendsto.const_smul (tendsto_const_nhds.sub hdown) lam⁻¹

end DecomposedParallelAndSDD

end Papers.arxiv_2507_11095
