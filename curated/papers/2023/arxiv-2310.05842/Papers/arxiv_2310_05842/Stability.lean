module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05842.ArchDefs

import Papers.arxiv_2310_05842.LossStationarity

/-!
# DIMPA Operators, GNNSync Perturbation Stability, and Discrepancy Witnesses (`arXiv:2310.05842v1`)

This module formalizes the DIMPA row/target normalization bounds, activation Lipschitz estimates,
perturbation stability inequalities, joint non-vacuity witness, and source discrepancy
counterexamples
from Sections 5.1–5.2, 5.4, and Appendix A.2 of Yixuan He, Gesine Reinert, David Wipf, and Mihai
Cucuringu, *Robust Angular Synchronization via Directed Graph Neural Networks*
(`arXiv:2310.05842v1`), under standard Lean axioms:

1. **DIMPA normalization and architectural readout bridges (Section 5.2, Appendix A.2)**:
   row stochasticity, diagonal-inverse matrix factorization, and `√n` Frobenius norm bounds for
   `dimpaRowNorm` and `dimpaTargetNorm`; specialization of `dimpaHopOperator` to `dimpaEmbed2Hop`;
   and readout equivalence between `initialAnglesSlice` and `initialAnglesDimpa`.
2. **Activation Lipschitz bounds and quadratic perturbation algebra (Appendix A.2)**:
   `1`-Lipschitz continuity of ReLU and `Real.sigmoid`, Frobenius norm contraction for
   `reluMatrix` and `sigmoidMatrix`, and exact non-commutative and commuting quadratic operator
   perturbation identities.
3. **GNNSync perturbation stability, joint witness, and discrepancy counterexamples
   (Section 5.4, Appendix A.2)**:
   explicit stability constants (`dimpaGraphConst`, `dimpaFeatConst`, `gnnSyncSourceConst`,
   `gnnSyncTargetConst`, `gnnSyncFeatConst`), non-commutative and commuting DIMPA perturbation
   bounds, general and unit-constrained GNNSync initial-angle bounds (`prop_stability_*`), a
   genuine `n = 3, k = 2` joint witness, and concrete counterexamples documenting the source
   discrepancies.

## Main declarations

- `Papers.arxiv_2310_05842.dimpaRowNorm_row_sum_eq_one`,
  `Papers.arxiv_2310_05842.frobenius_dimpaRowNorm_le_sqrt`,
  `Papers.arxiv_2310_05842.initialAnglesSlice_add_eq_initialAnglesDimpa`.
- `Papers.arxiv_2310_05842.lipschitzWith_one_relu`,
  `Papers.arxiv_2310_05842.lipschitzWith_one_sigmoid`,
  `Papers.arxiv_2310_05842.dimpaEmbed2Hop_sub_frobenius_le`.
- `Papers.arxiv_2310_05842.prop_stability_le`,
  `Papers.arxiv_2310_05842.prop_stability_lt_of_pos`,
  `Papers.arxiv_2310_05842.prop_stability_exists_pos_bounds`,
  `Papers.arxiv_2310_05842.prop_stability_constrained_two_pi`,
  `Papers.arxiv_2310_05842.prop_stability_constrained_two_pi_comm`,
  `Papers.arxiv_2310_05842.exists_joint_witness_prop_stability_constrained`.
- `Papers.arxiv_2310_05842.not_prop_stability_typo_eps_s`,
  `Papers.arxiv_2310_05842.not_dimpa_bound_noncomm_paper_B_s0`,
  `Papers.arxiv_2310_05842.not_prop_stability_omitted_readout_norm`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`):

- Section 5.2 and Appendix A.2 (Eqs. (7), (8), and (13),
  `ICLR2024.tex:320-327, 507-577`):
  `le_dimpaRowSum`, `dimpaRowSum_pos`, `dimpaRowNorm_nonneg`, `dimpaRowNorm_row_sum_eq_one`,
  `dimpaRowNorm_eq_diagonal_inv_mul`, `dimpaRowNorm_le_one`, `frobenius_dimpaRowNorm_le_sqrt`,
  `dimpaTargetNorm_nonneg`, `dimpaTargetNorm_row_sum_eq_one`,
  `dimpaTargetNorm_eq_diagonal_inv_mul`, `frobenius_dimpaTargetNorm_le_sqrt`,
  `dimpaEmbed2Hop_eq_dimpaHopOperator`, `initialAnglesDimpa_mem_Ioo`, `sliceReadoutMatrix`,
  `sliceReadoutMatrix_apply`, `initialAnglesSlice_add_eq_initialAnglesDimpa`,
  `initialAnglesSlice_eq_initialAnglesDimpa`.
- Section 5.4 and Appendix A.2 (Propositions 2 and 4, Eqs. (14), (23), and (28),
  `ICLR2024.tex:342-344, 540-642`):
  `lipschitzWith_one_relu`, `frobenius_reluMatrix_sub_le`, `frobenius_reluMatrix_le`,
  `lipschitzWith_one_sigmoid`, `frobenius_sigmoidMatrix_sub_le`, `dimpaQuadPoly_sub_eq`,
  `dimpaQuadPoly_sub_eq_of_comm`, `dimpaGraphConst`, `dimpaGraphConst_def`, `dimpaFeatConst`,
  `dimpaFeatConst_def`, `gnnSyncSourceConst`, `gnnSyncSourceConst_def`, `gnnSyncTargetConst`,
  `gnnSyncTargetConst_def`, `gnnSyncFeatConst`, `gnnSyncFeatConst_def`,
  `dimpaEmbed2Hop_sub_frobenius_le`, `dimpaEmbed2Hop_sub_frobenius_le_comm`, `prop_stability_le`,
  `prop_stability_lt_of_pos`, `prop_stability_exists_pos_bounds`,
  `prop_stability_constrained_two_pi`, `prop_stability_constrained_two_pi_comm`,
  `exists_joint_witness_prop_stability_constrained`, `not_prop_stability_typo_eps_s`,
  `not_dimpa_bound_noncomm_paper_B_s0`, `not_prop_stability_omitted_readout_norm`.
-/

public section

namespace Papers.arxiv_2310_05842

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ### 1. DIMPA Row Normalization and Architectural Bridges -/

private lemma add_smul_one_nonneg {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 ≤ τ) (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) :
    0 ≤ (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp [hA i j, hτ, add_nonneg]

/-- Every row sum of the self-loop-augmented matrix `A + τ • 1` is at least `τ` when `A` has
nonnegative entries. -/
theorem le_dimpaRowSum {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 ≤ τ) (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) :
    τ ≤ ∑ u : Fin n, (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i u := by
  have hsingle :
      (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i i ≤
        ∑ u : Fin n, (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i u :=
    Finset.single_le_sum (fun u _ ↦ add_smul_one_nonneg hτ hA i u) (Finset.mem_univ i)
  have hii : τ ≤ (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i i := by simp [hA i i]
  exact hii.trans hsingle

/-- Positivity of every row sum of `A + τ • 1` for `0 < τ` and nonnegative `A`. -/
theorem dimpaRowSum_pos {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) :
    0 < ∑ u : Fin n, (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i u :=
  lt_of_lt_of_le hτ (le_dimpaRowSum hτ.le hA i)

/-- Nonnegativity of all entries of `dimpaRowNorm τ A` when `0 < τ` and `A` is entrywise
nonnegative. -/
theorem dimpaRowNorm_nonneg {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) :
    0 ≤ dimpaRowNorm τ A i j := by
  rw [dimpaRowNorm_apply]
  exact div_nonneg (add_smul_one_nonneg hτ.le hA i j) (dimpaRowSum_pos hτ hA i).le

/-- Each row of `dimpaRowNorm τ A` sums to `1` when `0 < τ` and `A` has nonnegative entries. -/
theorem dimpaRowNorm_row_sum_eq_one {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) :
    ∑ j : Fin n, dimpaRowNorm τ A i j = 1 := by
  simp_rw [dimpaRowNorm_apply, ← Finset.sum_div]
  exact div_self (dimpaRowSum_pos hτ hA i).ne'

/-- Matrix factorization `A_s = (D̃^s)⁻¹ (A + τ I_n)` via left multiplication by the inverse
diagonal degree matrix. -/
theorem dimpaRowNorm_eq_diagonal_inv_mul {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dimpaRowNorm τ A =
      Matrix.diagonal (fun i ↦ (∑ u : Fin n, (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i u)⁻¹) *
        (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext i j
  rw [dimpaRowNorm_apply, Matrix.diagonal_mul, div_eq_inv_mul]

/-- Every entry of `dimpaRowNorm τ A` is at most `1` when `0 < τ` and `A` is entrywise
nonnegative. -/
theorem dimpaRowNorm_le_one {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) :
    dimpaRowNorm τ A i j ≤ 1 := by
  rw [← dimpaRowNorm_row_sum_eq_one hτ hA i]
  exact Finset.single_le_sum (fun u _ ↦ dimpaRowNorm_nonneg hτ hA i u) (Finset.mem_univ j)

/-- Frobenius norm bound `‖dimpaRowNorm τ A‖ ≤ √n` for row-stochastic DIMPA source matrices. -/
theorem frobenius_dimpaRowNorm_le_sqrt {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) :
    ‖dimpaRowNorm τ A‖ ≤ Real.sqrt n := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  have hrow : ∀ i : Fin n, ∑ j : Fin n, ‖dimpaRowNorm τ A i j‖ ^ (2 : ℝ) ≤ 1 := by
    intro i
    calc
      ∑ j : Fin n, ‖dimpaRowNorm τ A i j‖ ^ (2 : ℝ)
      _ = ∑ j : Fin n, dimpaRowNorm τ A i j * dimpaRowNorm τ A i j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.rpow_two, Real.norm_of_nonneg (dimpaRowNorm_nonneg hτ hA i j), sq]
      _ ≤ ∑ j : Fin n, dimpaRowNorm τ A i j * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (dimpaRowNorm_le_one hτ hA i j)
            (dimpaRowNorm_nonneg hτ hA i j)
      _ = 1 := by simpa only [mul_one] using dimpaRowNorm_row_sum_eq_one hτ hA i
  calc
    ∑ i : Fin n, ∑ j : Fin n, ‖dimpaRowNorm τ A i j‖ ^ (2 : ℝ)
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) := by simp

/-- Nonnegativity of all entries of `dimpaTargetNorm τ A` when `0 < τ` and `A` is entrywise
nonnegative. -/
theorem dimpaTargetNorm_nonneg {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) :
    0 ≤ dimpaTargetNorm τ A i j := by
  rw [dimpaTargetNorm_def]
  exact dimpaRowNorm_nonneg hτ (fun u v ↦ hA v u) i j

/-- Each row of `dimpaTargetNorm τ A` sums to `1` when `0 < τ` and `A` has nonnegative entries. -/
theorem dimpaTargetNorm_row_sum_eq_one {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) :
    ∑ j : Fin n, dimpaTargetNorm τ A i j = 1 := by
  rw [dimpaTargetNorm_def]
  exact dimpaRowNorm_row_sum_eq_one hτ (fun u v ↦ hA v u) i

/-- Matrix factorization of `dimpaTargetNorm τ A` via left multiplication by the inverse diagonal
in-degree matrix of `Aᵀ + τ • 1`. -/
theorem dimpaTargetNorm_eq_diagonal_inv_mul {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dimpaTargetNorm τ A =
      Matrix.diagonal (fun i ↦ (∑ u : Fin n, (Aᵀ + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i u)⁻¹) *
        (Aᵀ + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [dimpaTargetNorm_def, dimpaRowNorm_eq_diagonal_inv_mul]

/-- Frobenius norm bound `‖dimpaTargetNorm τ A‖ ≤ √n` for row-stochastic DIMPA target matrices. -/
theorem frobenius_dimpaTargetNorm_le_sqrt {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) :
    ‖dimpaTargetNorm τ A‖ ≤ Real.sqrt n := by
  rw [dimpaTargetNorm_def]
  exact frobenius_dimpaRowNorm_le_sqrt hτ (fun u v ↦ hA v u)

/-- Specialization of the general `h`-hop DIMPA operator `dimpaHopOperator` at `h = 2` with
weights `![1, a₁, a₂]` and a 2-layer bias-free ReLU MLP to `dimpaEmbed2Hop`. -/
theorem dimpaEmbed2Hop_eq_dimpaHopOperator {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_norm : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    dimpaEmbed2Hop a₁ a₂ A_norm X W₀ W₁ =
      dimpaHopOperator 2 ![1, a₁, a₂] A_norm * (reluMatrix (X * W₀) * W₁) := by
  rw [dimpaEmbed2Hop_def, dimpaHopOperator_def, Fin.sum_univ_three]
  simp [Matrix.mul_assoc, add_assoc]

/-- Every initial angle entry produced by `initialAnglesDimpa` lies strictly in `(0, 2π)`. -/
theorem initialAnglesDimpa_mem_Ioo {n d k : ℕ} (Z_s Z_t : Matrix (Fin n) (Fin d) ℝ)
    (a_s a_t : Matrix (Fin d) (Fin k) ℝ) (b : Fin k → ℝ) (i : Fin n) (l : Fin k) :
    initialAnglesDimpa Z_s Z_t a_s a_t b i l ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
  rw [initialAnglesDimpa_apply]
  refine ⟨mul_pos Real.two_pi_pos (Real.sigmoid_pos _), ?_⟩
  exact mul_lt_of_lt_one_right Real.two_pi_pos (Real.sigmoid_lt_one _)

/-- Block-diagonal readout weight matrix realizing groupwise inner products on `Fin (k * dGrp)` as
matrix multiplication. -/
def sliceReadoutMatrix {k dGrp : ℕ} (a : Fin k → Fin dGrp → ℝ) :
    Matrix (Fin (k * dGrp)) (Fin k) ℝ :=
  Matrix.of fun idx l ↦
    if (finProdFinEquiv.symm idx).1 = l then a l (finProdFinEquiv.symm idx).2 else 0

/-- Entry formula for `sliceReadoutMatrix`. -/
@[simp]
theorem sliceReadoutMatrix_apply {k dGrp : ℕ} (a : Fin k → Fin dGrp → ℝ)
    (idx : Fin (k * dGrp)) (l : Fin k) :
    sliceReadoutMatrix a idx l =
      if (finProdFinEquiv.symm idx).1 = l then a l (finProdFinEquiv.symm idx).2 else 0 := by rfl

/-- Specialization bridge realizing `initialAnglesSlice (Z_s + Z_t) a b` as a special case of
`initialAnglesDimpa` with block-diagonal readout weights `sliceReadoutMatrix a`. -/
theorem initialAnglesSlice_add_eq_initialAnglesDimpa {n k dGrp : ℕ}
    (Z_s Z_t : Matrix (Fin n) (Fin (k * dGrp)) ℝ) (a : Fin k → Fin dGrp → ℝ) (b : Fin k → ℝ) :
    initialAnglesSlice (Z_s + Z_t) a b =
      initialAnglesDimpa Z_s Z_t (sliceReadoutMatrix a) (sliceReadoutMatrix a) b := by
  ext i l
  rw [initialAnglesSlice_apply, initialAnglesDimpa_apply, ← Matrix.add_apply, ← Matrix.add_mul]
  congr 2
  congr 1
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv]
  simp only [sliceReadoutMatrix_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'; simp [hl']
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Specialization of `initialAnglesSlice Z a b` to `initialAnglesDimpa` when `Z` is passed
through the source branch with zero target readout. -/
theorem initialAnglesSlice_eq_initialAnglesDimpa {n k dGrp : ℕ}
    (Z : Matrix (Fin n) (Fin (k * dGrp)) ℝ) (a : Fin k → Fin dGrp → ℝ) (b : Fin k → ℝ) :
    initialAnglesSlice Z a b = initialAnglesDimpa Z 0 (sliceReadoutMatrix a) 0 b := by
  have h := initialAnglesSlice_add_eq_initialAnglesDimpa Z 0 a b
  rw [add_zero] at h
  rw [h]
  ext i l
  simp

/-! ### 2. Activation Lipschitz Continuity and Quadratic Perturbation Algebra -/

/-- Elementwise ReLU `x ↦ max x 0` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_relu : LipschitzWith 1 (fun x : ℝ ↦ max x 0) :=
  (LipschitzWith.id.max (LipschitzWith.const 0)).weaken (by norm_num)

private lemma frobenius_map_sub_le_of_lipschitzWith_one {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (M N : Matrix m n ℝ) :
    ‖M.map f - N.map f‖ ≤ ‖M - N‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Real.rpow_two, Real.rpow_two]
  have hij : ‖f (M i j) - f (N i j)‖ ≤ ‖M i j - N i j‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul (M i j) (N i j)
  simpa [Matrix.sub_apply] using sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using hij)

/-- Elementwise ReLU is nonexpansive in the Frobenius norm. -/
theorem frobenius_reluMatrix_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℝ) :
    ‖reluMatrix M - reluMatrix N‖ ≤ ‖M - N‖ := by
  rw [reluMatrix_def, reluMatrix_def]
  exact frobenius_map_sub_le_of_lipschitzWith_one lipschitzWith_one_relu M N

/-- Elementwise ReLU does not increase the Frobenius norm of a matrix. -/
theorem frobenius_reluMatrix_le {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖reluMatrix M‖ ≤ ‖M‖ := by
  have hzero : reluMatrix (0 : Matrix m n ℝ) = 0 := by
    ext i j
    simp
  simpa [hzero] using frobenius_reluMatrix_sub_le M 0

/-- The logistic sigmoid `Real.sigmoid` is `1`-Lipschitz on `ℝ` (in fact `1/4`-Lipschitz). -/
theorem lipschitzWith_one_sigmoid : LipschitzWith 1 Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_sigmoid, NNReal.coe_one]
  have hpos : 0 < Real.sigmoid x := Real.sigmoid_pos x
  have hlt : Real.sigmoid x < 1 := Real.sigmoid_lt_one x
  have hnonneg : 0 ≤ Real.sigmoid x * (1 - Real.sigmoid x) :=
    mul_nonneg hpos.le (sub_nonneg.mpr hlt.le)
  rw [Real.norm_of_nonneg hnonneg]
  nlinarith

/-- Elementwise logistic sigmoid `sigmoidMatrix` is nonexpansive in the Frobenius norm. -/
theorem frobenius_sigmoidMatrix_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℝ) :
    ‖sigmoidMatrix M - sigmoidMatrix N‖ ≤ ‖M - N‖ := by
  rw [sigmoidMatrix_def, sigmoidMatrix_def]
  exact frobenius_map_sub_le_of_lipschitzWith_one lipschitzWith_one_sigmoid M N

/-- Exact non-commutative perturbation identity for the quadratic 2-hop operator
`1 + a₁ • A + a₂ • A ^ 2`. -/
theorem dimpaQuadPoly_sub_eq {n : ℕ} (a₁ a₂ : ℝ) (A A_hat : Matrix (Fin n) (Fin n) ℝ) :
    (1 + a₁ • A + a₂ • A ^ 2) - (1 + a₁ • A_hat + a₂ • A_hat ^ 2) =
      (a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A) * (A - A_hat) +
        (A - A_hat) * (a₂ • A_hat) := by
  simp only [sq, add_mul, mul_sub, sub_mul, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

/-- Commuting quadratic perturbation identity: when `A * A_hat = A_hat * A`, the difference of
quadratic 2-hop operators factors as `(A - A_hat) * (a₁ • 1 + a₂ • (A + A_hat))`. -/
theorem dimpaQuadPoly_sub_eq_of_comm {n : ℕ} (a₁ a₂ : ℝ) {A A_hat : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : A * A_hat = A_hat * A) :
    (1 + a₁ • A + a₂ • A ^ 2) - (1 + a₁ • A_hat + a₂ • A_hat ^ 2) =
      (A - A_hat) * (a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • (A + A_hat)) := by
  rw [dimpaQuadPoly_sub_eq]
  simp only [add_mul, mul_add, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, hcomm]
  abel

/-! ### 3. Perturbation Stability of DIMPA and GNNSync Initial Angles -/

/-- Non-commutative graph-perturbation sensitivity constant for a 2-hop DIMPA branch:
`(‖a₁ • I_n + a₂ • A_norm‖_F + |a₂| ‖Â_norm‖_F) ‖ReLU(X W₀) W₁‖_F`. -/
noncomputable def dimpaGraphConst {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_norm A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (‖a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm‖ + |a₂| * ‖A_hat_norm‖) *
    ‖reluMatrix (X * W₀) * W₁‖

/-- Definitional unfolding of `dimpaGraphConst`. -/
theorem dimpaGraphConst_def {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_norm A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    dimpaGraphConst a₁ a₂ A_norm A_hat_norm X W₀ W₁ =
      (‖a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm‖ + |a₂| * ‖A_hat_norm‖) *
        ‖reluMatrix (X * W₀) * W₁‖ := by rfl

/-- Feature-perturbation sensitivity constant for a 2-hop DIMPA branch:
`‖I_n + a₁ • Â_norm + a₂ • Â_norm^2‖_F ‖W₁‖_F ‖W₀‖_F`. -/
noncomputable def dimpaFeatConst {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (W₀ : Matrix (Fin dIn) (Fin d) ℝ)
    (W₁ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2‖ * ‖W₁‖ * ‖W₀‖

/-- Definitional unfolding of `dimpaFeatConst`. -/
theorem dimpaFeatConst_def {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (W₀ : Matrix (Fin dIn) (Fin d) ℝ)
    (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    dimpaFeatConst a₁ a₂ A_hat_norm W₀ W₁ =
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2‖ *
        ‖W₁‖ * ‖W₀‖ := by rfl

/-- GNNSync source-graph perturbation constant `2π ‖a_s‖_F dimpaGraphConst(...)`. -/
noncomputable def gnnSyncSourceConst {n dIn d k : ℕ} (a_s : Matrix (Fin d) (Fin k) ℝ)
    (a_s1 a_s2 : ℝ) (A_s A_hat_s : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W_s0 : Matrix (Fin dIn) (Fin d) ℝ) (W_s1 : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  2 * Real.pi * ‖a_s‖ * dimpaGraphConst a_s1 a_s2 A_s A_hat_s X W_s0 W_s1

/-- Definitional unfolding of `gnnSyncSourceConst`. -/
theorem gnnSyncSourceConst_def {n dIn d k : ℕ} (a_s : Matrix (Fin d) (Fin k) ℝ)
    (a_s1 a_s2 : ℝ) (A_s A_hat_s : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W_s0 : Matrix (Fin dIn) (Fin d) ℝ) (W_s1 : Matrix (Fin d) (Fin d) ℝ) :
    gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 =
      2 * Real.pi * ‖a_s‖ * dimpaGraphConst a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 := by rfl

/-- GNNSync target-graph perturbation constant `2π ‖a_t‖_F dimpaGraphConst(...)`. -/
noncomputable def gnnSyncTargetConst {n dIn d k : ℕ} (a_t : Matrix (Fin d) (Fin k) ℝ)
    (a_t1 a_t2 : ℝ) (A_t A_hat_t : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W_t0 : Matrix (Fin dIn) (Fin d) ℝ) (W_t1 : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  2 * Real.pi * ‖a_t‖ * dimpaGraphConst a_t1 a_t2 A_t A_hat_t X W_t0 W_t1

/-- Definitional unfolding of `gnnSyncTargetConst`. -/
theorem gnnSyncTargetConst_def {n dIn d k : ℕ} (a_t : Matrix (Fin d) (Fin k) ℝ)
    (a_t1 a_t2 : ℝ) (A_t A_hat_t : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W_t0 : Matrix (Fin dIn) (Fin d) ℝ) (W_t1 : Matrix (Fin d) (Fin d) ℝ) :
    gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 =
      2 * Real.pi * ‖a_t‖ * dimpaGraphConst a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 := by rfl

/-- GNNSync input-feature perturbation constant combining source and target DIMPA branches. -/
noncomputable def gnnSyncFeatConst {n dIn d k : ℕ} (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (A_hat_s A_hat_t : Matrix (Fin n) (Fin n) ℝ)
    (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ) (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  2 * Real.pi *
    (‖a_s‖ * dimpaFeatConst a_s1 a_s2 A_hat_s W_s0 W_s1 +
      ‖a_t‖ * dimpaFeatConst a_t1 a_t2 A_hat_t W_t0 W_t1)

/-- Definitional unfolding of `gnnSyncFeatConst`. -/
theorem gnnSyncFeatConst_def {n dIn d k : ℕ} (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (A_hat_s A_hat_t : Matrix (Fin n) (Fin n) ℝ)
    (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ) (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) :
    gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 =
      2 * Real.pi *
        (‖a_s‖ * dimpaFeatConst a_s1 a_s2 A_hat_s W_s0 W_s1 +
          ‖a_t‖ * dimpaFeatConst a_t1 a_t2 A_hat_t W_t0 W_t1) := by rfl

private lemma dimpaGraphConst_nonneg {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_norm A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ dimpaGraphConst a₁ a₂ A_norm A_hat_norm X W₀ W₁ := by
  rw [dimpaGraphConst_def]; positivity

private lemma dimpaFeatConst_nonneg {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (W₀ : Matrix (Fin dIn) (Fin d) ℝ)
    (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ dimpaFeatConst a₁ a₂ A_hat_norm W₀ W₁ := by
  rw [dimpaFeatConst_def]; positivity

private lemma gnnSyncSourceConst_nonneg {n dIn d k : ℕ} (a_s : Matrix (Fin d) (Fin k) ℝ)
    (a_s1 a_s2 : ℝ) (A_s A_hat_s : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W_s0 : Matrix (Fin dIn) (Fin d) ℝ) (W_s1 : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 := by
  rw [gnnSyncSourceConst_def]
  exact mul_nonneg (mul_nonneg Real.two_pi_pos.le (norm_nonneg _))
    (dimpaGraphConst_nonneg _ _ _ _ _ _ _)

private lemma gnnSyncTargetConst_nonneg {n dIn d k : ℕ} (a_t : Matrix (Fin d) (Fin k) ℝ)
    (a_t1 a_t2 : ℝ) (A_t A_hat_t : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin dIn) ℝ)
    (W_t0 : Matrix (Fin dIn) (Fin d) ℝ) (W_t1 : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 := by
  rw [gnnSyncTargetConst_def]
  exact mul_nonneg (mul_nonneg Real.two_pi_pos.le (norm_nonneg _))
    (dimpaGraphConst_nonneg _ _ _ _ _ _ _)

private lemma gnnSyncFeatConst_nonneg {n dIn d k : ℕ} (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (A_hat_s A_hat_t : Matrix (Fin n) (Fin n) ℝ)
    (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ) (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 := by
  rw [gnnSyncFeatConst_def]
  exact mul_nonneg Real.two_pi_pos.le (add_nonneg
    (mul_nonneg (norm_nonneg _) (dimpaFeatConst_nonneg _ _ _ _ _))
    (mul_nonneg (norm_nonneg _) (dimpaFeatConst_nonneg _ _ _ _ _)))

private lemma dimpaEmbed2Hop_split {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_norm A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    dimpaEmbed2Hop a₁ a₂ A_norm X W₀ W₁ - dimpaEmbed2Hop a₁ a₂ A_hat_norm X_hat W₀ W₁ =
      ((1 + a₁ • A_norm + a₂ • A_norm ^ 2) -
          (1 + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2)) * (reluMatrix (X * W₀) * W₁) +
        (1 + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2) *
          (reluMatrix (X * W₀) * W₁ - reluMatrix (X_hat * W₀) * W₁) := by
  rw [dimpaEmbed2Hop_def, dimpaEmbed2Hop_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul,
    Matrix.mul_sub]
  abel

private lemma dimpaFeatPerturb_le {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_hat_norm : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    ‖(1 + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2) *
        (reluMatrix (X * W₀) * W₁ - reluMatrix (X_hat * W₀) * W₁)‖ ≤
      dimpaFeatConst a₁ a₂ A_hat_norm W₀ W₁ * ‖X - X_hat‖ := by
  let P_hat : Matrix (Fin n) (Fin n) ℝ := 1 + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2
  have hrelu : ‖reluMatrix (X * W₀) - reluMatrix (X_hat * W₀)‖ ≤ ‖X - X_hat‖ * ‖W₀‖ := by
    calc
      ‖reluMatrix (X * W₀) - reluMatrix (X_hat * W₀)‖
      _ ≤ ‖X * W₀ - X_hat * W₀‖ := frobenius_reluMatrix_sub_le _ _
      _ = ‖(X - X_hat) * W₀‖ := by rw [← Matrix.sub_mul]
      _ ≤ ‖X - X_hat‖ * ‖W₀‖ := Matrix.frobenius_norm_mul _ _
  calc
    ‖P_hat * (reluMatrix (X * W₀) * W₁ - reluMatrix (X_hat * W₀) * W₁)‖
    _ = ‖P_hat * ((reluMatrix (X * W₀) - reluMatrix (X_hat * W₀)) * W₁)‖ := by
        rw [← Matrix.sub_mul]
    _ ≤ ‖P_hat‖ * ‖(reluMatrix (X * W₀) - reluMatrix (X_hat * W₀)) * W₁‖ :=
        Matrix.frobenius_norm_mul _ _
    _ ≤ ‖P_hat‖ * (‖reluMatrix (X * W₀) - reluMatrix (X_hat * W₀)‖ * ‖W₁‖) := by
        gcongr; exact Matrix.frobenius_norm_mul _ _
    _ ≤ ‖P_hat‖ * ((‖X - X_hat‖ * ‖W₀‖) * ‖W₁‖) := by gcongr
    _ = dimpaFeatConst a₁ a₂ A_hat_norm W₀ W₁ * ‖X - X_hat‖ := by
        rw [dimpaFeatConst_def]; dsimp only [P_hat]; ring

/-- General (non-commutative) Frobenius perturbation bound for a 2-hop DIMPA embedding branch. -/
theorem dimpaEmbed2Hop_sub_frobenius_le {n dIn d : ℕ} (a₁ a₂ : ℝ)
    (A_norm A_hat_norm : Matrix (Fin n) (Fin n) ℝ)
    (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    ‖dimpaEmbed2Hop a₁ a₂ A_norm X W₀ W₁ - dimpaEmbed2Hop a₁ a₂ A_hat_norm X_hat W₀ W₁‖ ≤
      dimpaGraphConst a₁ a₂ A_norm A_hat_norm X W₀ W₁ * ‖A_norm - A_hat_norm‖ +
        dimpaFeatConst a₁ a₂ A_hat_norm W₀ W₁ * ‖X - X_hat‖ := by
  let P : Matrix (Fin n) (Fin n) ℝ := 1 + a₁ • A_norm + a₂ • A_norm ^ 2
  let P_hat : Matrix (Fin n) (Fin n) ℝ := 1 + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2
  let Q : Matrix (Fin n) (Fin d) ℝ := reluMatrix (X * W₀) * W₁
  have hP : ‖(P - P_hat) * Q‖ ≤
      dimpaGraphConst a₁ a₂ A_norm A_hat_norm X W₀ W₁ * ‖A_norm - A_hat_norm‖ := by
    have hpoly :
        ‖P - P_hat‖ ≤
          (‖a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm‖ + |a₂| * ‖A_hat_norm‖) *
            ‖A_norm - A_hat_norm‖ := by
      calc
        ‖P - P_hat‖
        _ = ‖(a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm) * (A_norm - A_hat_norm) +
              (A_norm - A_hat_norm) * (a₂ • A_hat_norm)‖ := by
            dsimp only [P, P_hat]; rw [dimpaQuadPoly_sub_eq]
        _ ≤ ‖(a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm) * (A_norm - A_hat_norm)‖ +
              ‖(A_norm - A_hat_norm) * (a₂ • A_hat_norm)‖ := norm_add_le _ _
        _ ≤ ‖a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm‖ * ‖A_norm - A_hat_norm‖ +
              ‖A_norm - A_hat_norm‖ * ‖a₂ • A_hat_norm‖ :=
            add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
        _ = (‖a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm‖ + |a₂| * ‖A_hat_norm‖) *
              ‖A_norm - A_hat_norm‖ := by
            rw [norm_smul, Real.norm_eq_abs]; ring
    calc
      ‖(P - P_hat) * Q‖ ≤ ‖P - P_hat‖ * ‖Q‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ((‖a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • A_norm‖ + |a₂| * ‖A_hat_norm‖) *
            ‖A_norm - A_hat_norm‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right hpoly (norm_nonneg Q)
      _ = dimpaGraphConst a₁ a₂ A_norm A_hat_norm X W₀ W₁ * ‖A_norm - A_hat_norm‖ := by
          rw [dimpaGraphConst_def]; ring
  rw [dimpaEmbed2Hop_split]
  exact (norm_add_le _ _).trans (add_le_add hP (dimpaFeatPerturb_le _ _ _ _ _ _ _))

/-- Commuting Frobenius perturbation bound for a 2-hop DIMPA embedding branch when
`A_norm * A_hat_norm = A_hat_norm * A_norm`, recovering the factored constant `B_{s0}` / `B_{t0}`.
-/
theorem dimpaEmbed2Hop_sub_frobenius_le_comm {n dIn d : ℕ} (a₁ a₂ : ℝ)
    {A_norm A_hat_norm : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : A_norm * A_hat_norm = A_hat_norm * A_norm)
    (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (W₀ : Matrix (Fin dIn) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    ‖dimpaEmbed2Hop a₁ a₂ A_norm X W₀ W₁ - dimpaEmbed2Hop a₁ a₂ A_hat_norm X_hat W₀ W₁‖ ≤
      ‖A_norm - A_hat_norm‖ *
          ‖(a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • (A_norm + A_hat_norm)) *
            reluMatrix (X * W₀) * W₁‖ +
        dimpaFeatConst a₁ a₂ A_hat_norm W₀ W₁ * ‖X - X_hat‖ := by
  have hP :
      ‖((1 + a₁ • A_norm + a₂ • A_norm ^ 2) -
          (1 + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2)) * (reluMatrix (X * W₀) * W₁)‖ ≤
        ‖A_norm - A_hat_norm‖ *
          ‖(a₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + a₂ • (A_norm + A_hat_norm)) *
            reluMatrix (X * W₀) * W₁‖ := by
    rw [dimpaQuadPoly_sub_eq_of_comm a₁ a₂ hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ W₁]
    exact Matrix.frobenius_norm_mul _ _
  rw [dimpaEmbed2Hop_split]
  exact (norm_add_le _ _).trans (add_le_add hP (dimpaFeatPerturb_le _ _ _ _ _ _ _))

private lemma initialAnglesDimpa_sub_frobenius_le {n d k : ℕ}
    (Z_s Z_hat_s Z_t Z_hat_t : Matrix (Fin n) (Fin d) ℝ)
    (a_s a_t : Matrix (Fin d) (Fin k) ℝ) (b : Fin k → ℝ) :
    ‖initialAnglesDimpa Z_s Z_t a_s a_t b - initialAnglesDimpa Z_hat_s Z_hat_t a_s a_t b‖ ≤
      2 * Real.pi * (‖a_s‖ * ‖Z_s - Z_hat_s‖ + ‖a_t‖ * ‖Z_t - Z_hat_t‖) := by
  rw [initialAnglesDimpa_def, initialAnglesDimpa_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  calc
    ‖sigmoidMatrix (Z_s * a_s + Z_t * a_t + Matrix.replicateRow (Fin n) b) -
        sigmoidMatrix (Z_hat_s * a_s + Z_hat_t * a_t + Matrix.replicateRow (Fin n) b)‖
    _ ≤ ‖(Z_s * a_s + Z_t * a_t + Matrix.replicateRow (Fin n) b) -
          (Z_hat_s * a_s + Z_hat_t * a_t + Matrix.replicateRow (Fin n) b)‖ :=
        frobenius_sigmoidMatrix_sub_le _ _
    _ = ‖(Z_s - Z_hat_s) * a_s + (Z_t - Z_hat_t) * a_t‖ := by
        congr 1; simp only [Matrix.sub_mul]; abel
    _ ≤ ‖(Z_s - Z_hat_s) * a_s‖ + ‖(Z_t - Z_hat_t) * a_t‖ := norm_add_le _ _
    _ ≤ ‖Z_s - Z_hat_s‖ * ‖a_s‖ + ‖Z_t - Z_hat_t‖ * ‖a_t‖ :=
        add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = ‖a_s‖ * ‖Z_s - Z_hat_s‖ + ‖a_t‖ * ‖Z_t - Z_hat_t‖ := by ring

private lemma gnnSync_initialAngles_sub_exact_le {n dIn d k : ℕ} (τ : ℝ)
    (A A_hat : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ)
    (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (b : Fin k → ℝ) :
    let A_s := dimpaRowNorm τ A
    let A_hat_s := dimpaRowNorm τ A_hat
    let A_t := dimpaTargetNorm τ A
    let A_hat_t := dimpaTargetNorm τ A_hat
    let Z_s := dimpaEmbed2Hop a_s1 a_s2 A_s X W_s0 W_s1
    let Z_hat_s := dimpaEmbed2Hop a_s1 a_s2 A_hat_s X_hat W_s0 W_s1
    let Z_t := dimpaEmbed2Hop a_t1 a_t2 A_t X W_t0 W_t1
    let Z_hat_t := dimpaEmbed2Hop a_t1 a_t2 A_hat_t X_hat W_t0 W_t1
    ‖initialAnglesDimpa Z_s Z_t a_s a_t b - initialAnglesDimpa Z_hat_s Z_hat_t a_s a_t b‖ ≤
      gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 * ‖A_s - A_hat_s‖ +
        gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 * ‖A_t - A_hat_t‖ +
        gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 *
          ‖X - X_hat‖ := by
  intro A_s A_hat_s A_t A_hat_t Z_s Z_hat_s Z_t Z_hat_t
  have hZs := dimpaEmbed2Hop_sub_frobenius_le a_s1 a_s2 A_s A_hat_s X X_hat W_s0 W_s1
  have hZt := dimpaEmbed2Hop_sub_frobenius_le a_t1 a_t2 A_t A_hat_t X X_hat W_t0 W_t1
  calc
    ‖initialAnglesDimpa Z_s Z_t a_s a_t b - initialAnglesDimpa Z_hat_s Z_hat_t a_s a_t b‖
    _ ≤ 2 * Real.pi * (‖a_s‖ * ‖Z_s - Z_hat_s‖ + ‖a_t‖ * ‖Z_t - Z_hat_t‖) :=
        initialAnglesDimpa_sub_frobenius_le Z_s Z_hat_s Z_t Z_hat_t a_s a_t b
    _ ≤ 2 * Real.pi *
          (‖a_s‖ * (dimpaGraphConst a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 * ‖A_s - A_hat_s‖ +
              dimpaFeatConst a_s1 a_s2 A_hat_s W_s0 W_s1 * ‖X - X_hat‖) +
            ‖a_t‖ * (dimpaGraphConst a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 * ‖A_t - A_hat_t‖ +
              dimpaFeatConst a_t1 a_t2 A_hat_t W_t0 W_t1 * ‖X - X_hat‖)) := by gcongr
    _ = gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 * ‖A_s - A_hat_s‖ +
          gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 * ‖A_t - A_hat_t‖ +
          gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 *
            ‖X - X_hat‖ := by
        rw [gnnSyncSourceConst_def, gnnSyncTargetConst_def, gnnSyncFeatConst_def]; ring

/-- Non-strict GNNSync initial-angle stability bound valid for all model weights, including zero
weights: under `‖A_s - Â_s‖ < ε_s`, `‖A_t - Â_t‖ < ε_t`, and `‖X - X̂‖ < ε_f`, the initial angle
perturbation is bounded by `B_s ε_s + B_t ε_t + B_f ε_f`. -/
theorem prop_stability_le {n dIn d k : ℕ} (τ : ℝ)
    (A A_hat : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ)
    (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (b : Fin k → ℝ) {ε_s ε_t ε_f : ℝ}
    (hε_s : ‖dimpaRowNorm τ A - dimpaRowNorm τ A_hat‖ < ε_s)
    (hε_t : ‖dimpaTargetNorm τ A - dimpaTargetNorm τ A_hat‖ < ε_t)
    (hε_f : ‖X - X_hat‖ < ε_f) :
    let A_s := dimpaRowNorm τ A
    let A_hat_s := dimpaRowNorm τ A_hat
    let A_t := dimpaTargetNorm τ A
    let A_hat_t := dimpaTargetNorm τ A_hat
    let r₀ := initialAnglesDimpa (dimpaEmbed2Hop a_s1 a_s2 A_s X W_s0 W_s1)
      (dimpaEmbed2Hop a_t1 a_t2 A_t X W_t0 W_t1) a_s a_t b
    let r_hat₀ := initialAnglesDimpa (dimpaEmbed2Hop a_s1 a_s2 A_hat_s X_hat W_s0 W_s1)
      (dimpaEmbed2Hop a_t1 a_t2 A_hat_t X_hat W_t0 W_t1) a_s a_t b
    ‖r₀ - r_hat₀‖ ≤
      gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 * ε_s +
        gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 * ε_t +
        gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 *
          ε_f := by
  intro A_s A_hat_s A_t A_hat_t r₀ r_hat₀
  exact (gnnSync_initialAngles_sub_exact_le τ A A_hat X X_hat a_s1 a_s2 a_t1 a_t2
    W_s0 W_t0 W_s1 W_t1 a_s a_t b).trans (add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left hε_s.le (gnnSyncSourceConst_nonneg _ _ _ _ _ _ _ _))
      (mul_le_mul_of_nonneg_left hε_t.le (gnnSyncTargetConst_nonneg _ _ _ _ _ _ _ _)))
    (mul_le_mul_of_nonneg_left hε_f.le (gnnSyncFeatConst_nonneg _ _ _ _ _ _ _ _ _ _ _ _)))

/-- Strict GNNSync initial-angle stability bound whenever at least one of the three sensitivity
constants is strictly positive. -/
theorem prop_stability_lt_of_pos {n dIn d k : ℕ} (τ : ℝ)
    (A A_hat : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ)
    (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (b : Fin k → ℝ) {ε_s ε_t ε_f : ℝ}
    (hε_s : ‖dimpaRowNorm τ A - dimpaRowNorm τ A_hat‖ < ε_s)
    (hε_t : ‖dimpaTargetNorm τ A - dimpaTargetNorm τ A_hat‖ < ε_t)
    (hε_f : ‖X - X_hat‖ < ε_f)
    (hpos :
      0 < gnnSyncSourceConst a_s a_s1 a_s2 (dimpaRowNorm τ A) (dimpaRowNorm τ A_hat) X W_s0 W_s1 +
            gnnSyncTargetConst a_t a_t1 a_t2 (dimpaTargetNorm τ A) (dimpaTargetNorm τ A_hat) X
              W_t0 W_t1 +
            gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 (dimpaRowNorm τ A_hat)
              (dimpaTargetNorm τ A_hat) W_s0 W_t0 W_s1 W_t1) :
    let A_s := dimpaRowNorm τ A
    let A_hat_s := dimpaRowNorm τ A_hat
    let A_t := dimpaTargetNorm τ A
    let A_hat_t := dimpaTargetNorm τ A_hat
    let r₀ := initialAnglesDimpa (dimpaEmbed2Hop a_s1 a_s2 A_s X W_s0 W_s1)
      (dimpaEmbed2Hop a_t1 a_t2 A_t X W_t0 W_t1) a_s a_t b
    let r_hat₀ := initialAnglesDimpa (dimpaEmbed2Hop a_s1 a_s2 A_hat_s X_hat W_s0 W_s1)
      (dimpaEmbed2Hop a_t1 a_t2 A_hat_t X_hat W_t0 W_t1) a_s a_t b
    ‖r₀ - r_hat₀‖ <
      gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 * ε_s +
        gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 * ε_t +
        gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 *
          ε_f := by
  intro A_s A_hat_s A_t A_hat_t r₀ r_hat₀
  have hexact := gnnSync_initialAngles_sub_exact_le τ A A_hat X X_hat a_s1 a_s2 a_t1 a_t2
    W_s0 W_t0 W_s1 W_t1 a_s a_t b
  have hCs := gnnSyncSourceConst_nonneg a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1
  have hCt := gnnSyncTargetConst_nonneg a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1
  have hCf := gnnSyncFeatConst_nonneg a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t
    W_s0 W_t0 W_s1 W_t1
  have h1 := mul_le_mul_of_nonneg_left hε_s.le hCs
  have h2 := mul_le_mul_of_nonneg_left hε_t.le hCt
  have h3 := mul_le_mul_of_nonneg_left hε_f.le hCf
  refine lt_of_le_of_lt hexact ?_
  rcases lt_or_eq_of_le hCs with hCs_pos | hCs_zero
  · have := mul_lt_mul_of_pos_left hε_s hCs_pos; linarith
  · rcases lt_or_eq_of_le hCt with hCt_pos | hCt_zero
    · have := mul_lt_mul_of_pos_left hε_t hCt_pos; linarith
    · have hCf_pos :
          0 < gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t
                W_s0 W_t0 W_s1 W_t1 := by
        change 0 < gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 +
          gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 +
          gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 at hpos
        linarith
      have := mul_lt_mul_of_pos_left hε_f hCf_pos; linarith

/-- Unconditional existence of strictly positive model/input-bounded constants `B_s, B_t, B_f > 0`
giving the strict GNNSync stability inequality `‖r₀ - r̂₀‖ < B_s ε_s + B_t ε_t + B_f ε_f`. -/
theorem prop_stability_exists_pos_bounds {n dIn d k : ℕ} (τ : ℝ)
    (A A_hat : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ)
    (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (b : Fin k → ℝ) :
    ∃ B_s > 0, ∃ B_t > 0, ∃ B_f > 0,
      ∀ {ε_s ε_t ε_f : ℝ},
        ‖dimpaRowNorm τ A - dimpaRowNorm τ A_hat‖ < ε_s →
        ‖dimpaTargetNorm τ A - dimpaTargetNorm τ A_hat‖ < ε_t →
        ‖X - X_hat‖ < ε_f →
        ‖initialAnglesDimpa
            (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A) X W_s0 W_s1)
            (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A) X W_t0 W_t1) a_s a_t b -
          initialAnglesDimpa
            (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A_hat) X_hat W_s0 W_s1)
            (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A_hat) X_hat W_t0 W_t1) a_s a_t b‖ <
          B_s * ε_s + B_t * ε_t + B_f * ε_f := by
  let A_s := dimpaRowNorm τ A
  let A_hat_s := dimpaRowNorm τ A_hat
  let A_t := dimpaTargetNorm τ A
  let A_hat_t := dimpaTargetNorm τ A_hat
  let C_s := gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1
  let C_t := gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1
  let C_f := gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1
  have hCs : 0 ≤ C_s := gnnSyncSourceConst_nonneg _ _ _ _ _ _ _ _
  have hCt : 0 ≤ C_t := gnnSyncTargetConst_nonneg _ _ _ _ _ _ _ _
  have hCf : 0 ≤ C_f := gnnSyncFeatConst_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨C_s + 1, by linarith, C_t + 1, by linarith, C_f + 1, by linarith, ?_⟩
  intro ε_s ε_t ε_f hε_s hε_t hε_f
  have hle := prop_stability_le τ A A_hat X X_hat a_s1 a_s2 a_t1 a_t2 W_s0 W_t0 W_s1 W_t1
    a_s a_t b hε_s hε_t hε_f
  have hpos_s : 0 < ε_s := lt_of_le_of_lt (norm_nonneg _) hε_s
  have hpos_t : 0 < ε_t := lt_of_le_of_lt (norm_nonneg _) hε_t
  have hpos_f : 0 < ε_f := lt_of_le_of_lt (norm_nonneg _) hε_f
  dsimp only at hle
  change _ ≤ C_s * ε_s + C_t * ε_t + C_f * ε_f at hle
  linarith

private lemma reluProd_le_one {n dIn d : ℕ} {X : Matrix (Fin n) (Fin dIn) ℝ}
    {W₀ : Matrix (Fin dIn) (Fin d) ℝ} {W₁ : Matrix (Fin d) (Fin d) ℝ}
    (hXW₀ : ‖X * W₀‖ ≤ 1) (hW₁ : ‖W₁‖ ≤ 1) :
    ‖reluMatrix (X * W₀) * W₁‖ ≤ 1 := by
  calc
    ‖reluMatrix (X * W₀) * W₁‖ ≤ ‖reluMatrix (X * W₀)‖ * ‖W₁‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ‖X * W₀‖ * ‖W₁‖ := mul_le_mul_of_nonneg_right (frobenius_reluMatrix_le _) (norm_nonneg _)
    _ ≤ 1 * 1 := mul_le_mul hXW₀ hW₁ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma dimpaFeatConst_le_one {n dIn d : ℕ} {a₁ a₂ : ℝ}
    {A_hat_norm : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin dIn) (Fin d) ℝ}
    {W₁ : Matrix (Fin d) (Fin d) ℝ}
    (hP : ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2‖ ≤ 1)
    (hW₀ : ‖W₀‖ ≤ 1) (hW₁ : ‖W₁‖ ≤ 1) :
    dimpaFeatConst a₁ a₂ A_hat_norm W₀ W₁ ≤ 1 := by
  rw [dimpaFeatConst_def]
  have h1 :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a₁ • A_hat_norm + a₂ • A_hat_norm ^ 2‖ * ‖W₁‖ ≤ 1 := by
    simpa using mul_le_mul hP hW₁ (norm_nonneg _) zero_le_one
  simpa using mul_le_mul h1 hW₀ (norm_nonneg _) zero_le_one

/-- Unit-norm-constrained GNNSync initial-angle stability bound (repaired for general
non-commuting row-normalized operators and explicit readout/target norms):
`‖r₀ - r̂₀‖ < 2π (ε_s + ε_t + 2 ε_f)`. -/
theorem prop_stability_constrained_two_pi {n dIn d k : ℕ} (τ : ℝ)
    (A A_hat : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ)
    (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (b : Fin k → ℝ) {ε_s ε_t ε_f : ℝ}
    (hWs0 : ‖W_s0‖ ≤ 1) (hWs1 : ‖W_s1‖ ≤ 1) (hWt0 : ‖W_t0‖ ≤ 1) (hWt1 : ‖W_t1‖ ≤ 1)
    (has : ‖a_s‖ ≤ 1) (hat : ‖a_t‖ ≤ 1)
    (hXWs0 : ‖X * W_s0‖ ≤ 1) (hXWt0 : ‖X * W_t0‖ ≤ 1)
    (hGs :
      ‖a_s1 • (1 : Matrix (Fin n) (Fin n) ℝ) + a_s2 • dimpaRowNorm τ A‖ +
        |a_s2| * ‖dimpaRowNorm τ A_hat‖ ≤ 1)
    (hGt :
      ‖a_t1 • (1 : Matrix (Fin n) (Fin n) ℝ) + a_t2 • dimpaTargetNorm τ A‖ +
        |a_t2| * ‖dimpaTargetNorm τ A_hat‖ ≤ 1)
    (hPs :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a_s1 • dimpaRowNorm τ A_hat +
        a_s2 • dimpaRowNorm τ A_hat ^ 2‖ ≤ 1)
    (hPt :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a_t1 • dimpaTargetNorm τ A_hat +
        a_t2 • dimpaTargetNorm τ A_hat ^ 2‖ ≤ 1)
    (hε_s : ‖dimpaRowNorm τ A - dimpaRowNorm τ A_hat‖ < ε_s)
    (hε_t : ‖dimpaTargetNorm τ A - dimpaTargetNorm τ A_hat‖ < ε_t)
    (hε_f : ‖X - X_hat‖ < ε_f) :
    ‖initialAnglesDimpa
        (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A) X W_s0 W_s1)
        (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A) X W_t0 W_t1) a_s a_t b -
      initialAnglesDimpa
        (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A_hat) X_hat W_s0 W_s1)
        (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A_hat) X_hat W_t0 W_t1) a_s a_t b‖ <
      2 * Real.pi * (ε_s + ε_t + 2 * ε_f) := by
  let A_s := dimpaRowNorm τ A
  let A_hat_s := dimpaRowNorm τ A_hat
  let A_t := dimpaTargetNorm τ A
  let A_hat_t := dimpaTargetNorm τ A_hat
  have hexact := gnnSync_initialAngles_sub_exact_le τ A A_hat X X_hat a_s1 a_s2 a_t1 a_t2
    W_s0 W_t0 W_s1 W_t1 a_s a_t b
  dsimp only at hexact
  have hDGs : dimpaGraphConst a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 ≤ 1 := by
    rw [dimpaGraphConst_def]
    simpa using mul_le_mul hGs (reluProd_le_one hXWs0 hWs1) (norm_nonneg _) zero_le_one
  have hDGt : dimpaGraphConst a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 ≤ 1 := by
    rw [dimpaGraphConst_def]
    simpa using mul_le_mul hGt (reluProd_le_one hXWt0 hWt1) (norm_nonneg _) zero_le_one
  have hCs : gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 ≤ 2 * Real.pi := by
    rw [gnnSyncSourceConst_def, mul_assoc]
    have hprod : ‖a_s‖ * dimpaGraphConst a_s1 a_s2 A_s A_hat_s X W_s0 W_s1 ≤ 1 := by
      simpa using mul_le_mul has hDGs (dimpaGraphConst_nonneg _ _ _ _ _ _ _) zero_le_one
    simpa using mul_le_mul_of_nonneg_left hprod Real.two_pi_pos.le
  have hCt : gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 ≤ 2 * Real.pi := by
    rw [gnnSyncTargetConst_def, mul_assoc]
    have hprod : ‖a_t‖ * dimpaGraphConst a_t1 a_t2 A_t A_hat_t X W_t0 W_t1 ≤ 1 := by
      simpa using mul_le_mul hat hDGt (dimpaGraphConst_nonneg _ _ _ _ _ _ _) zero_le_one
    simpa using mul_le_mul_of_nonneg_left hprod Real.two_pi_pos.le
  have hCf :
      gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 ≤
        2 * Real.pi * 2 := by
    rw [gnnSyncFeatConst_def]
    have hs : ‖a_s‖ * dimpaFeatConst a_s1 a_s2 A_hat_s W_s0 W_s1 ≤ 1 := by
      simpa using mul_le_mul has (dimpaFeatConst_le_one hPs hWs0 hWs1)
        (dimpaFeatConst_nonneg _ _ _ _ _) zero_le_one
    have ht : ‖a_t‖ * dimpaFeatConst a_t1 a_t2 A_hat_t W_t0 W_t1 ≤ 1 := by
      simpa using mul_le_mul hat (dimpaFeatConst_le_one hPt hWt0 hWt1)
        (dimpaFeatConst_nonneg _ _ _ _ _) zero_le_one
    exact mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le
  have term_s := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCs (norm_nonneg (A_s - A_hat_s)))
    (mul_lt_mul_of_pos_left hε_s Real.two_pi_pos)
  have term_t := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCt (norm_nonneg (A_t - A_hat_t)))
    (mul_lt_mul_of_pos_left hε_t Real.two_pi_pos)
  have term_f :
      gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1 *
          ‖X - X_hat‖ <
        2 * Real.pi * (2 * ε_f) := by
    have h1 := mul_le_mul_of_nonneg_right hCf (norm_nonneg (X - X_hat))
    have h2 : (2 * Real.pi * 2) * ‖X - X_hat‖ < (2 * Real.pi * 2) * ε_f :=
      mul_lt_mul_of_pos_left hε_f (by positivity)
    linarith
  linarith

/-- Commuting variant of `prop_stability_constrained_two_pi`: when `A_s` commutes with `Â_s` and
`A_t` commutes with `Â_t`, the factored operator bounds `‖a_{s1} • 1 + a_{s2} • (A_s + Â_s)‖ ≤ 1`
and `‖a_{t1} • 1 + a_{t2} • (A_t + Â_t)‖ ≤ 1` yield `‖r₀ - r̂₀‖ < 2π (ε_s + ε_t + 2 ε_f)`. -/
theorem prop_stability_constrained_two_pi_comm {n dIn d k : ℕ} (τ : ℝ)
    (A A_hat : Matrix (Fin n) (Fin n) ℝ) (X X_hat : Matrix (Fin n) (Fin dIn) ℝ)
    (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 : Matrix (Fin dIn) (Fin d) ℝ)
    (W_s1 W_t1 : Matrix (Fin d) (Fin d) ℝ) (a_s a_t : Matrix (Fin d) (Fin k) ℝ)
    (b : Fin k → ℝ) {ε_s ε_t ε_f : ℝ}
    (hcomm_s : dimpaRowNorm τ A * dimpaRowNorm τ A_hat = dimpaRowNorm τ A_hat * dimpaRowNorm τ A)
    (hcomm_t :
      dimpaTargetNorm τ A * dimpaTargetNorm τ A_hat =
        dimpaTargetNorm τ A_hat * dimpaTargetNorm τ A)
    (hWs0 : ‖W_s0‖ ≤ 1) (hWs1 : ‖W_s1‖ ≤ 1) (hWt0 : ‖W_t0‖ ≤ 1) (hWt1 : ‖W_t1‖ ≤ 1)
    (has : ‖a_s‖ ≤ 1) (hat : ‖a_t‖ ≤ 1)
    (hXWs0 : ‖X * W_s0‖ ≤ 1) (hXWt0 : ‖X * W_t0‖ ≤ 1)
    (hGs :
      ‖a_s1 • (1 : Matrix (Fin n) (Fin n) ℝ) +
        a_s2 • (dimpaRowNorm τ A + dimpaRowNorm τ A_hat)‖ ≤ 1)
    (hGt :
      ‖a_t1 • (1 : Matrix (Fin n) (Fin n) ℝ) +
        a_t2 • (dimpaTargetNorm τ A + dimpaTargetNorm τ A_hat)‖ ≤ 1)
    (hPs :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a_s1 • dimpaRowNorm τ A_hat +
        a_s2 • dimpaRowNorm τ A_hat ^ 2‖ ≤ 1)
    (hPt :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) + a_t1 • dimpaTargetNorm τ A_hat +
        a_t2 • dimpaTargetNorm τ A_hat ^ 2‖ ≤ 1)
    (hε_s : ‖dimpaRowNorm τ A - dimpaRowNorm τ A_hat‖ < ε_s)
    (hε_t : ‖dimpaTargetNorm τ A - dimpaTargetNorm τ A_hat‖ < ε_t)
    (hε_f : ‖X - X_hat‖ < ε_f) :
    ‖initialAnglesDimpa
        (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A) X W_s0 W_s1)
        (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A) X W_t0 W_t1) a_s a_t b -
      initialAnglesDimpa
        (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A_hat) X_hat W_s0 W_s1)
        (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A_hat) X_hat W_t0 W_t1) a_s a_t b‖ <
      2 * Real.pi * (ε_s + ε_t + 2 * ε_f) := by
  let A_s := dimpaRowNorm τ A
  let A_hat_s := dimpaRowNorm τ A_hat
  let A_t := dimpaTargetNorm τ A
  let A_hat_t := dimpaTargetNorm τ A_hat
  let Z_s := dimpaEmbed2Hop a_s1 a_s2 A_s X W_s0 W_s1
  let Z_hat_s := dimpaEmbed2Hop a_s1 a_s2 A_hat_s X_hat W_s0 W_s1
  let Z_t := dimpaEmbed2Hop a_t1 a_t2 A_t X W_t0 W_t1
  let Z_hat_t := dimpaEmbed2Hop a_t1 a_t2 A_hat_t X_hat W_t0 W_t1
  have hBs0 :
      ‖(a_s1 • (1 : Matrix (Fin n) (Fin n) ℝ) + a_s2 • (A_s + A_hat_s)) *
        reluMatrix (X * W_s0) * W_s1‖ ≤ 1 := by
    rw [Matrix.mul_assoc]
    exact (Matrix.frobenius_norm_mul _ _).trans
      (by simpa using mul_le_mul hGs (reluProd_le_one hXWs0 hWs1) (norm_nonneg _) zero_le_one)
  have hBt0 :
      ‖(a_t1 • (1 : Matrix (Fin n) (Fin n) ℝ) + a_t2 • (A_t + A_hat_t)) *
        reluMatrix (X * W_t0) * W_t1‖ ≤ 1 := by
    rw [Matrix.mul_assoc]
    exact (Matrix.frobenius_norm_mul _ _).trans
      (by simpa using mul_le_mul hGt (reluProd_le_one hXWt0 hWt1) (norm_nonneg _) zero_le_one)
  have hZs : ‖Z_s - Z_hat_s‖ ≤ ‖A_s - A_hat_s‖ + ‖X - X_hat‖ := by
    have h := dimpaEmbed2Hop_sub_frobenius_le_comm a_s1 a_s2 hcomm_s X X_hat W_s0 W_s1
    have h1 :
        ‖A_s - A_hat_s‖ *
            ‖(a_s1 • (1 : Matrix (Fin n) (Fin n) ℝ) + a_s2 • (A_s + A_hat_s)) *
              reluMatrix (X * W_s0) * W_s1‖ ≤ ‖A_s - A_hat_s‖ := by
      simpa using mul_le_mul_of_nonneg_left hBs0 (norm_nonneg (A_s - A_hat_s))
    have h2 : dimpaFeatConst a_s1 a_s2 A_hat_s W_s0 W_s1 * ‖X - X_hat‖ ≤ ‖X - X_hat‖ := by
      simpa using mul_le_mul_of_nonneg_right (dimpaFeatConst_le_one hPs hWs0 hWs1)
        (norm_nonneg (X - X_hat))
    linarith
  have hZt : ‖Z_t - Z_hat_t‖ ≤ ‖A_t - A_hat_t‖ + ‖X - X_hat‖ := by
    have h := dimpaEmbed2Hop_sub_frobenius_le_comm a_t1 a_t2 hcomm_t X X_hat W_t0 W_t1
    have h1 :
        ‖A_t - A_hat_t‖ *
            ‖(a_t1 • (1 : Matrix (Fin n) (Fin n) ℝ) + a_t2 • (A_t + A_hat_t)) *
              reluMatrix (X * W_t0) * W_t1‖ ≤ ‖A_t - A_hat_t‖ := by
      simpa using mul_le_mul_of_nonneg_left hBt0 (norm_nonneg (A_t - A_hat_t))
    have h2 : dimpaFeatConst a_t1 a_t2 A_hat_t W_t0 W_t1 * ‖X - X_hat‖ ≤ ‖X - X_hat‖ := by
      simpa using mul_le_mul_of_nonneg_right (dimpaFeatConst_le_one hPt hWt0 hWt1)
        (norm_nonneg (X - X_hat))
    linarith
  have hbase := initialAnglesDimpa_sub_frobenius_le Z_s Z_hat_s Z_t Z_hat_t a_s a_t b
  have has_term := (mul_le_mul_of_nonneg_right has (norm_nonneg (Z_s - Z_hat_s))).trans
    (by simpa using hZs)
  have hat_term := (mul_le_mul_of_nonneg_right hat (norm_nonneg (Z_t - Z_hat_t))).trans
    (by simpa using hZt)
  exact lt_of_le_of_lt hbase (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos)

end Papers.arxiv_2310_05842
