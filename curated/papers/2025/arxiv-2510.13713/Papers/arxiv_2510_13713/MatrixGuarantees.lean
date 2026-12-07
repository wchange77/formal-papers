module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Roux, Max Zimmer, Alexandre
   d'Aspremont, Sebastian Pokutta, "Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe",
   arXiv:2510.13713 (v1), https://arxiv.org/abs/2510.13713v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13713.TopK
public import Papers.arxiv_2510_13713.Polytope
public import Papers.arxiv_2510_13713.Objective
public import Papers.arxiv_2510_13713.Algorithm
public import Papers.arxiv_2510_13713.Guarantees
public import PaperLib.Optimization.FirstOrder.ConditionalGradient

/-!
# Full-Matrix Block-Diagonal Hessian and End-to-End SparseFW Guarantees

Formalizes the full-matrix block-diagonal Hessian `Q = Diag(rowHessian (W i) X)` on `m × n`,
quadratic form and gradient representations of `pruningLoss`, global top-$k$ matrix rounding
`roundTopKMatrix`, full-matrix Frank–Wolfe trajectory, optimization-error, and end-to-end
suboptimality bounds for `sparseFW` (`lem:sparsefw-optimality-informal`), a constant-factor
counterexample to the literal unit-constant bound at `main.tex:718`, and an unconditional
joint-hypothesis witness.

## Source correspondence

- `main.tex` (`lem:sparsefw-optimality-informal`, Section 4,
  Appendix E, `arXiv:2510.13713v1`).

## Formalization notes

- The informal Frank–Wolfe optimization-error inequality at `main.tex:718` writes
  `L(M_T) - L(M_hat) ≤ k * λ_max(Q) / T` with unit constant `1`. As witnessed by
  `optimization_error_unit_const_counterexample`, this unit-constant inequality fails already on
  `1 × 3` inputs at `k = 1, T = 1` (`k * λ_max(Q) / T ≤ 22 < 25 = L(M_1) - L(M_hat)`). The sharp
  repair proved in `pruningLoss_frankWolfe_sub_le` and `pruningLoss_frankWolfe_sub_le_div_T`
  replaces `1` by `8` (`8 * k * λ_max(Q) / (T + 2) ≤ 8 * k * λ_max(Q) / T`), giving the
  end-to-end bound in `full_sparseFW_end_to_end_suboptimality_le`. See
  `Papers/arxiv_2510_13713/README.md`.
-/

public section

namespace Papers.arxiv_2510_13713

open scoped BigOperators Matrix

section FullMatrixHessian

variable {m n p : Type*} [Fintype p]

/-- Full-matrix block-diagonal Hessian `Q ∈ ℝ^{(m × n) × (m × n)}` of `M ↦ pruningLoss W M X`,
with `(i, ·)` diagonal block `rowHessian (W i) X`. -/
def fullHessian [DecidableEq m] (W : Matrix m n ℝ) (X : Matrix n p ℝ) :
    Matrix (m × n) (m × n) ℝ :=
  Matrix.of fun q₁ q₂ ↦ if q₁.1 = q₂.1 then rowHessian (W q₁.1) X q₁.2 q₂.2 else 0

/-- Entry formula for `fullHessian W X`. -/
@[simp, grind =]
theorem fullHessian_apply [DecidableEq m] (W : Matrix m n ℝ) (X : Matrix n p ℝ)
    (q₁ q₂ : m × n) :
    fullHessian W X q₁ q₂ = if q₁.1 = q₂.1 then rowHessian (W q₁.1) X q₁.2 q₂.2 else 0 := by
  unfold fullHessian; rfl

/-- `fullHessian W X` is Hermitian (real symmetric). -/
theorem fullHessian_isHermitian [DecidableEq m] (W : Matrix m n ℝ) (X : Matrix n p ℝ) :
    (fullHessian W X).IsHermitian := by
  ext q₁ q₂; simp only [Matrix.conjTranspose_apply, star_trivial, fullHessian_apply]
  by_cases h : q₁.1 = q₂.1
  · split_ifs with h'
    · rw [h]; simpa using congr_fun (congr_fun (rowHessian_isHermitian (W q₂.1) X) q₁.2) q₂.2
    · exact False.elim (h' h.symm)
  · split_ifs with h'
    · exact False.elim (h h'.symm)
    · rfl

/-- Block-diagonal quadratic form evaluation for `fullHessian W X`. -/
theorem dotProduct_fullHessian_mulVec [DecidableEq m] [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (v : m × n → ℝ) (X : Matrix n p ℝ) :
    v ⬝ᵥ (fullHessian W X *ᵥ v) =
      ∑ i : m, (fun j ↦ v (i, j)) ⬝ᵥ (rowHessian (W i) X *ᵥ fun j ↦ v (i, j)) := by
  simp only [dotProduct, Matrix.mulVec, fullHessian_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_eq_single i]
  · simp [Finset.mul_sum]
  · intro i' _ hi'; simp [hi'.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- `fullHessian W X` is positive semidefinite. -/
theorem fullHessian_posSemidef [DecidableEq m] [Finite m] [Finite n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) :
    (fullHessian W X).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fullHessian_isHermitian W X, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_fullHessian_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [dotProduct_rowHessian_mulVec]; exact Finset.sum_nonneg fun b _ ↦ sq_nonneg _

/-- Full-matrix quadratic form identity `pruningLoss W M X = (1 - M)ᵀ (fullHessian W X) (1 - M)`. -/
theorem pruningLoss_eq_quadForm [DecidableEq m] [Fintype m] [Fintype n]
    (W M : Matrix m n ℝ) (X : Matrix n p ℝ) :
    pruningLoss W M X =
      (fun q : m × n ↦ 1 - M q.1 q.2) ⬝ᵥ
        (fullHessian W X *ᵥ fun q : m × n ↦ 1 - M q.1 q.2) := by
  rw [pruningLoss_eq_sum_rowPruningLoss, dotProduct_fullHessian_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ rowPruningLoss_eq_quadForm (W i) (M i) X

/-- Entrywise identification of `pruningLossGrad W M X` with `-2 • (fullHessian W X *ᵥ (1 - M))`. -/
theorem pruningLossGrad_eq_fullHessian [DecidableEq m] [Fintype m] [Fintype n]
    (W M : Matrix m n ℝ) (X : Matrix n p ℝ) (i : m) (j : n) :
    pruningLossGrad W M X i j =
      ((-2 : ℝ) • (fullHessian W X *ᵥ fun q : m × n ↦ 1 - M q.1 q.2)) (i, j) := by
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, fullHessian_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; rw [pruningLossGrad_apply]; simp only [rowHessian_apply]
    have hcomm :
        W i j * ∑ b : p, (∑ l : n, (1 - M i l) * W i l * X l b) * X j b =
          ∑ l : n, W i j * (∑ b : p, X j b * X l b) * W i l * (1 - M i l) := by
      calc
        W i j * ∑ b : p, (∑ l : n, (1 - M i l) * W i l * X l b) * X j b =
            ∑ b : p, ∑ l : n, W i j * ((1 - M i l) * W i l * X l b * X j b) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ l : n, ∑ b : p, W i j * (X j b * X l b) * W i l * (1 - M i l) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ l : n, W i j * (∑ b : p, X j b * X l b) * W i l * (1 - M i l) :=
          Finset.sum_congr rfl fun l _ ↦ by simp only [Finset.mul_sum, Finset.sum_mul]
    linarith
  · intro i' _ hi'; simp [hi'.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- First-order supporting hyperplane inequality for `M ↦ pruningLoss W M X` (convexity). -/
theorem pruningLoss_sub_ge_dotProduct_grad [Fintype m] [Fintype n]
    (W M₁ M₂ : Matrix m n ℝ) (X : Matrix n p ℝ) :
    pruningLoss W M₁ X +
        (∑ i : m, ∑ j : n, pruningLossGrad W M₁ X i j * (M₂ i j - M₁ i j)) ≤
      pruningLoss W M₂ X := by
  have hexp := pruningLoss_add W M₁ (M₂ - M₁) X; rw [add_sub_cancel M₁ M₂] at hexp
  have hnonneg : 0 ≤ ∑ i : m, ∑ b : p, (((M₂ - M₁) ⊙ W) * X) i b ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  simp only [Matrix.sub_apply] at hexp; linarith

end FullMatrixHessian

section MatrixRoundingAndConvergence

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Global top-$k$ binary rounding of a relaxed matrix mask `M : Matrix m n ℝ`. -/
noncomputable def roundTopKMatrix (k : ℕ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ roundTopK k (fun q : m × n ↦ M q.1 q.2) (i, j)

/-- Entry evaluation for `roundTopKMatrix`. -/
@[simp, grind =]
theorem roundTopKMatrix_apply (k : ℕ) (M : Matrix m n ℝ) (i : m) (j : n) :
    roundTopKMatrix k M i j = roundTopK k (fun q : m × n ↦ M q.1 q.2) (i, j) := by
  unfold roundTopKMatrix; rfl

omit [Fintype n] in
private noncomputable def flatX [DecidableEq m] (X : Matrix n p ℝ) :
    Matrix (m × n) (m × p) ℝ :=
  Matrix.of fun q r ↦ if q.1 = r.1 then X q.2 r.2 else 0

omit [Fintype n] in
private lemma fullHessian_eq_flatRowHessian [DecidableEq m] (W : Matrix m n ℝ) (X : Matrix n p ℝ) :
    fullHessian W X = rowHessian (fun q : m × n ↦ W q.1 q.2) (flatX X) := by
  ext q₁ q₂; simp only [fullHessian_apply, rowHessian_apply, flatX, Matrix.of_apply]
  split_ifs with h1
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single q₁.1]
    · simp [h1, mul_assoc]
    · intro i' _ hi'; simp [hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  · have hsum0 :
        (∑ r : m × p,
          (if q₁.1 = r.1 then X q₁.2 r.2 else 0) * (if q₂.1 = r.1 then X q₂.2 r.2 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with ha hb
      · exact False.elim (h1 (ha.trans hb.symm))
      · simp
      · simp
      · simp
    rw [hsum0, mul_zero, zero_mul]

private lemma pruningLoss_eq_flatRowPruningLoss [DecidableEq m]
    (W M : Matrix m n ℝ) (X : Matrix n p ℝ) :
    pruningLoss W M X =
      rowPruningLoss (fun q : m × n ↦ W q.1 q.2) (fun q ↦ M q.1 q.2) (flatX X) := by
  rw [pruningLoss_eq_quadForm, rowPruningLoss_eq_quadForm, fullHessian_eq_flatRowHessian]

private lemma flatRowGrad_eq [DecidableEq m]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (u : m × n → ℝ) :
    rowPruningLossGrad (fun q : m × n ↦ W q.1 q.2) u (flatX X) =
      (-2 : ℝ) • (fullHessian W X *ᵥ fun q ↦ 1 - u q) := by
  classical
  ext q
  have h1 := pruningLossGrad_eq_fullHessian W (Matrix.of fun i j ↦ u (i, j)) X q.1 q.2
  have hloss : ∀ v : m × n → ℝ,
      rowPruningLoss (fun q' : m × n ↦ W q'.1 q'.2) v (flatX X) =
        pruningLoss W (Matrix.of fun i j ↦ v (i, j)) X := fun v ↦ by
    rw [pruningLoss_eq_flatRowPruningLoss]; rfl
  have hexp1 := rowPruningLoss_add (fun q' : m × n ↦ W q'.1 q'.2) u
    (Pi.single (M := fun _ : m × n ↦ ℝ) q 1) (flatX X)
  have hexp2 := pruningLoss_add W (Matrix.of fun i j ↦ u (i, j))
    (Matrix.of fun i j ↦ Pi.single (M := fun _ : m × n ↦ ℝ) q 1 (i, j)) X
  rw [hloss (u + Pi.single (M := fun _ : m × n ↦ ℝ) q 1),
    show (Matrix.of fun i j ↦ (u + Pi.single (M := fun _ : m × n ↦ ℝ) q 1) (i, j)) =
      (Matrix.of fun i j ↦ u (i, j)) +
        Matrix.of fun i j ↦ Pi.single (M := fun _ : m × n ↦ ℝ) q 1 (i, j) by
      ext i j; simp, hloss u, hexp2] at hexp1
  have hquad :
      (Pi.single (M := fun _ : m × n ↦ ℝ) q 1) ⬝ᵥ
          (rowHessian (fun q' : m × n ↦ W q'.1 q'.2) (flatX X) *ᵥ
            Pi.single (M := fun _ : m × n ↦ ℝ) q 1) =
        ∑ i : m, ∑ b : p,
          (((Matrix.of fun i' j' ↦
            Pi.single (M := fun _ : m × n ↦ ℝ) q 1 (i', j')) ⊙ W) * X) i b ^ 2 := by
    rw [← fullHessian_eq_flatRowHessian, dotProduct_fullHessian_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_rowHessian_mulVec]
    exact Finset.sum_congr rfl fun b _ ↦ by congr 1
  have hdotL : rowPruningLossGrad (fun q' : m × n ↦ W q'.1 q'.2) u (flatX X) ⬝ᵥ
      Pi.single (M := fun _ : m × n ↦ ℝ) q 1 =
      rowPruningLossGrad (fun q' : m × n ↦ W q'.1 q'.2) u (flatX X) q := by
    simp [dotProduct, Pi.single_apply]
  have hdotR :
      (∑ i : m, ∑ j : n, pruningLossGrad W (Matrix.of fun i' j' ↦ u (i', j')) X i j *
        Pi.single (M := fun _ : m × n ↦ ℝ) q 1 (i, j)) =
        pruningLossGrad W (Matrix.of fun i' j' ↦ u (i', j')) X q.1 q.2 := by
    rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single q.2]
      · simp
      · intro j _ hj; simp [Prod.ext_iff, hj]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Prod.ext_iff, hi]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  simp only [Matrix.of_apply] at hexp1
  have hgrad_eq : rowPruningLossGrad (fun q' : m × n ↦ W q'.1 q'.2) u (flatX X) q =
      pruningLossGrad W (Matrix.of fun i' j' ↦ u (i', j')) X q.1 q.2 := by linarith
  rw [hgrad_eq, h1]; rfl

private lemma fullMatrix_rounding_diff_loose_le [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) {k : ℕ}
    {M : Matrix m n ℝ} (hM : M ∈ unstructuredMaskPolytope m n k) :
    pruningLoss W (roundTopKMatrix k M) X - pruningLoss W M X ≤
      2 * maxEigenvalue (fullHessian_isHermitian W X) *
        ((k : ℝ) + Real.sqrt (2 * (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (k : ℝ))) := by
  let wFlat : m × n → ℝ := fun q ↦ W q.1 q.2
  let mFlat : m × n → ℝ := fun q ↦ M q.1 q.2
  have hm : mFlat ∈ cappedSimplex (m × n) k :=
    ⟨fun q ↦ hM.1 q.1 q.2, by rw [Fintype.sum_prod_type]; exact hM.2⟩
  have hrow := rounding_diff_loose_le wFlat (flatX (m := m) X) hm
  have hlam : maxEigenvalue (rowHessian_isHermitian wFlat (flatX (m := m) X)) =
      maxEigenvalue (fullHessian_isHermitian W X) := by
    congr 1; exact (fullHessian_eq_flatRowHessian W X).symm
  rw [pruningLoss_eq_flatRowPruningLoss W (roundTopKMatrix k M) X,
    pruningLoss_eq_flatRowPruningLoss W M X,
    show (fun q : m × n ↦ roundTopKMatrix k M q.1 q.2) = roundTopK k mFlat by
      ext q; simp [roundTopKMatrix_apply, mFlat]]
  rw [hlam, Fintype.card_prod, Nat.cast_mul, ← mul_assoc] at hrow
  exact hrow

/-- **Full-matrix rounding suboptimality guarantee** for any relaxed mask
`MEps ∈ unstructuredMaskPolytope m n k` without extra cardinality or sum hypotheses. -/
theorem matrix_rounding_suboptimality_le [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) {k : ℕ}
    {MEps MStar MInt : Matrix m n ℝ}
    (hMEps : MEps ∈ unstructuredMaskPolytope m n k)
    (hMStar : ∀ M ∈ unstructuredMaskPolytope m n k, pruningLoss W MStar X ≤ pruningLoss W M X)
    (hMInt : MInt ∈ unstructuredMaskPolytope m n k) {ε : ℝ}
    (hsubopt : pruningLoss W MEps X ≤ pruningLoss W MStar X + ε) :
    pruningLoss W (roundTopKMatrix k MEps) X - pruningLoss W MInt X ≤
      ε + 2 * maxEigenvalue (fullHessian_isHermitian W X) *
        ((k : ℝ) + Real.sqrt (2 * (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (k : ℝ))) := by
  linarith [fullMatrix_rounding_diff_loose_le W X hMEps, hMStar MInt hMInt]

/-- **Full-matrix Frank–Wolfe trajectory certificate.** Whenever
`M₀ ∈ unstructuredMaskPolytope m n k`, the flattened iterates
`fun t q ↦ sparseFWIterates W X k M₀ t q.1 q.2` form an exact (`δ = 0`) conditional-gradient
sequence `TauCeti.IsFrankWolfeSeqOn` on `cappedSimplex (m × n) k`. -/
theorem sparseFWIterates_flat_isFrankWolfeSeqOn [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ)
    {M₀ : Matrix m n ℝ} (hM₀ : M₀ ∈ unstructuredMaskPolytope m n k) :
    TauCeti.IsFrankWolfeSeqOn (cappedSimplex (m × n) k)
      (4 * (k : ℝ) * maxEigenvalue (fullHessian_isHermitian W X)) 0
      (fun u ↦ dotProductBilin ℝ ℝ ((-2 : ℝ) • (fullHessian W X *ᵥ fun q ↦ 1 - u q)))
      (fun t q ↦ sparseFWIterates W X k M₀ t q.1 q.2) := by
  rw [TauCeti.isFrankWolfeSeqOn_iff]; refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hMt := sparseFWIterates_mem W X k hM₀ t
    exact ⟨fun q ↦ hMt.1 q.1 q.2, by rw [Fintype.sum_prod_type]; exact hMt.2⟩
  · set Mₜ := sparseFWIterates W X k M₀ t
    set g : m × n → ℝ := (-2 : ℝ) • (fullHessian W X *ᵥ fun q ↦ 1 - Mₜ q.1 q.2)
    have hg_eq : (fun q : m × n ↦ pruningLossGrad W Mₜ X q.1 q.2) = g := by
      ext q; exact pruningLossGrad_eq_fullHessian W Mₜ X q.1 q.2
    refine ⟨lmoVec k g, lmoVec_mem_cappedSimplex k g, ?_, fun z hz ↦ ?_⟩
    · ext q
      change sparseFWIterates W X k M₀ (t + 1) q.1 q.2 =
        (1 - TauCeti.frankWolfeStepSize t) * Mₜ q.1 q.2 +
          TauCeti.frankWolfeStepSize t * lmoVec k g q
      rw [sparseFWIterates_succ]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        matrixLMO_apply]; rw [hg_eq]
    · simp only [dotProductBilin_apply_apply, dotProduct, Pi.sub_apply, mul_sub,
        Finset.sum_sub_distrib, mul_zero, zero_mul, add_zero]
      have h1 : (∑ q : m × n, g q * lmoVec k g q) = ∑ q : m × n, lmoVec k g q * g q :=
        Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      have h2 : (∑ q : m × n, g q * z q) = ∑ q : m × n, z q * g q :=
        Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      linarith [lmoVec_inner_le k g hz]

/-- **Full-matrix Frank–Wolfe optimization-error bound** (`O(1 / (T + 2))` rate, sharp repair for
`main.tex:718`): after `T ≥ 1` iterations of `sparseFWIterates` from
`M₀ ∈ unstructuredMaskPolytope m n k`, for every `MStar ∈ unstructuredMaskPolytope m n k`,
`pruningLoss W (sparseFWIterates W X k M₀ T) X - pruningLoss W MStar X ≤`
`8 * k * λ_max(Q) / (T + 2)`. -/
theorem pruningLoss_frankWolfe_sub_le [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ)
    {M₀ : Matrix m n ℝ} (hM₀ : M₀ ∈ unstructuredMaskPolytope m n k)
    {MStar : Matrix m n ℝ} (hMStar : MStar ∈ unstructuredMaskPolytope m n k)
    {T : ℕ} (hT : 1 ≤ T) :
    pruningLoss W (sparseFWIterates W X k M₀ T) X - pruningLoss W MStar X ≤
      8 * (k : ℝ) * maxEigenvalue (fullHessian_isHermitian W X) / ((T : ℝ) + 2) := by
  let wFlat : m × n → ℝ := fun q ↦ W q.1 q.2
  have hlam : maxEigenvalue (rowHessian_isHermitian wFlat (flatX (m := m) X)) =
      maxEigenvalue (fullHessian_isHermitian W X) := by
    congr 1; exact (fullHessian_eq_flatRowHessian W X).symm
  have hdf :
      (fun u ↦ rowPruningLossFDeriv wFlat u (flatX (m := m) X)) =
        fun u ↦ dotProductBilin ℝ ℝ ((-2 : ℝ) • (fullHessian W X *ᵥ fun q ↦ 1 - u q)) := by
    refine funext fun u ↦ LinearMap.ext fun δ ↦ ?_
    simp only [rowPruningLossFDeriv_apply, dotProductBilin_apply_apply]
    rw [flatRowGrad_eq W X u]
  have hseq := sparseFWIterates_flat_isFrankWolfeSeqOn W X k hM₀
  rw [← hlam, ← hdf] at hseq
  have hmStar : (fun q : m × n ↦ MStar q.1 q.2) ∈ cappedSimplex (m × n) k :=
    ⟨fun q ↦ hMStar.1 q.1 q.2, by rw [Fintype.sum_prod_type]; exact hMStar.2⟩
  have hfw := rowPruningLoss_frankWolfe_sub_le wFlat (flatX (m := m) X) k hseq hmStar hT
  rw [hlam, ← pruningLoss_eq_flatRowPruningLoss (W := W) (M := sparseFWIterates W X k M₀ T),
    ← pruningLoss_eq_flatRowPruningLoss (W := W) (M := MStar)] at hfw
  exact hfw

/-- Corollary of `pruningLoss_frankWolfe_sub_le` with denominator `T` (sharp repair for
`main.tex:718` with constant `8` replacing `1`):
`pruningLoss W (sparseFWIterates W X k M₀ T) X - pruningLoss W MStar X ≤ 8 * k * λ_max(Q) / T`. -/
theorem pruningLoss_frankWolfe_sub_le_div_T [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ)
    {M₀ : Matrix m n ℝ} (hM₀ : M₀ ∈ unstructuredMaskPolytope m n k)
    {MStar : Matrix m n ℝ} (hMStar : MStar ∈ unstructuredMaskPolytope m n k)
    {T : ℕ} (hT : 1 ≤ T) :
    pruningLoss W (sparseFWIterates W X k M₀ T) X - pruningLoss W MStar X ≤
      8 * (k : ℝ) * maxEigenvalue (fullHessian_isHermitian W X) / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_nn : 0 ≤ maxEigenvalue (fullHessian_isHermitian W X) :=
    maxEigenvalue_nonneg (fullHessian_posSemidef W X)
  refine (pruningLoss_frankWolfe_sub_le W X k hM₀ hMStar hT).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hT_pos (by linarith)

/-- **End-to-end full-matrix suboptimality guarantee for Algorithm 1 (`sparseFW`)**
(`lem:sparsefw-optimality-informal`): after `T ≥ 1` iterations from any
`M₀ ∈ unstructuredMaskPolytope m n k`,
`pruningLoss W (sparseFW W X k T M₀) X - pruningLoss W MInt X ≤`
`λ_max(Q) * (8 * k / T + 2 * (k + √(2 * |m| * |n| * k)))`
for every feasible mask `MInt ∈ unstructuredMaskPolytope m n k`. -/
theorem full_sparseFW_end_to_end_suboptimality_le [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) {k : ℕ}
    {M₀ : Matrix m n ℝ} (hM₀ : M₀ ∈ unstructuredMaskPolytope m n k)
    {T : ℕ} (hT : 1 ≤ T)
    {MInt : Matrix m n ℝ} (hMInt : MInt ∈ unstructuredMaskPolytope m n k) :
    pruningLoss W (sparseFW W X k T M₀) X - pruningLoss W MInt X ≤
      maxEigenvalue (fullHessian_isHermitian W X) *
        (8 * (k : ℝ) / (T : ℝ) +
          2 * ((k : ℝ) +
            Real.sqrt (2 * (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (k : ℝ)))) := by
  have hfw := pruningLoss_frankWolfe_sub_le_div_T W X k hM₀ hMInt hT
  have hround := fullMatrix_rounding_diff_loose_le W X (sparseFWIterates_mem W X k hM₀ T)
  rw [show sparseFW W X k T M₀ = roundTopKMatrix k (sparseFWIterates W X k M₀ T) by
    ext i j; simp [sparseFW_apply, roundTopKMatrix_apply]]
  linarith [show maxEigenvalue (fullHessian_isHermitian W X) *
      (8 * (k : ℝ) / (T : ℝ) +
        2 * ((k : ℝ) + Real.sqrt (2 * (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (k : ℝ)))) =
      8 * (k : ℝ) * maxEigenvalue (fullHessian_isHermitian W X) / (T : ℝ) +
        2 * maxEigenvalue (fullHessian_isHermitian W X) *
          ((k : ℝ) + Real.sqrt (2 * (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (k : ℝ))) by
    ring]

/-- Binary-feasible specialization of `full_sparseFW_end_to_end_suboptimality_le` for any
discrete mask `MInt ∈ binaryMaskSet m n k`. -/
theorem full_sparseFW_end_to_end_suboptimality_binary_le [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) {k : ℕ}
    {M₀ : Matrix m n ℝ} (hM₀ : M₀ ∈ unstructuredMaskPolytope m n k)
    {T : ℕ} (hT : 1 ≤ T)
    {MInt : Matrix m n ℝ} (hMInt : MInt ∈ binaryMaskSet m n k) :
    pruningLoss W (sparseFW W X k T M₀) X - pruningLoss W MInt X ≤
      maxEigenvalue (fullHessian_isHermitian W X) *
        (8 * (k : ℝ) / (T : ℝ) +
          2 * ((k : ℝ) + Real.sqrt (2 * (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (k : ℝ)))) :=
  full_sparseFW_end_to_end_suboptimality_le W X hM₀ hT
    (binaryMaskSet_subset_unstructuredMaskPolytope k hMInt)

end MatrixRoundingAndConvergence

section OptimizationErrorCounterexample

/-- Concrete constant-factor counterexample refuting the literal unit-constant Frank–Wolfe
optimization-error inequality `L(M_T) - L(M_hat) ≤ k * λ_max(Q) / T` (`main.tex:718`) at
`m = Fin 1`, `n = Fin 3`, `k = 1`, `T = 1`: `k * λ_max(Q) / T ≤ 22 < 25 = L(M_1) - L(M_hat)`. -/
theorem optimization_error_unit_const_counterexample :
    ∃ (W : Matrix (Fin 1) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 1) ℝ)
      (M₀ MHat : Matrix (Fin 1) (Fin 3) ℝ) (k T : ℕ),
      1 ≤ T ∧
      2 * k ≤ Fintype.card (Fin 1) * Fintype.card (Fin 3) ∧
      M₀ ∈ binaryMaskSet (Fin 1) (Fin 3) k ∧
      MHat ∈ unstructuredMaskPolytope (Fin 1) (Fin 3) k ∧
      (∀ M ∈ unstructuredMaskPolytope (Fin 1) (Fin 3) k,
        pruningLoss W MHat X ≤ pruningLoss W M X) ∧
      ∑ i : Fin 1, ∑ j : Fin 3, sparseFWIterates W X k M₀ T i j = (k : ℝ) ∧
      (k : ℝ) * maxEigenvalue (fullHessian_isHermitian W X) / (T : ℝ) <
        pruningLoss W (sparseFWIterates W X k M₀ T) X - pruningLoss W MHat X := by
  classical
  let W : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(-3 : ℝ), 3, -2]]
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1], ![1]]
  let M₀ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0]]
  let MHat : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(2 / 3 : ℝ), 0, 0]]
  have hgrad :
      ∀ q : Fin 1 × Fin 3, pruningLossGrad W M₀ X q.1 q.2 = ![(6 : ℝ), -6, 4] q.2 := by
    rintro ⟨i, j⟩; fin_cases i; fin_cases j <;>
      norm_num [pruningLossGrad_apply, W, X, M₀, Fin.sum_univ_three, Matrix.of_apply]
  let gFlat : Fin 1 × Fin 3 → ℝ := fun q ↦ pruningLossGrad W M₀ X q.1 q.2
  have hg01 : gFlat (0, 1) < 0 := by simp [gFlat, hgrad]
  have htop01 : (0, 1) ∈ topKSet 1 (fun q : Fin 1 × Fin 3 ↦ -gFlat q) := by
    by_contra hnot
    have hcard : (topKSet 1 (fun q : Fin 1 × Fin 3 ↦ -gFlat q)).card = 1 :=
      card_topKSet_of_le (k := 1) (by decide) _
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
    have hle := le_of_mem_topKSet hr hnot
    rcases r with ⟨i, j⟩; fin_cases i; fin_cases j
    · have : -gFlat (0, 1) ≤ -gFlat (0, 0) := hle
      simp only [gFlat, hgrad] at this; norm_num at this
    · exact hnot hr
    · have : -gFlat (0, 1) ≤ -gFlat (0, 2) := hle
      simp only [gFlat, hgrad] at this; norm_num at this
  have hLMO : matrixLMO 1 (pruningLossGrad W M₀ X) = Matrix.of ![![(0 : ℝ), 1, 0]] := by
    ext i j
    rw [matrixLMO_apply]
    change lmoVec 1 gFlat (i, j) = _
    rw [lmoVec_apply]
    fin_cases i; fin_cases j
    · have hg00 : ¬ (gFlat (0, 0) < 0) := by
        have h := hgrad (0, 0); simp only [gFlat, h]; norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hg00 h.2)]
      norm_num [Matrix.of_apply]
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨htop01, hg01⟩)]
      norm_num [Matrix.of_apply]
    · have hg02 : ¬ (gFlat (0, 2) < 0) := by
        have h := hgrad (0, 2); simp only [gFlat, h]; norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hg02 h.2)]
      norm_num [Matrix.of_apply]
  have hM1 : sparseFWIterates W X 1 M₀ 1 = Matrix.of ![![(0 : ℝ), 1, 0]] := by
    rw [sparseFWIterates_succ]
    dsimp only
    rw [sparseFWIterates_zero, TauCeti.frankWolfeStepSize_zero, hLMO]
    simp
  refine ⟨W, X, M₀, MHat, 1, 1, le_rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j ↦ ?_, by norm_num [M₀, Fin.sum_univ_three, Matrix.of_apply]⟩
    fin_cases i; fin_cases j <;> norm_num [M₀, Matrix.of_apply]
  · refine ⟨fun i j ↦ ?_, by norm_num [MHat, Fin.sum_univ_three, Matrix.of_apply]⟩
    fin_cases i; fin_cases j <;> norm_num [MHat, Matrix.of_apply]
  · intro M _
    have hMHat0 : pruningLoss W MHat X = 0 := by
      rw [pruningLoss_eq_sum_sq]
      norm_num [W, X, MHat, Fin.sum_univ_three, Matrix.of_apply]
    rw [hMHat0]
    exact pruningLoss_nonneg W M X
  · rw [hM1]
    norm_num [Fin.sum_univ_three, Matrix.of_apply]
  · have hLoss1 : pruningLoss W (sparseFWIterates W X 1 M₀ 1) X = 25 := by
      rw [hM1, pruningLoss_eq_sum_sq]
      norm_num [W, X, Fin.sum_univ_three, Matrix.of_apply]
    have hLossHat : pruningLoss W MHat X = 0 := by
      rw [pruningLoss_eq_sum_sq]
      norm_num [W, X, MHat, Fin.sum_univ_three, Matrix.of_apply]
    have hlam_le : maxEigenvalue (fullHessian_isHermitian W X) ≤ 22 := by
      have hQ := fullHessian_isHermitian W X
      have hQ_psd := fullHessian_posSemidef W X
      rw [maxEigenvalue_eq_isHermitian_maxEigenvalue hQ]
      obtain ⟨i, hi⟩ := hQ.isGreatest_range_eigenvalues_maxEigenvalue.1
      rw [← hi]
      have hle : hQ.eigenvalues i ≤ ∑ j : Fin 1 × Fin 3, hQ.eigenvalues j :=
        Finset.single_le_sum (fun j _ ↦ hQ_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
      have htr : ∑ j : Fin 1 × Fin 3, hQ.eigenvalues j = (fullHessian W X).trace := by
        simpa using hQ.trace_eq_sum_eigenvalues.symm
      have htr_val : (fullHessian W X).trace = 22 := by
        norm_num [Matrix.trace, Matrix.diag, fullHessian_apply, rowHessian_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, W, X]
      linarith
    rw [hLoss1, hLossHat]
    norm_num
    linarith

end OptimizationErrorCounterexample

section JointWitness

/-- Unconditional concrete non-degenerate joint-hypothesis witness simultaneously satisfying all
hypotheses of `full_sparseFW_end_to_end_suboptimality_le`,
`rowSparseFWIterates_end_to_end_suboptimality_le`, `rounding_suboptimality_of_relaxed_opt`,
`sparseGPT_single_weight_optimal_X`, and `sparseFWFixed_mem_binaryMaskSet`, with strictly positive
rounding residual and maximum Hessian eigenvalue. -/
theorem sparseFW_guarantees_nondegenerate_witness :
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let mEps : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let mStar : Fin 2 → ℝ := ![(1 / 5 : ℝ), 4 / 5]
    let wHat : Fin 2 → ℝ := ![(0 : ℝ), 2]
    (1 : ℕ) ≤ 1 ∧
      (1 : ℕ) ≤ Fintype.card (Fin 2) ∧
      M₀ ∈ binaryMaskSet (Fin 1) (Fin 2) 1 ∧
      M₀ ∈ unstructuredMaskPolytope (Fin 1) (Fin 2) 1 ∧
      M₀ 0 ∈ cappedSimplex (Fin 2) 1 ∧
      mEps ∈ cappedSimplex (Fin 2) 1 ∧
      ∑ j : Fin 2, mEps j = (1 : ℝ) ∧
      0 < roundingResidual 1 mEps ∧
      mStar ∈ cappedSimplex (Fin 2) 1 ∧
      (∀ m ∈ cappedSimplex (Fin 2) 1,
        rowPruningLoss (W 0) mStar X ≤ rowPruningLoss (W 0) m X) ∧
      rowPruningLoss (W 0) mEps X ≤ rowPruningLoss (W 0) mStar X + (9 / 20 : ℝ) ∧
      (X * Xᵀ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      wHat 0 = 0 ∧
      (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < maxEigenvalue (fullHessian_isHermitian W X) := by
  classical
  dsimp only
  refine ⟨le_rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [Matrix.of_apply],
      by simp [Fin.sum_univ_two, Matrix.of_apply]⟩
  · exact ⟨fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [Matrix.of_apply],
      by simp [Fin.sum_univ_two, Matrix.of_apply]⟩
  · exact ⟨fun j ↦ by fin_cases j <;> norm_num [Matrix.of_apply],
      by simp [Fin.sum_univ_two, Matrix.of_apply]⟩
  · exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  · norm_num [Fin.sum_univ_two]
  · rw [roundingResidual_def]
    have hcard : (Finset.univ \ topKSet 1 ![(1 / 2 : ℝ), 1 / 2]).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        card_topKSet_of_le (k := 1) (by decide) ![(1 / 2 : ℝ), 1 / 2], Fintype.card_fin]
    have hpos : 0 < (Finset.univ \ topKSet 1 ![(1 / 2 : ℝ), 1 / 2]).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hj_pos : (0 : ℝ) < ![(1 / 2 : ℝ), 1 / 2] j := by fin_cases j <;> norm_num
    have hle :
        ![(1 / 2 : ℝ), 1 / 2] j ≤
          ∑ i ∈ Finset.univ \ topKSet 1 ![(1 / 2 : ℝ), 1 / 2], ![(1 / 2 : ℝ), 1 / 2] i :=
      Finset.single_le_sum (fun i _ ↦ by fin_cases i <;> norm_num) hj
    linarith
  · exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  · intro m hm
    rw [rowPruningLoss_eq_quadForm, rowPruningLoss_eq_quadForm,
      dotProduct_rowHessian_mulVec, dotProduct_rowHessian_mulVec]
    norm_num [Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
    have hm0 := (hm.1 0).1
    have hm1 := (hm.1 1).1
    have hmsum : m 0 + m 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hm.2
    have hsq1 : m 1 ^ 2 ≤ (1 - m 0) ^ 2 := by nlinarith
    have hsq2 : (0 : ℝ) ≤ 5 * (m 1 - 4 / 5) ^ 2 := by positivity
    linarith
  · rw [rowPruningLoss_eq_quadForm, rowPruningLoss_eq_quadForm,
      dotProduct_rowHessian_mulVec, dotProduct_rowHessian_mulVec]
    norm_num [Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
  · simp
  · simp
  · norm_num
  · set W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2]]
    set X : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hquad := dotProduct_mulVec_le_maxEigenvalue (fullHessian_posSemidef W X)
      (fun _ : Fin 1 × Fin 2 ↦ (1 : ℝ))
    have hlhs :
        (fun _ : Fin 1 × Fin 2 ↦ (1 : ℝ)) ⬝ᵥ
          (fullHessian W X *ᵥ fun _ : Fin 1 × Fin 2 ↦ (1 : ℝ)) = 5 := by
      rw [dotProduct_fullHessian_mulVec]; simp_rw [dotProduct_rowHessian_mulVec]
      norm_num [W, X, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
    rw [hlhs, show ∑ q : Fin 1 × Fin 2, ((1 : ℝ)) ^ 2 = 2 by
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]] at hquad
    linarith

end JointWitness

end Papers.arxiv_2510_13713
